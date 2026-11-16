use crate::{
    Input, TokenizeError, TryToken,
    error::UnescapeErrorKind,
    input::ByteChunk,
    unescape::{DefaultScanner, Scanner, Token, UnescapedToken},
    unescape_with_scanner,
};

#[cfg(feature = "alloc")]
use alloc::{string::String, vec::Vec};
use colorless::function::ColoredFnMut;
use colorless::iter::ColoredIterator;
use colorless::{Fallible, colorless};
use core::hint::unreachable_unchecked;
use core::ops::DerefMut;
use std::io::{Read, Write};

#[colorless]
#[derive(Debug)]
pub struct UnescapeStream<C, S = DefaultScanner> {
    stitch_buf: StitchBuf,
    source: C,
    scanner: S,
}

/// Buffer for stitching boundary-spanning escape sequences.
#[derive(Debug, Copy, Clone, Default)]
struct StitchBuf {
    /// A full surrogate pair escape `\uXXXX\uYYYY` is 12 bytes.
    /// This buffer is large enough to hold it and any other partial escape.
    buffer: [u8; 12],
    /// The number of valid bytes in `stitch_buf`.
    len: u8,
}

impl<C, S> UnescapeStream<C, S> {
    #[inline]
    #[colorless(Z)]
    pub fn unescape_into<W>(&mut self, sink: &mut W) -> Result<(), TokenizeError<S::Error>>
    where
        S: Scanner,
        C: ChunkSource<Z>,
        W: TokenSink<C, Z>,
    {
        borrow_mut!(self as self_);
        borrow_mut!(sink);

        #[loop_state(mut self_, mut sink)]
        'a: loop {
            let Some(c) = reborrow!(self_).source.next_chunk().resolve else {
                // assert no leftover
                return Self::finish(&reborrow!(self_).stitch_buf, &mut reborrow!(self_).scanner);
            };
            let v = c.as_view();
            match Self::stitch_buf(
                &mut reborrow!(self_).stitch_buf,
                &mut reborrow!(self_).scanner,
                v.as_ref(),
            ) {
                Ok(Stitch::Escaped { e, cursor }) => {
                    if let Some(e) = e {
                        reborrow!(sink).push_token(Token::Unescaped(e)).resolve;
                    }

                    let slice = c.slice_off(cursor);
                    let mut u = unescape_with_scanner(slice, &mut reborrow!(self_).scanner);

                    #[inherit_no_shadow]
                    #[loop_state(mut u)]
                    loop {
                        match u.next() {
                            Some(Ok(t)) => {
                                reborrow!(sink).push_token(t).resolve;
                                continue;
                            }
                            Some(Err(TokenizeError::Escape(ref e)))
                                if e.kind == UnescapeErrorKind::UnexpectedEof =>
                            {
                                let remnant = u.view_remnant();
                                // SAFETY: remnant arises from UnexpectedEof and fits within stitch_buf.
                                unsafe {
                                    Self::refill_unchecked(
                                        &mut reborrow!(self_).stitch_buf,
                                        &mut reborrow!(self_).scanner,
                                        remnant.as_ref(),
                                    )
                                }
                            }
                            Some(Err(err)) => return Err(err),
                            None => {
                                reborrow!(sink).push_remnant(u.remnant()).resolve;
                            }
                        }
                        continue 'a;
                    }
                }
                Ok(Stitch::NotEnough) => {}
                Err(err) => return Err(err),
            }
        }
    }
}

#[test]
fn iff() {}
impl<C, S> UnescapeStream<C, S>
where
    S: Scanner,
{
    #[inline]
    pub fn new(source: C, scanner: S) -> Self {
        Self {
            stitch_buf: Default::default(),
            source,
            scanner,
            __colorless_marker: Default::default(),
        }
    }

    /// Returns a mutable reference to the underlying scanner.
    #[inline]
    pub fn scanner_mut(&mut self) -> &mut S {
        &mut self.scanner
    }

    /// Returns the modified source
    #[inline]
    pub fn source(self) -> C {
        self.source
    }

    #[inline(always)]
    fn stitch_buf(
        buf: &mut StitchBuf,
        scanner: &mut S,
        chunk: &[u8],
    ) -> Result<Stitch, TokenizeError<S::Error>> {
        if buf.len == 0
        /*|| chunk.is_empty() */
        {
            return Ok(Stitch::Escaped { e: None, cursor: 0 });
        }

        // what's the minimum amount we need at this point
        let min = Self::min_needed(buf);
        let unfilled = buf.buffer.len() - buf.len as usize;

        // temporarily copy all
        let copied = unfilled.min(chunk.len());
        buf.buffer[buf.len as usize..buf.len as usize + copied].copy_from_slice(&chunk[..copied]);

        if chunk.len() < min {
            debug_assert_eq!(copied, chunk.len());
            // it'd already been copied
            buf.len += copied as u8;
            return Ok(Stitch::NotEnough);
        }

        let valid_len = buf.len as usize + copied;

        let mut unescaper = unescape_with_scanner(&buf.buffer[..valid_len], scanner);

        let next = unescaper.next();
        let consumed = unescaper.bytes_consumed();

        match next {
            Some(Ok(Token::Unescaped(token))) => {
                let orig_len = buf.len as usize;
                // squash
                buf.len = 0;

                Ok(Stitch::Escaped {
                    e: Some(token),
                    cursor: consumed - orig_len,
                })
            }
            Some(Err(TokenizeError::Escape(e))) if e.kind == UnescapeErrorKind::UnexpectedEof => {
                buf.len += copied as u8;
                Ok(Stitch::NotEnough)
            }
            Some(Err(err)) => {
                // error early... make error not sticky for now
                // buf.len += copied as u8;
                Err(err)
            }
            Some(Ok(Token::Literal(_))) => {
                unreachable!(
                    "stitch_buf: candidate escape slice starting with '\\' produced a literal token. \
                     A valid StreamSafeScanner is required to halt at bytes[0] == b'\\'."
                )
            }
            None => {
                unreachable!(
                    "stitch_buf: non-empty candidate escape slice starting with '\\' produced None \
                     without scanning tokens or returning an error."
                )
            }
        }
    }

    // SAFETY:
    //  - Remnant arises due to UEOF and isn't empty
    //  - Remnant fits in stitch_buf
    //  - stitch_buf is empty
    #[inline(always)]
    unsafe fn refill_unchecked(buf: &mut StitchBuf, _scanner: &mut S, remnant: &[u8]) {
        // Expectation: A valid dangling escape sequence must start with `\`
        debug_assert!(!remnant.is_empty() && remnant[0] == b'\\', "{remnant:?}");
        #[cfg(debug_assertions)]
        {
            assert!(
                matches!(unescape_with_scanner(remnant, _scanner)
                .next(), Some(Err(TokenizeError::Escape(e))) if e.kind() == UnescapeErrorKind::UnexpectedEof),
                "misbehaving scanner"
            )
        }
        debug_assert!(buf.len == 0);
        debug_assert!(remnant.len() <= buf.buffer.len());

        // Copy the remnant and update the length.
        buf.buffer[..remnant.len()].copy_from_slice(remnant);
        buf.len = remnant.len() as u8;
    }

    #[inline(always)]
    const fn min_needed(buf: &StitchBuf) -> usize {
        // `\uXXXX\uYYYY`
        match buf.len {
            0 => 0,
            1 => 1,
            2 => 4,
            3 => 3,
            4 => 2,
            5 => 1,
            // We got \uXXXX but still did not work... we need the full pair now
            6 => 6,
            7 => 5,
            8 => 4,
            9 => 3,
            10 => 2,
            11 => 1,
            12 => 0,
            // SAFETY: buf.len is guaranteed to be within 1..=12.
            _ => unsafe { unreachable_unchecked() },
        }
    }

    #[inline(always)]
    fn finish(buf: &StitchBuf, scanner: &mut S) -> Result<(), TokenizeError<S::Error>> {
        if buf.len == 0 {
            Ok(())
        } else {
            // Because we now delay passing, we can't always have UEOF in the buffer
            Err(
                unescape_with_scanner(&buf.buffer[..buf.len as usize], scanner)
                    .next()
                    .unwrap()
                    .unwrap_err(),
            )
        }
    }
}

enum Stitch {
    Escaped {
        e: Option<UnescapedToken>,
        cursor: usize,
    },
    NotEnough,
}

#[colorless]
pub trait ChunkSource {
    // we'd then bind this as Input... we could have u8 implement Input too
    // then we add optimized methods on Input to make recheck cheap
    // I was thinking we defer to Unescape<Chunk> but maybe we could go straight
    // to scanner... we should only recheck our stitch_buf at strategic positions
    type Chunk<'a>: ByteChunk
    where
        Self: 'a;

    // Color mixing will soon land in colorless so we can leave this as option without
    // caring about custom error, one could just implement AsyncFallible<_>
    fn next_chunk(&mut self) -> Option<Self::Chunk<'_>>;
}

#[colorless(Z)]
impl<C> ChunkSource for &mut C
where
    C: ChunkSource<Z>,
{
    type Chunk<'a>
        = C::Chunk<'a>
    where
        Self: 'a;

    #[inline(always)]
    fn next_chunk(&mut self) -> Option<Self::Chunk<'_>> {
        self.deref_mut().next_chunk().resolve
    }
}

#[colorless(Z)]
pub trait TokenSink<S>
where
    S: ChunkSource<Z>,
{
    fn push_token(&mut self, token: Token<S::Chunk<'_>>);

    // called when scanner halts
    fn push_remnant(&mut self, _remnant: S::Chunk<'_>) {}
}

#[colorless(Z)]
impl<K, S> TokenSink<S> for &mut K
where
    K: TokenSink<S, Z>,
    S: ChunkSource<Z>,
{
    #[inline(always)]
    fn push_token(&mut self, token: Token<S::Chunk<'_>>) {
        self.deref_mut().push_token(token).resolve
    }

    #[inline]
    fn push_remnant(&mut self, remnant: S::Chunk<'_>) {
        self.deref_mut().push_remnant(remnant).resolve
    }
}

// This to support the former syntax
#[allow(missing_debug_implementations)]
#[derive(Copy, Clone)]
pub struct FnSource<F>(pub F);

#[colorless(Z)]
impl<F, Chunk> ChunkSource for FnSource<F>
where
    F: ColoredFnMut<(), Z, Output = Option<Chunk>>,
    Chunk: ByteChunk,
{
    // comes with the limitation that chunk can't borrow
    type Chunk<'a>
        = Chunk
    where
        F: 'a;

    #[inline(always)]
    fn next_chunk(&mut self) -> Option<Self::Chunk<'_>> {
        self.0.call_mut(()).resolve
    }
}

#[derive(Debug, Copy, Clone)]
pub struct IterSource<I>(pub I);

#[colorless(Z)]
impl<I> ChunkSource for IterSource<I>
where
    I: ColoredIterator<Z>,
    I::Item: ByteChunk,
{
    type Chunk<'a>
        = I::Item
    where
        I: 'a;

    #[inline(always)]
    fn next_chunk(&mut self) -> Option<Self::Chunk<'_>> {
        self.0.next().resolve
    }
}

pub const DEFAULT_BUF_SIZE: usize = 128;

// This is not buffered but slightly so... we just need something
// to fetch
#[derive(Debug)]
pub struct ChunkedReadSource<R, B = [u8; DEFAULT_BUF_SIZE]> {
    reader: R,
    chunk: B,
}

impl<R> ChunkedReadSource<R> {
    pub fn new(reader: R) -> Self {
        Self {
            reader,
            chunk: [0_u8; DEFAULT_BUF_SIZE],
        }
    }
}

impl<R, B> ChunkedReadSource<R, B> {
    pub fn new_with_chunk(reader: R, chunk: B) -> Self {
        Self { reader, chunk }
    }
}

#[colorless(color = Fallible<std::io::Error>)]
impl<R, B> ChunkSource for ChunkedReadSource<R, B>
where
    B: AsMut<[u8]> + AsRef<[u8]>,
    R: Read,
{
    type Chunk<'a>
        = &'a [u8]
    where
        R: 'a,
        B: 'a;

    #[inline]
    fn next_chunk(&mut self) -> Option<Self::Chunk<'_>> {
        let b = self.chunk.as_mut();
        let r = self.reader.read(b)?;
        if r == 0 {
            Ok(None)
        } else {
            Ok(Some(self.chunk.as_ref()))
        }
    }
}

#[allow(missing_debug_implementations)]
#[derive(Copy, Clone)]
pub struct FnSink<F>(pub F);

#[colorless(Z)]
impl<F, S> TokenSink<S> for FnSink<F>
where
    S: ChunkSource<Z>,
    for<'a> F: ColoredFnMut<Token<S::Chunk<'a>>, Z, Output = ()>,
{
    #[inline(always)]
    fn push_token(&mut self, token: Token<S::Chunk<'_>>) {
        self.0.call_mut(token).resolve
    }
}

// last call would be remnant
// I hope this is ok
#[allow(missing_debug_implementations)]
#[derive(Copy, Clone)]
pub struct FnSinkWithRemnant<F>(pub F);

#[colorless(Z)]
impl<F, S> TokenSink<S> for FnSinkWithRemnant<F>
where
    S: ChunkSource<Z>,
    for<'a> F: ColoredFnMut<Token<S::Chunk<'a>>, Z, Output = ()>,
{
    fn push_token(&mut self, token: Token<S::Chunk<'_>>) {
        self.0.call_mut(token).resolve
    }

    fn push_remnant(&mut self, remnant: S::Chunk<'_>) {
        self.0.call_mut(Token::Literal(remnant)).resolve
    }
}

#[derive(Debug)]
pub struct ChunkedWriteSource<W>(pub W);

#[colorless(color = Fallible<std::io::Error>)]
impl<W, S> TokenSink<S> for ChunkedWriteSource<W>
where
    S: ChunkSource<Fallible<std::io::Error>>,
    W: Write,
{
    #[inline]
    fn push_token(&mut self, token: Token<S::Chunk<'_>>) {
        let token = token.map_literal(|l| l.as_view());
        self.0.write_all(token.as_ref())
    }
}

#[derive(Debug, Copy, Clone)]
pub struct Hole;

#[colorless(Z)]
impl<S> TokenSink<S> for Hole
where
    S: ChunkSource<Z>,
{
    fn push_token(&mut self, _token: Token<S::Chunk<'_>>) {}
}

#[colorless]
impl ChunkSource for &[u8] {
    type Chunk<'a>
        = &'a [u8]
    where
        Self: 'a;

    #[inline(always)]
    fn next_chunk(&mut self) -> Option<Self::Chunk<'_>> {
        if self.is_empty() {
            None
        } else {
            let out = *self;
            *self = &self[..0];
            Some(out)
        }
    }
}

#[colorless]
impl ChunkSource for &str {
    type Chunk<'a>
        = &'a str
    where
        Self: 'a;

    #[inline(always)]
    fn next_chunk(&mut self) -> Option<Self::Chunk<'_>> {
        if self.is_empty() {
            None
        } else {
            let out = *self;
            *self = &self[..0];
            Some(out)
        }
    }
}

#[cfg(feature = "alloc")]
#[colorless(Z)]
impl<S> TokenSink<S> for Vec<u8>
where
    S: ChunkSource<Z>,
{
    #[inline(always)]
    fn push_token(&mut self, t: Token<S::Chunk<'_>>) {
        match t {
            Token::Literal(l) => self.extend_from_slice(l.as_view().as_ref()),
            Token::Unescaped(e) => self.extend_from_slice(e.as_ref()),
        }
    }
}

#[cfg(feature = "alloc")]
#[colorless(Z)]
impl<S> TokenSink<S> for String
where
    S: ChunkSource<Z>,
    for<'a> String: Extend<S::Chunk<'a>>,
{
    #[inline(always)]
    fn push_token(&mut self, t: Token<S::Chunk<'_>>) {
        t.append_to_string(self)
    }
}

// Here we test our assumptions.
#[cfg(test)]
mod assumptions_tests {
    use super::*;
    use crate::error::LoneSurrogateError;
    use crate::unescape::scan::{ControlCharRejectScanner, JsonScanner, QuoteScanner};
    use crate::{UnescapeError, unescape};
    use colorless::{IdentityExt, iter::from_iter};

    #[test]
    fn empty_input_is_not_ueof() {
        let mut unescaper = unescape("");
        assert!(!matches!(
            unescaper.next(),
            Some(Err(TokenizeError::Escape(UnescapeError { .. })))
        ));
    }

    // Test that partial surrogate isn't lone-surrogate but
    // actually EOF
    #[test]
    fn insufficient_data_is_not_lone_surrogate() {
        let mut unescaper = unescape(br"\uD83D");
        assert_eq!(
            unescaper.next().unwrap().unwrap_err(),
            TokenizeError::Escape(UnescapeError {
                kind: UnescapeErrorKind::UnexpectedEof,
                offset: core::num::NonZeroU8::new(6).unwrap()
            })
        );

        let mut unescaper = unescape(br"\uD83D\");
        assert_eq!(
            unescaper.next().unwrap().unwrap_err(),
            TokenizeError::Escape(UnescapeError {
                kind: UnescapeErrorKind::UnexpectedEof,
                offset: core::num::NonZeroU8::new(7).unwrap()
            })
        );
    }

    #[test]
    fn lone_surrogate_is_not_eof() {
        let mut unescaper = unescape(br"\uD83Da");
        assert_eq!(
            unescaper.next().unwrap().unwrap_err(),
            TokenizeError::Escape(UnescapeError {
                kind: UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: 0xD83D }),
                offset: core::num::NonZeroU8::new(6).unwrap()
            })
        );
    }

    #[test]
    fn unescape_does_not_commit_on_error() {
        let err_input = br"\uD83D";
        let mut unescaper = unescape(err_input);
        let err = unescaper.next().unwrap().unwrap_err();
        assert_eq!(
            err,
            TokenizeError::Escape(UnescapeError {
                kind: UnescapeErrorKind::UnexpectedEof,
                offset: core::num::NonZeroU8::new(6).unwrap()
            })
        );

        assert_eq!(unescaper.remnant(), err_input);
    }

    #[test]
    fn unescape_keeps_erroring() {
        // This tests that an error is sticky.
        let err_input = br"\z";
        let mut unescaper = unescape(err_input);
        let err_1 = unescaper.next().unwrap().unwrap_err();
        // The iterator should continue to yield the same error.
        let err_2 = unescaper.next().unwrap().unwrap_err();

        assert_eq!(err_1, err_2)
    }

    #[test]
    fn stream_safe_scanners_return_none_on_empty_input() {
        let mut default_s = DefaultScanner;
        assert_eq!(default_s.scan(b""), Ok(None));

        let mut quote_s = QuoteScanner;
        assert_eq!(quote_s.scan(b""), Ok(None));

        let mut ctrl_s = ControlCharRejectScanner;
        assert_eq!(ctrl_s.scan(b""), Ok(None));

        let mut json_s = JsonScanner;
        assert_eq!(json_s.scan(b""), Ok(None));
    }

    #[test]
    #[should_panic(expected = "misbehaving scanner")]
    #[cfg(debug_assertions)]
    fn test_invalid_stream_safe_scanner_non_halting_panics() {
        use crate::unescape::scan::{self, StreamSafeScanner};
        use sealed::sealed;

        /// A scanner that falsely claims `StreamSafeScanner` but fails to halt at `b'\\'` during stitching.
        #[derive(Debug, Clone, Default)]
        struct FlakyEscapeScanner {
            calls: usize,
        }

        #[sealed]
        impl scan::Scanner for FlakyEscapeScanner {
            type Error = core::convert::Infallible;

            fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Self::Error> {
                if bytes.is_empty() {
                    return Ok(None);
                }
                self.calls += 1;
                // On call 1 (single `\`), halt at 0 to cause UnexpectedEof stashing
                if self.calls == 1 && bytes[0] == b'\\' {
                    Ok(Some(0))
                } else {
                    // On call 2 (stitched `\n`), violate escape halting by returning literal length!
                    Ok(Some(bytes.len()))
                }
            }

            fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, Self::Error> {
                Ok(Some(byte == b'\\'))
            }
        }

        // SAFETY: Intentionally violating StreamSafeScanner to test panic detection.
        unsafe impl StreamSafeScanner for FlakyEscapeScanner {}

        // Chunk 2 extends stitch_buf (`\` + `n`).
        // During boundary stitching, try_unescape_non_empty scans `\n` using FlakyEscapeScanner.
        // FlakyEscapeScanner returns Ok(Some(2)) instead of Ok(Some(0)), triggering the unreachable panic!
        let mut stream = UnescapeStream::new(
            IterSource(from_iter(["\\", "n"])),
            FlakyEscapeScanner::default(),
        );

        let _ = stream.unescape_into(&mut Hole).sync_();
    }

    #[test]
    #[should_panic(expected = "misbehaving scanner")]
    #[cfg(debug_assertions)]
    fn test_invalid_scanner_returning_none_on_candidate_panics() {
        use crate::unescape::scan::{self, StreamSafeScanner};
        use sealed::sealed;

        /// A scanner that falsely claims `StreamSafeScanner` but returns `Ok(None)` during stitching.
        #[derive(Debug, Clone, Default)]
        struct PrematureHaltScanner {
            calls: usize,
        }

        #[sealed]
        impl scan::Scanner for PrematureHaltScanner {
            type Error = core::convert::Infallible;

            fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Self::Error> {
                if bytes.is_empty() {
                    return Ok(None);
                }
                self.calls += 1;
                if self.calls == 1 && bytes[0] == b'\\' {
                    Ok(Some(0))
                } else {
                    // On call 2 (candidate `\n`), return Ok(None) claiming halted
                    Ok(None)
                }
            }

            fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, Self::Error> {
                Ok(Some(byte == b'\\'))
            }
        }

        // SAFETY: Intentionally violating StreamSafeScanner to test panic detection.
        unsafe impl StreamSafeScanner for PrematureHaltScanner {}

        let mut stream = UnescapeStream::new(
            IterSource(from_iter(["\\", "n"])),
            PrematureHaltScanner::default(),
        );

        let _ = stream.unescape_into(&mut Hole).sync_();
    }

    #[test]
    #[should_panic(expected = "misbehaving scanner")]
    #[cfg(debug_assertions)]
    fn test_invalid_scanner_finish_unexpected_eof_assertion_panics() {
        use crate::unescape::scan::{self, StreamSafeScanner};
        use sealed::sealed;

        /// A scanner that falsely claims `StreamSafeScanner` but returns `Ok(Some(1))` during `finish()`.
        #[derive(Debug, Clone, Default)]
        struct NonEofFinishScanner {
            calls: usize,
        }

        #[sealed]
        impl scan::Scanner for NonEofFinishScanner {
            type Error = core::convert::Infallible;

            fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Self::Error> {
                if bytes.is_empty() {
                    return Ok(None);
                }
                self.calls += 1;
                if self.calls == 1 && bytes[0] == b'\\' {
                    Ok(Some(0))
                } else {
                    // On finish(), claim backslash is literal!
                    Ok(Some(bytes.len()))
                }
            }

            fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, Self::Error> {
                Ok(Some(byte == b'\\'))
            }
        }

        // SAFETY: Intentionally violating StreamSafeScanner to test panic detection.
        unsafe impl StreamSafeScanner for NonEofFinishScanner {}

        let mut stream = UnescapeStream::new("\\", NonEofFinishScanner::default());
        let _ = stream.unescape_into(&mut Hole).sync_();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::{InvalidEscapeError, LoneSurrogateError};
    use crate::unescape::scan;
    use crate::unescape::scan::StreamSafeScanner;
    use crate::unescape::token::TokenStr;
    use crate::{ControlCharRejectScanner, UnescapeError};
    use colorless::function::{from_async_fn, from_fn};
    use colorless::{AsyncExt, FallibleExt, IdentityExt};
    use sealed::sealed;
    use std::io;
    use std::prelude::rust_2024::Vec;
    use std::prelude::v1::String;

    /// Helper to run a stream test and collect the output into a string.
    fn run_stream_test<'a, I>(parts: I) -> Result<String, UnescapeError>
    where
        I: IntoIterator<Item = &'a str> + 'static,
    {
        let (s, err) = run_stream_test_partial(parts);
        if err != None {
            return Err(err.unwrap().into_escape());
        }
        Ok(s)
    }

    // golang way 😂
    fn run_stream_test_partial<'a, I>(parts: I) -> (String, Option<TokenizeError>)
    where
        I: IntoIterator<Item = &'a str> + 'static,
    {
        let mut parts = parts.into_iter();
        let mut output = String::new();

        let mut u = UnescapeStream::new(FnSource(from_fn(move |()| parts.next())), DefaultScanner);

        let r = u
            .unescape_into(&mut FnSink(from_fn(|token: Token<&str>| {
                token.lossy().append_to_string(&mut output);
            })))
            .sync_()
            .err();

        (output, r)
    }

    #[test]
    fn test_single_chunk_no_escapes() {
        let parts = ["hello world"];
        assert_eq!(run_stream_test(parts).unwrap(), "hello world");
    }

    #[test]
    fn test_single_chunk_with_escapes() {
        let parts = [r#"hello \"world\t\n\\"#];
        assert_eq!(run_stream_test(parts).unwrap(), "hello \"world\t\n\\");
    }

    #[test]
    fn test_multiple_chunks_no_escapes() {
        let parts = [r"hello ", r"world"];
        assert_eq!(run_stream_test(parts).unwrap(), "hello world");
    }

    #[test]
    fn test_empty_chunks() {
        let parts = [r"hello", r"", r" ", r"", r"world"];
        assert_eq!(run_stream_test(parts).unwrap(), "hello world");
    }

    #[test]
    fn test_split_before_escape() {
        let parts = [r"hello", r"\nworld"];
        assert_eq!(run_stream_test(parts).unwrap(), "hello\nworld");
    }

    #[test]
    fn test_split_during_simple_escape() {
        let parts = [r"hello\", r"nworld"];
        assert_eq!(run_stream_test(parts).unwrap(), "hello\nworld");
    }

    #[test]
    fn test_split_during_unicode_escape() {
        // Euro symbol € is U+20AC
        let parts = [r"price: \u20", r"AC"];
        assert_eq!(run_stream_test(parts).unwrap(), "price: €");
    }

    #[test]
    fn test_split_during_surrogate_pair() {
        // Grinning face 😀 is U+1F600 -> \uD83D\uDE00
        let parts = [r"emoji: \uD83D", r"\uDE00"];
        assert_eq!(run_stream_test(parts).unwrap(), "emoji: 😀");
    }

    #[test]
    fn test_split_between_surrogate_pair_halves() {
        let parts = [r"emoji: \uD83D\", r"uDE00"];
        assert_eq!(run_stream_test(parts).unwrap(), "emoji: 😀");
    }

    #[test]
    fn test_split_in_second_surrogate() {
        // Grinning face 😀 is U+1F600 -> \uD83D\uDE00
        let parts = [r"emoji: \uD83D\uDE", r"00"];
        assert_eq!(run_stream_test(parts).unwrap(), "emoji: 😀");
    }

    #[test]
    fn test_tiny_chunks_across_surrogate_pair() {
        // emoji: 😀 (\uD83D\uDE00)
        let parts = [
            r"e", r"m", r"o", r"j", r"i", r":", r" ", r"\", r"u", r"D", r"8", r"3", r"D", r"\",
            r"u", r"D", r"E", r"0", r"0",
        ];
        assert_eq!(run_stream_test(parts).unwrap(), "emoji: 😀");
    }

    #[test]
    fn test_finish_success() {
        assert_eq!(
            run_stream_test([r"hello", r" world"]).unwrap(),
            "hello world"
        );
    }

    #[test]
    fn test_finish_error_on_incomplete_escape() {
        let r = run_stream_test([r"hello\"]).unwrap_err();

        assert_eq!(r.kind, UnescapeErrorKind::UnexpectedEof);
        assert_eq!(r.offset.get(), 1)
    }

    #[test]
    fn test_finish_error_on_incomplete_unicode() {
        let r = run_stream_test([r"hello\u12"]).unwrap_err();
        assert_eq!(r.kind, UnescapeErrorKind::UnexpectedEof);
        assert_eq!(r.offset.get(), 4)
    }

    #[test]
    fn test_error_across_boundary_invalid_escape() {
        let parts = [r"oh\", r"z"];
        let err = run_stream_test(parts).unwrap_err();
        assert_eq!(
            err.kind,
            UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: b'z' })
        )
    }

    #[test]
    fn test_error_across_boundary_lone_surrogate() {
        // High surrogate followed by non-low-surrogate
        let parts = [r"\uD83D", r"abc"];
        let err = run_stream_test(parts).unwrap_err();
        assert_eq!(
            err.kind,
            UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: 0xD83D })
        );
    }

    #[test]
    fn test_error_across_boundary_not_low_surrogate() {
        // High surrogate followed by another valid escape that is not a low surrogate
        let parts = [r"\uD83D", r"\u0020"]; // \u0020 is a space
        let err = run_stream_test(parts).unwrap_err();
        assert_eq!(
            err.kind,
            UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: 0xD83D })
        );
    }

    #[test]
    fn test_error_after_successful_boundary() {
        let (part, err) = run_stream_test_partial([r"\uD83D", r"\uDE00\z"]);
        assert_eq!(part, "😀");

        assert_eq!(
            err.unwrap().escape().unwrap().kind,
            UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: b'z' })
        );
    }

    #[test]
    fn stream_execution() {
        fn sync_stream() -> Result<(), std::boxed::Box<dyn std::error::Error>> {
            // The surrogate pair `\uD83D\uDE00` (😀) is split across parts.
            let parts = [r#"{"message": "Hello, W\"orld! \uD83D"#, r#"\uDE00"}"#];

            let unescaped_string = run_stream_test(parts)?;

            assert_eq!(unescaped_string, r#"{"message": "Hello, W"orld! 😀"}"#);
            Ok(())
        }

        fn sync_read() -> Result<(), std::boxed::Box<dyn std::error::Error>> {
            let read = &br#"{"message": "Hello, W\"orld! \uD83D\uDE00"}"#[..];
            let buffer = [0u8; 5];

            let mut unescaped_string = Vec::new();

            use std::io::Read;

            struct SyncSource<'a> {
                read: &'a [u8],
                buffer: [u8; 5],
            }

            use colorless::Fallible;

            #[colorless(color = Fallible<io::Error>)]
            impl<'s> ChunkSource for SyncSource<'s> {
                type Chunk<'a>
                    = &'a [u8]
                where
                    Self: 'a;

                fn next_chunk(&mut self) -> Option<Self::Chunk<'_>> {
                    let n = self.read.read(&mut self.buffer)?;
                    if n == 0 {
                        // break
                        Ok(None)
                    } else {
                        Ok(Some(&self.buffer[..n]))
                    }
                }
            }

            let mut u = UnescapeStream::new(SyncSource { read, buffer }, DefaultScanner);

            u.unescape_into(&mut unescaped_string)
                .result_()
                .unwrap()
                .unwrap();

            assert_eq!(
                String::from_utf8_lossy_owned(unescaped_string),
                r#"{"message": "Hello, W"orld! 😀"}"#
            );
            Ok(())
        }

        async fn async_stream() -> Result<(), std::boxed::Box<dyn std::error::Error>> {
            struct AsyncIter<'a> {
                iter: <Vec<&'a [u8]> as IntoIterator>::IntoIter,
            }

            impl<'a> AsyncIter<'a> {
                async fn next(&mut self) -> Option<&'a [u8]> {
                    self.iter.next()
                }
            }

            struct AsyncWrite {
                write: std::string::String,
            }

            impl AsyncWrite {
                async fn write(
                    &mut self,
                    token: Token<&[u8]>,
                ) -> Result<(), std::boxed::Box<dyn std::error::Error>> {
                    match token {
                        Token::Literal(literal) => {
                            self.write.push_str(std::str::from_utf8(literal)?)
                        }
                        Token::Unescaped(ch) => self.write.push_str(ch.as_str()),
                    }
                    Ok(())
                }
            }

            // The surrogate pair `\uD83D\uDE00` (😀) is split across parts.
            let mut parts = AsyncIter {
                iter: std::vec![
                    br#"{"message": "Hello, W\"orld! \uD83D"#.as_slice(),
                    br#"\uDE00"}"#.as_slice(),
                ]
                .into_iter(),
            };

            let mut unescaped_string = AsyncWrite {
                write: std::string::String::new(),
            };

            let mut u = UnescapeStream::new(
                FnSource(from_async_fn(async move |()| parts.next().await)),
                DefaultScanner,
            );

            let mut sink = FnSink(from_async_fn(async |token| {
                // async fallible fn coming
                unescaped_string.write(token).await.unwrap()
            }));

            u.unescape_into(&mut sink).async_().await.unwrap();

            assert_eq!(
                unescaped_string.write,
                r#"{"message": "Hello, W"orld! 😀"}"#
            );
            Ok(())
        }

        sync_stream().unwrap();
        sync_read().unwrap();

        let fut = std::pin::pin!(async_stream());
        use std::future::Future;
        let result = fut.poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
        assert!(matches!(result, std::task::Poll::Ready(Ok(()))))
    }

    #[test]
    fn test_stream_scanner_halting() {
        use crate::unescape::scan::QuoteScanner;

        let mut stream = UnescapeStream::new("Hello\"World", QuoteScanner);

        // this is why callback apis suck...
        let mut call = 0;
        stream
            .unescape_into(&mut FnSinkWithRemnant(from_fn(move |token: TokenStr| {
                if call == 0 {
                    std::assert_matches!(token, Token::Literal("Hello"));
                } else {
                    std::assert_matches!(token, Token::Literal("\"World"));
                }
                call += 1;
            })))
            .sync_()
            .unwrap();
    }

    #[test]
    fn test_unescaped_token() {
        let mut stream = UnescapeStream::new("Hello\\n", DefaultScanner);

        stream
            .unescape_into(&mut FnSink(from_fn(move |token: TokenStr| match token {
                Token::Unescaped(c) => assert_eq!(c.as_str(), "\n"),
                Token::Literal(b) => assert_eq!(b, "Hello"),
            })))
            .sync_()
            .unwrap()
    }

    #[test]
    fn test_fallible_scanner_error_across_chunk_boundary() {
        let mut parts = ["\\", "\x01"].into_iter();
        let mut stream = UnescapeStream::new(
            FnSource(from_fn(move |_| parts.next())),
            ControlCharRejectScanner,
        );

        let err = stream
            .unescape_into(&mut FnSinkWithRemnant(from_fn(
                |_token: TokenStr| unreachable!(),
            )))
            .sync_()
            .unwrap_err();

        std::assert_matches!(err, TokenizeError::Escape(_));

        let mut parts = ["\x01"].into_iter();
        let mut stream = UnescapeStream::new(
            FnSource(from_fn(move |_| parts.next())),
            ControlCharRejectScanner,
        );

        let err = stream
            .unescape_into(&mut FnSinkWithRemnant(from_fn(
                |_token: TokenStr| unreachable!(),
            )))
            .sync_()
            .unwrap_err();

        std::assert_matches!(err, TokenizeError::Scanner(_));
    }

    #[test]
    fn test_surrogate_pair_split_across_four_chunks() {
        let parts = ["\\", "uD83D", "\\", "uDE00!"];
        assert_eq!(run_stream_test(parts).unwrap(), "😀!");
    }

    #[test]
    fn test_erratic_scanner_stream_resilience() {
        use alloc::string::String;

        /// An erratic scanner that obeys the Scanner invariant:
        /// - If `bytes[0] == b'\\'`, always returns `Ok(Some(0))`.
        /// - For literal bytes, halts erratically after 1..3 bytes to test chunk resumption.
        #[derive(Debug, Clone, Default)]
        struct ValidErraticScanner {
            call_count: usize,
        }

        #[sealed]
        impl scan::Scanner for ValidErraticScanner {
            type Error = core::convert::Infallible;

            fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Self::Error> {
                if bytes.is_empty() {
                    return Ok(None);
                }
                if bytes[0] == b'\\' {
                    return Ok(Some(0));
                }
                self.call_count += 1;
                // Every 2nd call, halt after 1 byte
                if self.call_count.is_multiple_of(2) {
                    let halt = 1.min(bytes.len());
                    Ok(Some(halt))
                } else {
                    for (i, &b) in bytes.iter().enumerate() {
                        if b == b'\\' {
                            return Ok(Some(i));
                        }
                    }
                    let len = 3.min(bytes.len());
                    Ok(Some(len))
                }
            }

            fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, Self::Error> {
                Ok(Some(byte == b'\\'))
            }
        }

        // SAFETY: ValidErraticScanner returns Ok(None) on empty input.
        unsafe impl StreamSafeScanner for ValidErraticScanner {}

        // Escape sequences split ACROSS CHUNK BOUNDARIES:
        // 1. `\n` split into `\` in chunk 0 and `n` in chunk 1
        // 2. Surrogate pair `\uD83D\uDE00` split into `\uD83D` in chunk 1 and `\uDE00` in chunk 2
        // 3. Hex escape `\u0041` split into `\u` in chunk 2 and `0041` in chunk 3
        let mut chunks = ["Hello \\", "n, world! \\uD83D", "\\uDE00! \\u", "0041"].into_iter();

        let mut stream = UnescapeStream::new(
            FnSource(from_fn(move |_| chunks.next())),
            ValidErraticScanner::default(),
        );

        let mut sink = String::new();
        stream.unescape_into(&mut sink).sync_().unwrap();

        assert_eq!(sink, "Hello \n, world! 😀! A");
    }
}
