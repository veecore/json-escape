//! JSON string unescaping infrastructure and iterators.
//!
//! This module provides high-performance, zero-allocation iterators and streaming adapters
//! for unescaping JSON string slices.
//!
//! # Module Architecture
//!
//! - **Single-Chunk Unescaping**:
//!   - [`unescape`]: Main entry point for unescaping a single [`Input`] with [`DefaultScanner`].
//!   - [`unescape_with_scanner`]: Accepts custom [`Scanner`] implementations (such as [`QuoteScanner`] or [`ControlCharRejectScanner`]).
//!   - [`unescape_maybe_quoted`]: Automatically strips surrounding ASCII quotes (`"..."`) if present.
//! - **Iterators & Adapters**:
//!   - [`Unescape`]: Low-level zero-copy iterator yielding [`Token`] tokens.
//!   - [`stream`]: Streaming unescapers ([`UnescapeStream`](stream::UnescapeStream)) for multi-chunk streams.
//!   - [`scan`]: Boundary scanners and validators ([`Scanner`]).
//!   - [`token`]: Token definitions ([`Token`], [`UnescapedToken`], [`LiteralToken`]).
//!
//! # Type Aliases
//!
//! - [`TokenResult<'a, E>`]: Alias for `Result<Token<'a>, TokenizeError<E>>`.
//! - [`TokenStep<'a, E>`]: Alias for `Option<TokenResult<'a, E>>`.
//! - [`LiteralTokenResult<E>`]: Alias for `Result<LiteralToken<'static>, E>`.

pub(crate) mod consts;
/// Scanner abstractions and combinators.
pub mod scan;
/// Provides streaming state machine ([`UnescapeStream`](stream::UnescapeStream)) and macros for multi-chunk streams.
#[cfg(feature = "stream")]
pub mod stream;
pub mod token;

pub use crate::input::Input;
pub use scan::{
    ControlCharRejectScanner, DefaultScanner, FusedScanner, JsonScanner, QuoteScanner, Scanner,
};
pub use token::{LiteralToken, Token, TokensExt, UnescapedToken};

use crate::error::TokenizeError;
use crate::utils::utf8::unquote_range;
use core::iter::FusedIterator;

// =============================================================================
// Struct & Enum Definitions
// =============================================================================

pub type UnescapeStr<'a, S = DefaultScanner> = Unescape<&'a str, S>;
pub type UnescapeBytes<'a, S = DefaultScanner> = Unescape<&'a [u8], S>;

// The result item type returned when tokenizing an unescaped string.
pub type TokenResult<S, E> = Result<Token<S>, TokenizeError<E>>;
pub type TokenStep<S, E> = Option<TokenResult<S, E>>;
pub type LiteralTokenResult<E> = Result<&'static [u8], TokenizeError<E>>;

/// An iterator that yields [`Token`]s representing pieces of an unescaped JSON string.
#[derive(Clone, Debug)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Unescape<I, S = DefaultScanner> {
    pub(crate) original: I,
    pub(crate) cursor: usize,
    pub(crate) scanner: S,
}

// =============================================================================
// Module Entry Points & Constructor Functions
// =============================================================================

/// Creates a JSON string unescaper using [`DefaultScanner`].
///
/// Accepts any sealed [`Input`] type, including byte slices, strings, owned
/// buffers, and `bytes::Bytes` when the `bytes` feature is enabled.
#[inline]
pub fn unescape<I>(input: I) -> Unescape<I, DefaultScanner>
where
    I: Input,
{
    Unescape::with_scanner(input, DefaultScanner)
}

/// Decodes four hexadecimal ASCII bytes into a `u16` value.
/// Returns `None` if any of the bytes are not valid hexadecimal characters.
#[inline]
pub fn decode_four_hex_digits(a: u8, b: u8, c: u8, d: u8) -> Option<u16> {
    let v0 = consts::FAST_HEX[a as usize];
    let v1 = consts::FAST_HEX[b as usize];
    let v2 = consts::FAST_HEX[c as usize];
    let v3 = consts::FAST_HEX[d as usize];
    if (v0 | v1 | v2 | v3) != 0xFF {
        Some(((v0 as u16) << 12) | ((v1 as u16) << 8) | ((v2 as u16) << 4) | (v3 as u16))
    } else {
        None
    }
}

/// Creates a JSON string unescaper using a `QuoteScanner`.
/// This scanner stops processing when it encounters an unescaped double quote (`"`).
#[inline]
pub fn unescape_until_quote<I>(input: I) -> Unescape<I, QuoteScanner>
where
    I: Input,
{
    Unescape::with_scanner(input, QuoteScanner)
}

/// Creates a JSON string unescaper that transparently strips surrounding quotes if present.
#[inline]
pub fn unescape_maybe_quoted<I>(input: I) -> Unescape<I::Slice, DefaultScanner>
where
    I: Input,
    I::View: AsRef<[u8]>,
    I::Slice: Input,
{
    unescape(input.slice(unquote_range(input.as_view().as_ref())))
}

#[inline]
#[allow(missing_docs)]
pub fn unescape_maybe_quoted_with_scanner<I, S>(input: I, s: S) -> Unescape<I::Slice, S>
where
    I: Input,
    I::View: AsRef<[u8]>,
    I::Slice: Input,
{
    unescape_with_scanner(input.slice(unquote_range(input.as_view().as_ref())), s)
}

/// Creates a JSON string unescaper backed by a custom [`Scanner`].
#[inline(always)]
pub fn unescape_with_scanner<I, S>(input: I, s: S) -> Unescape<I, S>
where
    I: Input,
{
    Unescape::with_scanner(input, s)
}

/// Scans a single byte against `scanner` to determine if it is a literal byte or escape boundary.
#[inline]
pub fn unescape_byte<S: Scanner>(
    byte: u8,
    scanner: &mut S,
) -> Option<Result<LiteralToken<u8>, S::Error>> {
    let slice = crate::utils::utf8::byte_as_static_slice(byte);
    let result = scanner.scan(slice).transpose()?;
    match result {
        Ok(pos) => {
            if pos > 0 {
                Some(Ok(byte))
            } else {
                None
            }
        }
        Err(err) => Some(Err(err)),
    }
}

// =============================================================================
// Constructors
// =============================================================================

impl<'a> Unescape<&'a [u8], DefaultScanner> {
    /// Creates a new tokenizing iterator for the given byte slice using the default scanner.
    #[inline]
    pub const fn new(bytes: &'a [u8]) -> Self {
        Self {
            original: bytes,
            cursor: 0,
            scanner: DefaultScanner,
        }
    }
}

impl<'a> Unescape<&'a str, DefaultScanner> {
    /// Creates a new tokenizing iterator for the given string slice using the default scanner.
    #[inline]
    pub const fn from_str(s: &'a str) -> Self {
        Self {
            original: s,
            cursor: 0,
            scanner: DefaultScanner,
        }
    }
}

// =============================================================================
// Unescape Implementations
// =============================================================================

impl_tokenizer!(
    tokenizer: Unescape,
    mode: fallible,
    view_bound: AsRef<[u8]>,
    item: TokenResult<I::Slice, S::Error>,
    transform_fn: UnescapedToken::parse_at_backslash,
    token_variant: Unescaped
);

#[sealed::sealed]
impl<I, S> token::Repairable for Unescape<I, S>
where
    I: Input,
    I::View: AsRef<[u8]>,
    S: Scanner,
{
    type Error = TokenizeError<S::Error>;

    #[inline]
    fn repair(&mut self, err: Self::Error) {
        let remnant = self.original.remnant(self.cursor);
        let bytes = remnant.as_ref();
        let total_remnant = self.original.total_bytes() - self.cursor;
        let skip_len = match err {
            TokenizeError::Escape(ue) => ue.skip_len(),
            TokenizeError::Scanner(se) => self.scanner.recover(&se, bytes),
        };
        let skip_len = skip_len.min(total_remnant);

        // SAFETY: `skip_len` is clamped to available unconsumed bytes.
        unsafe {
            self.advance_remnant_unchecked(skip_len);
        }
    }
}

impl<I, S: FusedScanner> FusedIterator for Unescape<I, S>
where
    I: Input,
    I::View: AsRef<[u8]>,
    S: Scanner,
{
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::error::{InvalidEscapeError, TokenizeError, UnescapeErrorKind};
    use crate::{TokensExt, UnescapeError};
    use alloc::borrow::Cow;
    use alloc::string::String;
    use core::fmt::Write;

    #[test]
    fn test_empty_string() {
        let mut iter = Unescape::new(b"");
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_pure_literal() {
        let mut iter = Unescape::new(b"hello world");
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Literal(b"hello world".as_slice())))
        );
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_simple_escapes() {
        let mut iter = Unescape::new(b"a\\nb\\tc");
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"a".as_slice()))));
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Unescaped(UnescapedToken::from_char('\n'))))
        );
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"b".as_slice()))));
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Unescaped(UnescapedToken::from_char('\t'))))
        );
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"c".as_slice()))));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_starts_with_escape() {
        let mut iter = Unescape::new(b"\\nhello");
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Unescaped(UnescapedToken::from_char('\n'))))
        );
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"hello".as_slice()))));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_ends_with_escape() {
        let mut iter = Unescape::new(b"hello\\n");
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"hello".as_slice()))));
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Unescaped(UnescapedToken::from_char('\n'))))
        );
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_unicode_and_surrogate() {
        let mut iter = Unescape::new(b"A is \\u0041, smiley is \\uD83D\\uDE00!");
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"A is ".as_slice()))));
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Unescaped(UnescapedToken::from_char('A'))))
        );
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Literal(b", smiley is ".as_slice())))
        );
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Unescaped(UnescapedToken::from_char('😀'))))
        );
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"!".as_slice()))));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_invalid_escape_yields_literal_first() {
        let mut iter = Unescape::new(b"ValidPart\\zInvalid");
        // First, we get the valid literal part.
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Literal(b"ValidPart".as_slice())))
        );
        // Then, we get the error.
        let err = iter.next().unwrap().unwrap_err();
        let expected_ue = UnescapeError {
            kind: UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: b'z' }),
            offset: core::num::NonZeroU8::new(1).unwrap(),
        };
        assert_eq!(err, TokenizeError::Escape(expected_ue));
        // The iterator should keep erroring
        assert_eq!(iter.remnant(), b"\\zInvalid");
        assert_eq!(iter.next(), Some(Err(TokenizeError::Escape(expected_ue))));
    }

    #[test]
    fn test_sticky_error_behavior() {
        let mut iter = Unescape::new(b"a\\zb");
        assert_eq!(iter.next(), Some(Ok(Token::Literal(b"a".as_slice()))));

        // First error
        let err1 = iter.next().unwrap().unwrap_err();
        assert!(matches!(
            err1,
            TokenizeError::Escape(UnescapeError {
                kind: UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: b'z' }),
                ..
            })
        ));
        assert_eq!(iter.remnant(), b"\\zb");

        // Second call should yield the same error
        let err2 = iter.next().unwrap().unwrap_err();
        assert_eq!(err1, err2);
        assert_eq!(iter.remnant(), b"\\zb");
    }

    #[test]
    fn test_incomplete_escape_at_end() {
        let mut iter = Unescape::new(b"ValidPart\\u12");
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Literal(b"ValidPart".as_slice())))
        );

        // Before consuming the error, check the remnant.
        assert_eq!(iter.remnant(), b"\\u12");

        let err = iter.next().unwrap().unwrap_err();
        let expected_ue = UnescapeError {
            kind: UnescapeErrorKind::UnexpectedEof,
            offset: core::num::NonZeroU8::new(4).unwrap(),
        };
        assert_eq!(err, TokenizeError::Escape(expected_ue));

        assert_eq!(iter.remnant(), b"\\u12");
        assert_eq!(iter.next(), Some(Err(TokenizeError::Escape(expected_ue))));
    }

    #[test]
    fn test_dangling_backslash() {
        let mut iter = Unescape::new(b"end with \\");
        assert_eq!(
            iter.next(),
            Some(Ok(Token::Literal(b"end with ".as_slice())))
        );
        let err = iter.next().unwrap().unwrap_err();
        assert!(matches!(
            err,
            TokenizeError::Escape(UnescapeError {
                kind: UnescapeErrorKind::UnexpectedEof,
                ..
            })
        ));
        assert_eq!(iter.next(), Some(Err(err)));
    }

    #[test]
    fn test_display_unescape_tokens() {
        let iter = Unescape::new(b"hello \\u0041\\nworld");
        let display = iter.map_lossy().display();
        assert_eq!(alloc::format!("{}", display), "hello A\nworld");
    }

    #[test]
    fn test_display_unescape_error() {
        let iter = Unescape::new(b"hello\\z");
        let mut out = String::new();
        write!(out, "{}", iter.repair().lossy().display()).unwrap();
        assert_eq!(out, "hello");
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_unescape_to_cow_borrowed() {
        let iter = Unescape::new(b"no escapes here");
        let cow: Cow<'_, [u8]> = iter.collect_as().unwrap();
        assert!(matches!(cow, Cow::Borrowed(_)));
        assert_eq!(*cow, *b"no escapes here");
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_unescape_to_cow_owned() {
        let iter = Unescape::new(b"has\\n an escape");
        let cow: Cow<'_, [u8]> = iter.collect_as().unwrap();
        assert!(matches!(cow, Cow::Owned(_)));
        assert_eq!(*cow, *b"has\n an escape");
    }

    #[test]
    #[should_panic(expected = "exceeds candidate length")]
    #[cfg(debug_assertions)]
    fn test_invalid_unescape_scanner_out_of_bounds_panics() {
        use sealed::sealed;

        #[derive(Debug, Clone, Default)]
        struct OutOfBoundsScanner;

        #[sealed]
        impl scan::Scanner for OutOfBoundsScanner {
            type Error = core::convert::Infallible;

            fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Self::Error> {
                if bytes.is_empty() {
                    return Ok(None);
                }
                Ok(Some(100))
            }

            fn scan_byte(&mut self, _byte: u8) -> Result<Option<bool>, Self::Error> {
                Ok(Some(false))
            }
        }

        let mut unescaper = Unescape::with_scanner(b"hello".as_slice(), OutOfBoundsScanner);
        let _ = unescaper.next();
    }
}
