macro_rules! impl_tokenizer {
    (
        tokenizer: $tokenizer:ident,
        mode: $mode:ident,
        view_bound: $view_bound:path,
        item: $item:ty,
        transform_fn: $transform_fn:path,
        token_variant: $token_variant:ident
    ) => {
        impl<I, S> $tokenizer<I, S> {
            /// Constructs a tokenizer using a custom boundary scanner.
            #[inline(always)]
            pub const fn with_scanner(input: I, scanner: S) -> Self {
                Self {
                    original: input,
                    cursor: 0,
                    scanner,
                }
            }

            #[inline]
            pub fn map_input<U, F>(self, f: F) -> $tokenizer<U, S>
            where
                F: FnOnce(I) -> U,
            {
                $tokenizer {
                    original: f(self.original),
                    cursor: self.cursor,
                    scanner: self.scanner,
                }
            }

            impl_tokenizer!(@map_lossy $mode, $tokenizer, S);

            /// Returns the remaining unprocessed view of the input.
            #[inline]
            pub fn view_remnant(&self) -> I::View
            where
                I: Input,
            {
                self.original.remnant(self.cursor)
            }

            /// Returns the remaining unprocessed view of the input.
            #[inline(always)]
            pub fn remnant(&self) -> I::Slice
            where
                I: Input,
            {
                self.original.slice_off(self.cursor)
            }

            /// Returns the total number of raw input bytes processed from the source so far.
            #[inline(always)]
            pub const fn bytes_consumed(&self) -> usize {
                self.cursor
            }

            /// Returns `true` if all input has been fully consumed.
            #[inline]
            pub fn is_exhausted(&self) -> bool
            where
                I: Input,
            {
                self.unconsumed_bytes() == 0
            }

            /// Returns a shared reference to the underlying scanner.
            #[inline]
            pub fn scanner(&self) -> &S {
                &self.scanner
            }

            /// Returns a mutable reference to the underlying scanner.
            #[inline]
            pub fn scanner_mut(&mut self) -> &mut S {
                &mut self.scanner
            }

            #[inline]
            pub(crate) fn unconsumed_bytes(&self) -> usize
            where
                I: Input,
            {
                self.original.total_bytes() - self.cursor
            }

            #[inline]
            pub(crate) fn take_from_remnant(&mut self, n: usize) -> I::Slice
            where
                I: Input,
            {
                // SAFETY: Caller guarantees `n` bytes are available in remnant and on valid character/byte boundaries.
                let slice = unsafe { self.original.slice_unchecked(self.cursor..self.cursor + n) };
                self.cursor += n;
                slice
            }

            #[inline]
            pub(crate) unsafe fn advance_remnant_unchecked(&mut self, n: usize) {
                self.cursor += n;
            }
        }

        #[sealed::sealed]
        impl<I, S> token::UnreadBytes for $tokenizer<I, S> {
            /// Rewinds the unparsed input stream by `n` bytes without bounds checking.
            ///
            /// # Safety
            /// `n` must be less than or equal to `self.bytes_consumed()`.
            #[inline]
            unsafe fn unread_bytes_unchecked(&mut self, n: usize) {
                debug_assert!(
                    n <= self.bytes_consumed(),
                    "cannot rewind {n} bytes: only {} bytes consumed",
                    self.bytes_consumed()
                );
                self.cursor -= n;
            }
        }

        #[sealed::sealed]
        impl<I, S> token::RemainingBytes for $tokenizer<I, S>
        where
            I: $crate::input::Input,
            I::View: AsRef<[u8]>,
        {
            #[inline]
            fn remaining_bytes(&self) -> impl AsRef<[u8]> + '_ {
                self.view_remnant()
            }
        }

        impl<I, S> Iterator for $tokenizer<I, S>
        where
            I: Input,
            I::View: $view_bound,
            S: Scanner,
        {
            type Item = $item;

            #[inline(always)]
            fn next(&mut self) -> Option<Self::Item> {
                let view = self.original.remnant(self.cursor);
                let view = view.as_ref();
                let pos = impl_tokenizer!(@scan_step $mode, self, view);
                debug_assert!(
                    pos <= self.original.total_bytes() - self.cursor,
                    "scanner scan offset ({}) exceeds candidate length ({})",
                    pos,
                    self.original.total_bytes() - self.cursor
                );

                if pos > 0 {
                    let literal = self.take_from_remnant(pos);
                    impl_tokenizer!(@wrap_literal $mode, literal)
                } else {
                    impl_tokenizer!(@transform_step $mode, self, view, $transform_fn, $token_variant)
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                (0, Some(self.unconsumed_bytes()))
            }
        }

        impl_iterator_traits!($mode $tokenizer<I, S>);
    };

    // -------------------------------------------------------------------------
    // Sub-rules: Lossy Mapping
    // -------------------------------------------------------------------------
    (@map_lossy fallible, $tokenizer:ident, $S:ident) => {
        #[inline]
        pub fn map_lossy(self) -> $tokenizer<$crate::utils::utf8::Utf8Lossy<I>, $S> {
            self.map_input($crate::utils::utf8::Utf8Lossy)
        }
    };
    (@map_lossy infallible, $tokenizer:ident, $S:ident) => {};

    // -------------------------------------------------------------------------
    // Sub-rules: Scan Step
    // -------------------------------------------------------------------------
    (@scan_step infallible, $self:ident, $view:ident) => {
        $self.scanner.scan($view)?
    };
    (@scan_step fallible, $self:ident, $view:ident) => {
        match $self.scanner.scan($view).transpose()? {
            Ok(pos) => pos,
            Err(err) => return Some(Err($crate::error::TokenizeError::Scanner(err))),
        }
    };

    // -------------------------------------------------------------------------
    // Sub-rules: Wrap Literal
    // -------------------------------------------------------------------------
    (@wrap_literal infallible, $literal:expr) => {
        Some(Token::Literal($literal))
    };
    (@wrap_literal fallible, $literal:expr) => {
        Some(Ok(Token::Literal($literal)))
    };

    // -------------------------------------------------------------------------
    // Sub-rules: Transform Step
    // -------------------------------------------------------------------------
    (@transform_step infallible, $self:ident, $view:ident, $transform_fn:path, $token_variant:ident) => {{
        let consumed = $transform_fn($view)?;
        // SAFETY: `consumed.consumed` is within bounds and on valid character boundaries.
        unsafe {
            $self.advance_remnant_unchecked(consumed.consumed);
        }
        Some(Token::$token_variant(consumed.token))
    }};
    (@transform_step fallible, $self:ident, $view:ident, $transform_fn:path, $token_variant:ident) => {{
        match $transform_fn($view.as_ref()) {
            // SAFETY: `consumed.consumed` is exact byte count consumed.
            Ok(consumed) => unsafe {
                $self.advance_remnant_unchecked(consumed.consumed);
                Some(Ok(Token::$token_variant(consumed.token)))
            },
            Err(err) => Some(Err($crate::error::TokenizeError::Escape(err))),
        }
    }};
}

#[cfg(test)]
mod tests {
    use crate::input::Input;

    // -------------------------------------------------------------------------
    // Infallible Tokenizer Generic Tests
    // -------------------------------------------------------------------------
    mod infallible {
        use super::*;
        use crate::escape::scan::{DefaultScanner, Scanner};
        use crate::escape::token::{self, EscapedToken, Token, UnreadBytes};

        #[derive(Clone, Debug)]
        pub struct MockInfallibleTokenizer<I, S = DefaultScanner> {
            original: I,
            cursor: usize,
            scanner: S,
        }

        impl_tokenizer!(
            tokenizer: MockInfallibleTokenizer,
            mode: infallible,
            view_bound: AsRef<str>,
            item: Token<I::Slice>,
            transform_fn: EscapedToken::parse_at_str,
            token_variant: Escaped
        );

        #[derive(Clone, Debug)]
        pub struct TriggerScanner {
            pub trigger: u8,
        }

        impl Scanner for TriggerScanner {
            fn scan(&mut self, text: &str) -> Option<usize> {
                if text.is_empty() {
                    return None;
                }
                text.bytes()
                    .position(|b| b == self.trigger)
                    .or(Some(text.len()))
            }
        }

        #[test]
        fn test_pure_literal() {
            let input = "hello world";
            let mut tok = MockInfallibleTokenizer::with_scanner(input, DefaultScanner);
            assert_eq!(tok.bytes_consumed(), 0);
            assert_eq!(tok.unconsumed_bytes(), 11);
            assert!(!tok.is_exhausted());

            let token = tok.next().unwrap();
            match token {
                Token::Literal(lit) => assert_eq!(lit, "hello world"),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 11);
            assert!(tok.is_exhausted());
            assert_eq!(tok.next(), None);
        }

        #[test]
        fn test_mixed_literals_and_escapes() {
            let input = "hello\"world\n";
            let mut tok = MockInfallibleTokenizer::with_scanner(input, DefaultScanner);

            match tok.next().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, "hello"),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 5);
            assert_eq!(tok.remnant(), "\"world\n");

            match tok.next().unwrap() {
                Token::Escaped(esc) => assert_eq!(esc.as_str(), "\\\""),
                _ => panic!("expected escaped quote"),
            }
            assert_eq!(tok.bytes_consumed(), 6);
            assert_eq!(tok.remnant(), "world\n");

            match tok.next().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, "world"),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 11);

            match tok.next().unwrap() {
                Token::Escaped(esc) => assert_eq!(esc.as_str(), "\\n"),
                _ => panic!("expected escaped newline"),
            }
            assert_eq!(tok.bytes_consumed(), 12);
            assert!(tok.is_exhausted());
            assert_eq!(tok.next(), None);
        }

        #[test]
        fn test_rewind_unread_bytes() {
            let input = "hello\"world";
            let mut tok = MockInfallibleTokenizer::with_scanner(input, DefaultScanner);

            match tok.next().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, "hello"),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 5);

            // Rewind 5 bytes
            // SAFETY: Exactly 5 bytes were consumed by the literal "hello".
            unsafe {
                tok.unread_bytes_unchecked(5);
            }
            assert_eq!(tok.bytes_consumed(), 0);
            assert_eq!(tok.remnant(), "hello\"world");

            // Consume again
            match tok.next().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, "hello"),
                _ => panic!("expected literal"),
            }
            match tok.next().unwrap() {
                Token::Escaped(esc) => assert_eq!(esc.as_str(), "\\\""),
                _ => panic!("expected escaped quote"),
            }
            match tok.next().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, "world"),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.next(), None);
        }

        #[test]
        fn test_custom_trigger_scanner() {
            let input = "abc@def#ghi";
            let mut tok =
                MockInfallibleTokenizer::with_scanner(input, TriggerScanner { trigger: b'@' });
            assert_eq!(tok.scanner().trigger, b'@');
            tok.scanner_mut().trigger = b'@';

            match tok.next().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, "abc"),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 3);
            assert_eq!(tok.remnant(), "@def#ghi");
        }

        #[test]
        fn test_map_input() {
            let input = "abc\"def";
            let tok = MockInfallibleTokenizer::with_scanner(input, DefaultScanner);
            let mapped = tok.map_input(|s| s);
            assert_eq!(mapped.bytes_consumed(), 0);
        }
    }

    // -------------------------------------------------------------------------
    // Fallible Tokenizer Generic Tests
    // -------------------------------------------------------------------------
    mod fallible {
        use super::*;
        use crate::error::TokenizeError;
        use crate::unescape::TokenResult;
        use crate::unescape::scan::{ControlCharRejectScanner, DefaultScanner, Scanner};
        use crate::unescape::token::{self, RemainingBytes, Token, UnescapedToken};

        #[derive(Clone, Debug)]
        pub struct MockFallibleTokenizer<I, S = DefaultScanner> {
            original: I,
            cursor: usize,
            scanner: S,
        }

        impl_tokenizer!(
            tokenizer: MockFallibleTokenizer,
            mode: fallible,
            view_bound: AsRef<[u8]>,
            item: TokenResult<I::Slice, S::Error>,
            transform_fn: UnescapedToken::parse_at_backslash,
            token_variant: Unescaped
        );

        #[test]
        fn test_pure_literal() {
            let input: &[u8] = b"hello world";
            let mut tok = MockFallibleTokenizer::with_scanner(input, DefaultScanner);
            assert_eq!(tok.bytes_consumed(), 0);
            assert_eq!(tok.unconsumed_bytes(), 11);
            assert!(!tok.is_exhausted());

            let token = tok.next().unwrap().unwrap();
            match token {
                Token::Literal(lit) => assert_eq!(lit, b"hello world".as_slice()),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 11);
            assert!(tok.is_exhausted());
            assert_eq!(tok.next(), None);
        }

        #[test]
        fn test_mixed_literals_and_escapes() {
            let input: &[u8] = br#"hello\"world\n"#;
            let mut tok = MockFallibleTokenizer::with_scanner(input, DefaultScanner);

            match tok.next().unwrap().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, b"hello".as_slice()),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 5);
            assert_eq!(tok.remaining_bytes().as_ref(), br#"\"world\n"#);

            match tok.next().unwrap().unwrap() {
                Token::Unescaped(esc) => assert_eq!(esc.as_str(), "\""),
                _ => panic!("expected unescaped quote"),
            }
            assert_eq!(tok.bytes_consumed(), 7);

            match tok.next().unwrap().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, b"world".as_slice()),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 12);

            match tok.next().unwrap().unwrap() {
                Token::Unescaped(esc) => assert_eq!(esc.as_str(), "\n"),
                _ => panic!("expected unescaped newline"),
            }
            assert_eq!(tok.bytes_consumed(), 14);
            assert!(tok.is_exhausted());
            assert_eq!(tok.next(), None);
        }

        #[test]
        fn test_escape_error_propagation() {
            let input: &[u8] = br#"foo\xbar"#;
            let mut tok = MockFallibleTokenizer::with_scanner(input, DefaultScanner);

            match tok.next().unwrap().unwrap() {
                Token::Literal(lit) => assert_eq!(lit, b"foo".as_slice()),
                _ => panic!("expected literal"),
            }
            assert_eq!(tok.bytes_consumed(), 3);

            // Encounter invalid escape \x: yields TokenizeError::Escape and cursor stays at 3
            match tok.next().unwrap() {
                Err(TokenizeError::Escape(_)) => {}
                other => panic!("expected Escape error, got {:?}", other),
            }
            assert_eq!(tok.bytes_consumed(), 3);
        }

        #[test]
        fn test_scanner_error_propagation() {
            let input: &[u8] = b"\x00invalid";
            let mut tok = MockFallibleTokenizer::with_scanner(input, ControlCharRejectScanner);

            match tok.next().unwrap() {
                Err(TokenizeError::Scanner(_)) => {}
                other => panic!("expected Scanner error, got {:?}", other),
            }
            assert_eq!(tok.bytes_consumed(), 0);
        }

        #[test]
        fn test_map_lossy() {
            let input: &[u8] = b"abc";
            let tok = MockFallibleTokenizer::with_scanner(input, DefaultScanner);
            let lossy_tok = tok.map_lossy();
            assert_eq!(lossy_tok.bytes_consumed(), 0);
        }
    }
}
