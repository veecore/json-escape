//! High-performance, streaming JSON string escaping utilities.

pub(crate) mod consts;
pub mod scan;
pub mod token;

pub use crate::input::Input;
pub use scan::{DefaultScanner, FusedScanner, Scanner};
pub use token::{EscapedToken, Token, TokensExt};

use core::iter::FusedIterator;

/// An iterator over a string that yields [`Token`]s.
///
/// This is a low-level API for producing a JSON-escaped representation of a
/// string slice without allocation. It yields borrowed string slices for literal
/// parts and static string slices for the escape sequences themselves.
#[derive(Clone, Debug)]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Escape<I, S = DefaultScanner> {
    pub(crate) original: I,
    pub(crate) cursor: usize,
    pub(crate) scanner: S,
}

// =============================================================================
// Top-Level Functions
// =============================================================================

/// Creates an iterator that yields tokens of an escaped JSON string.
///
/// See the [module-level documentation](self) for more details.
#[inline]
pub fn escape<I>(s: I) -> Escape<I>
where
    I: Input,
{
    Escape::with_scanner(s, DefaultScanner)
}

/// Creates a JSON string escaper backed by a custom [`Scanner`].
#[inline]
pub fn escape_with_scanner<I, S>(s: I, scanner: S) -> Escape<I, S>
where
    I: Input,
    S: Scanner,
{
    Escape::with_scanner(s, scanner)
}

// =============================================================================
// Constructors
// =============================================================================

impl<'a> Escape<&'a str, DefaultScanner> {
    /// Creates a new tokenizing iterator for the given string slice using the default scanner.
    #[inline]
    pub const fn new(s: &'a str) -> Self {
        Self {
            original: s,
            cursor: 0,
            scanner: DefaultScanner,
        }
    }

    /// Creates a new tokenizing iterator for the given string slice using the default scanner.
    #[inline]
    pub const fn from_str(s: &'a str) -> Self {
        Self::new(s)
    }
}

// =============================================================================
// Escape Implementations
// =============================================================================

impl_tokenizer!(
    tokenizer: Escape,
    mode: infallible,
    view_bound: AsRef<str>,
    item: Token<I::Slice>,
    transform_fn: EscapedToken::parse_at_str,
    token_variant: Escaped
);

impl<I, S: FusedScanner> FusedIterator for Escape<I, S>
where
    I: Input,
    I::View: AsRef<str>,
    S: Scanner,
{
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use alloc::borrow::Cow;

    #[test]
    fn test_escape_no_escapes() {
        let mut iter = Escape::from_str("hello world");
        assert_eq!(iter.next(), Some(Token::Literal("hello world")));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_escape_simple() {
        let mut iter = Escape::from_str("hello\nworld");
        assert_eq!(iter.next(), Some(Token::Literal("hello")));
        assert_eq!(iter.next(), Some(Token::Escaped(EscapedToken::NEWLINE)));
        assert_eq!(iter.next(), Some(Token::Literal("world")));
        assert_eq!(iter.next(), None);
    }

    #[test]
    fn test_display_escape_tokens() {
        let iter = Escape::from_str("a\"b\tc");
        assert_eq!(alloc::format!("{}", iter), r#"a\"b\tc"#);
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_escape_to_cow_borrowed() {
        let iter = Escape::from_str("no escapes here");
        let cow: Cow<'_, str> = iter.collect_as();
        assert!(matches!(cow, Cow::Borrowed(_)));
        assert_eq!(cow, "no escapes here");
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_escape_to_cow_owned() {
        let iter = Escape::from_str("has\n an escape");
        let cow: Cow<'_, str> = iter.collect_as();
        assert!(matches!(cow, Cow::Owned(_)));
        assert_eq!(cow, r#"has\n an escape"#);
    }
}
