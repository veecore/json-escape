//! Error types and result type aliases for JSON string tokenization and decoding.
//!
//! # Error Types
//!
//! - [`UnescapeError`]: Detailed syntax error encountered while decoding a JSON escape sequence (e.g. invalid hex, lone surrogate, unexpected EOF).
//! - [`TokenizeError<E>`]: Top-level error wrapping either a syntax [`UnescapeError`] or a custom scanner error `E`.
//! - [`Utf8TokenizeError<E>`]: Top-level error wrapping UTF-8 decoding failures, syntax errors, or scanner errors.
//!
//! # Type Aliases
//!
//! - [`TokenizeResult<T, E>`]: `Result<T, TokenizeError<E>>`
//! - [`Utf8TokenizeResult<T, E>`]: `Result<T, Utf8TokenizeError<E>>`

use crate::unescape::token::Token;
use core::convert::Infallible;
use core::fmt;
use core::str::Utf8Error;
// =============================================================================
// Layout assertion
// =============================================================================

const _: () = {
    #[cfg(feature = "alloc")]
    {
        use alloc::borrow::Cow;
        assert!(size_of::<Result<Cow<str>, Utf8TokenizeError>>() == size_of::<Cow<str>>());
    }

    // Token<'_> is 16 bytes (2 words). Result<Token, TokenizeError> adds 8 bytes for outer enum tag (24 bytes).
    assert!(size_of::<Result<Token<&str>, TokenizeError>>() == 24);
};

/// Result type for fallible tokenization operations producing `T`.
pub type TokenizeResult<T, E = Infallible> = Result<T, TokenizeError<E>>;

/// Result type for fallible string-decoding tokenization operations producing `T`.
pub type Utf8TokenizeResult<T, E = Infallible> = Result<T, Utf8TokenizeError<E>>;

// =============================================================================
// Struct & Enum Definitions
// =============================================================================

/// An unescaped ASCII control character (byte < 0x20) was found in a JSON string.
///
/// Produced by [`ControlCharRejectScanner`](crate::unescape::ControlCharRejectScanner) and [`JsonScanner`](crate::unescape::JsonScanner).
/// According to RFC 8259 §7, control characters *must* be escaped inside JSON strings.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ControlCharError {
    /// The control byte that was found.
    pub found: u8,
}

/// Details of an invalid escape sequence error.
#[derive(Copy, Eq, PartialEq, Clone, Debug)]
#[non_exhaustive]
pub struct InvalidEscapeError {
    /// The invalid character found after a `\`.
    pub found: u8,
}

/// Details of an invalid hex digit error within a `\uXXXX` sequence.
#[derive(Copy, Eq, PartialEq, Clone, Debug)]
#[non_exhaustive]
pub struct InvalidHexError {
    /// The non-hex character that was found.
    pub found: u8,
}

/// Details of a lone UTF-16 surrogate error.
#[derive(Copy, Eq, PartialEq, Clone, Debug)]
#[non_exhaustive]
pub struct LoneSurrogateError {
    /// The 16-bit surrogate code point.
    pub surrogate: u16,
}

/// The specific kind of error that can occur during JSON string unescaping.
///
/// This enum covers all possible failures described by the JSON standard for string contents.
#[derive(Copy, Eq, PartialEq, Clone, Debug)]
#[non_exhaustive]
pub enum UnescapeErrorKind {
    /// Found a backslash followed by an unexpected character (e.g., `\x`).
    InvalidEscape(InvalidEscapeError),

    /// Found `\u` but the following characters were not 4 valid hex digits.
    InvalidHex(InvalidHexError),

    /// The `\u` sequence yielded a lone high or low surrogate without a matching pair.
    LoneSurrogate(LoneSurrogateError),

    /// Input ended unexpectedly while parsing an escape sequence (e.g., `\u12`).
    UnexpectedEof,
}

/// An error that can occur during the JSON string unescaping process.
///
/// When an iterator encounters an invalid or incomplete escape, it returns an
/// `Err(UnescapeError)` describing the problem. In the streaming API, the iterator then remains in an
/// **error state**: subsequent calls will continue to return that same
/// error (i.e., the error is idempotent). This makes the behavior deterministic for callers that check the
/// first error and then stop.
///
/// Errors are classified by the precise condition encountered. The difference between
/// `UnexpectedEof` and `LoneSurrogate` is important:
/// - `UnexpectedEof` means **we couldn't decide** because the input ended too early.
/// - `LoneSurrogate` means **we did decide**—we saw a full `\\uXXXX` high surrogate,
///   and the following input proves a pair will not follow.
///
/// #### Concrete examples
///
/// 1) A high surrogate followed by other data (not a `\\u` low-surrogate) → `LoneSurrogate`:
///
/// ```rust
/// use json_escape::{unescape, error::{UnescapeErrorKind, LoneSurrogateError}};
///
/// let mut iter = unescape(r"\uD83D more data");
/// let err = iter.next().unwrap().unwrap_err();
/// assert!(matches!(err.kind(), UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: 0xD83D, .. })));
///
/// // Subsequent calls return the same error (iterator remains in the same error state).
/// let err = iter.next().unwrap().unwrap_err();
/// assert!(matches!(err.kind(), UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: 0xD83D, .. })));
/// ```
///
/// 2) An invalid escape character → `InvalidEscape`:
///
/// ```rust
/// use json_escape::{unescape, error::{UnescapeErrorKind, InvalidEscapeError}};
///
/// let mut iter = unescape(r"\q"); // `\q` is not a defined escape
/// let err = iter.next().unwrap().unwrap_err();
/// assert!(matches!(err.kind(), UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: b'q', .. })));
/// ```
///
/// 3) A malformed `\\u` with a non-hex character → `InvalidHex`:
///
/// ```rust
/// use json_escape::{unescape, error::{UnescapeErrorKind, InvalidHexError}};
///
/// let mut iter = unescape(r"\uZ");
/// let err = iter.next().unwrap().unwrap_err();
/// assert!(matches!(err.kind(), UnescapeErrorKind::InvalidHex(InvalidHexError { found: b'Z', .. })));
/// ```
///
/// 4) Truncated / incomplete input ⇒ `UnexpectedEof`:
///
/// ```rust
/// use json_escape::{unescape, error::UnescapeErrorKind};
///
/// // a) truncated after the first \uXXXX (no following bytes yet)
/// let mut iter = unescape(r"\uD83D");
/// let err = iter.next().unwrap().unwrap_err();
/// assert!(matches!(err.kind(), UnescapeErrorKind::UnexpectedEof));
///
/// // b) starts a second \u but is truncated before hex digits
/// let mut iter = unescape(r"\uD83D\u");
/// let err = iter.next().unwrap().unwrap_err();
/// assert!(matches!(err.kind(), UnescapeErrorKind::UnexpectedEof));
///
/// // c) a lone backslash at end of input
/// let mut iter = unescape("\\");
/// let err = iter.next().unwrap().unwrap_err();
/// assert!(matches!(err.kind(), UnescapeErrorKind::UnexpectedEof));
/// ```
///
/// **Note**: This behavior intentionally mirrors common JSON parsers (e.g.,
/// `serde_json`, Go's `encoding/json`) for the EOF vs. semantic error distinction.
#[derive(Copy, Eq, PartialEq, Clone, Debug)]
pub struct UnescapeError {
    /// The specific kind of unescaping error.
    pub(crate) kind: UnescapeErrorKind,
    /// The byte offset from the start of the escape sequence (`\`) where the
    /// error was detected.
    ///
    /// This is guaranteed to be less than 12, as the maximum escape sequence
    /// is `\uXXXX\uXXXX`.
    pub(crate) offset: core::num::NonZeroU8,
}

/// An error that occurred while tokenizing a JSON string.
///
/// This is the [`Item`](Iterator::Item) error type of [`Unescape`](crate::Unescape).
/// It wraps two distinct failure modes:
///
/// - **`Escape`** — a `\`-escape sequence was malformed (wrong character, bad hex
///   digits, lone surrogate, truncated input). See [`UnescapeError`] for details.
/// - **`Scanner`** — the scanner detected an illegal *source* byte before any `\`
///   (e.g. an unescaped ASCII control character). The concrete error type `E` is
///   determined by the [`Scanner`](crate::unescape::scan::Scanner) in use.
///
/// For the default scanner ([`DefaultScanner`](crate::unescape::scan::DefaultScanner)),
/// `E = `[`Infallible`] and the `Scanner` variant can never be constructed, so
/// `TokenizeError<Infallible>` is effectively isomorphic to `UnescapeError`.
///
/// # Converting to/from `UnescapeError`
///
/// ```
/// use json_escape::{unescape, UnescapeError, TokenizeError};
/// use core::convert::Infallible;
///
/// // Obtain an UnescapeError
/// let err: UnescapeError = unescape(b"\\z").next().unwrap().unwrap_err().into_escape();
///
/// // From UnescapeError → TokenizeError<Infallible>
/// let pe: TokenizeError = TokenizeError::from(err);
///
/// // TokenizeError<Infallible> → UnescapeError (always safe)
/// let ue: UnescapeError = pe.into_escape();
/// assert_eq!(ue, err);
/// ```
#[derive(Copy, Clone, Debug, Eq)]
pub enum TokenizeError<E = Infallible> {
    /// A `\`-escape sequence was malformed.
    Escape(UnescapeError),
    /// The scanner detected an illegal source byte.
    Scanner(E),
}

/// An error that can occur when decoding the final byte stream to a UTF-8 string.
///
/// Wraps either a tokenization error ([`TokenizeError<E>`]) or an invalid UTF-8
/// error ([`Utf8Error`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Utf8TokenizeError<E = Infallible> {
    /// The unescaped literal byte sequence was not valid UTF-8.
    Utf8(Utf8Error),
    /// A tokenization error occurred (syntax error or scanner error).
    Tokenize(TokenizeError<E>),
}

// =============================================================================
// ControlCharError Implementations
// =============================================================================

impl fmt::Display for ControlCharError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "unescaped control character in JSON string: 0x{:02X}",
            self.found
        )
    }
}

impl core::error::Error for ControlCharError {}

// =============================================================================
// InvalidEscapeError Implementations
// =============================================================================

impl fmt::Display for InvalidEscapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid escape: '\\0x{:02X}'", self.found)
    }
}

impl core::error::Error for InvalidEscapeError {}

// =============================================================================
// InvalidHexError Implementations
// =============================================================================

impl fmt::Display for InvalidHexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid hex digit '0x{:02X}'", self.found)
    }
}

impl core::error::Error for InvalidHexError {}

// =============================================================================
// LoneSurrogateError Implementations
// =============================================================================

impl fmt::Display for LoneSurrogateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "invalid unicode sequence: lone surrogate found: 0x{:04X}",
            self.surrogate
        )
    }
}

impl core::error::Error for LoneSurrogateError {}

// =============================================================================
// UnescapeError — error from parsing a \-escape sequence
// =============================================================================

impl UnescapeError {
    /// Returns the specific kind of error that occurred.
    ///
    /// This can be used to programmatically handle different error types,
    /// such as distinguishing between a malformed hex sequence and an
    /// invalid escape character.
    ///
    /// ### Example
    ///
    /// ```
    /// # use json_escape::{unescape, error::{UnescapeErrorKind, InvalidHexError}};
    /// let mut unescaper = unescape(r#"\u123Z"#);
    /// let err = unescaper.next().unwrap().unwrap_err();
    ///
    /// match err.kind() {
    ///     UnescapeErrorKind::InvalidHex(InvalidHexError { found, .. }) => {
    ///         // We can inspect the exact invalid character found.
    ///         assert_eq!(found, b'Z');
    ///     }
    ///     _ => panic!("Expected an InvalidHex error"),
    /// }
    /// ```
    pub const fn kind(&self) -> UnescapeErrorKind {
        self.kind
    }

    /// Returns the byte offset from the start of the current escape sequence (`\`)
    /// where the error was detected.
    ///
    /// Because this crate operates on a zero-copy, chunked streaming model,
    /// errors are scoped to the specific sequence being parsed rather than
    /// an absolute position in the entire file.
    ///
    /// - For `\x`, the offset is `1` (pointing to `x`).
    /// - For `\u123?`, the offset is `5` (pointing to `?`).
    /// - For a lone surrogate `\uD800`, the offset is `6` (pointing just after the sequence).
    ///
    /// This offset is primarily useful for diagnosing malformed sequences in logs
    /// or formatting precise error messages. If you need the absolute offset in the input,
    /// you can calculate it by adding the relative offset to the parser's
    /// `bytes_consumed()` method.
    ///
    /// ### Example
    ///
    /// ```
    /// # use json_escape::unescape;
    /// let json_string = r#"bad escape \x here"#;
    /// let mut unescaper = unescape(json_string);
    ///
    /// // Consume the valid literal part
    /// let _ = unescaper.next();
    ///
    /// // The next call returns the error
    /// let err = unescaper.next().unwrap().unwrap_err();
    ///
    /// // Calculate the absolute byte offset of the error in the original string:
    /// let absolute_error_pos = unescaper.bytes_consumed() + err.offset() as usize;
    ///
    /// assert_eq!(absolute_error_pos, 12); // The index of 'x'
    /// assert_eq!(json_string.as_bytes()[absolute_error_pos], b'x');
    /// ```
    pub const fn offset(&self) -> u8 {
        self.offset.get()
    }

    /// Returns the number of bytes that the corrupted escape sequence occupies.
    /// This is useful for repairing iterators that wish to completely skip over
    /// the invalid sequence.
    pub(crate) const fn skip_len(&self) -> usize {
        match self.kind {
            UnescapeErrorKind::InvalidEscape(_) | UnescapeErrorKind::InvalidHex(_) => {
                self.offset.get() as usize + 1
            }
            UnescapeErrorKind::LoneSurrogate(_) | UnescapeErrorKind::UnexpectedEof => {
                self.offset.get() as usize
            }
        }
    }
}

impl fmt::Display for UnescapeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            UnescapeErrorKind::UnexpectedEof => {
                write!(
                    f,
                    "unexpected end of input while parsing escape sequence, expected character at offset {}",
                    self.offset.get()
                )
            }
            UnescapeErrorKind::InvalidEscape(e) => {
                debug_assert_eq!(self.offset.get(), 1);
                write!(f, "{} at offset {}", e, self.offset.get())
            }
            UnescapeErrorKind::InvalidHex(e) => write!(f, "{} at offset {}", e, self.offset.get()),
            UnescapeErrorKind::LoneSurrogate(e) => {
                debug_assert_eq!(self.offset.get(), 6);
                write!(f, "{} at offset {}", e, self.offset.get())
            }
        }
    }
}

impl core::error::Error for UnescapeError {}

// =============================================================================
// TokenizeError Implementations
// =============================================================================

impl<E> TokenizeError<E> {
    /// Returns the inner [`UnescapeError`] if this is an `Escape` variant, or
    /// `None` if it is a `Scanner` variant.
    #[inline]
    pub fn escape(&self) -> Option<&UnescapeError> {
        match self {
            TokenizeError::Escape(e) => Some(e),
            TokenizeError::Scanner(_) => None,
        }
    }

    /// Returns the inner scanner error if this is a `Scanner` variant, or
    /// `None` if it is an `Escape` variant.
    #[inline]
    pub fn scanner(&self) -> Option<&E> {
        match self {
            TokenizeError::Escape(_) => None,
            TokenizeError::Scanner(e) => Some(e),
        }
    }

    /// Maps the scanner error with the given closure, leaving `Escape` unchanged.
    #[inline]
    pub fn map_scanner<F, E2>(self, f: impl FnOnce(E) -> E2) -> TokenizeError<E2> {
        match self {
            TokenizeError::Escape(e) => TokenizeError::Escape(e),
            TokenizeError::Scanner(e) => TokenizeError::Scanner(f(e)),
        }
    }
}

impl TokenizeError<Infallible> {
    /// Losslessly unwraps `TokenizeError<Infallible>` to [`UnescapeError`].
    #[inline]
    pub fn into_escape(self) -> UnescapeError {
        match self {
            TokenizeError::Escape(e) => e,
            TokenizeError::Scanner(i) => match i {},
        }
    }
}

impl core::ops::Deref for TokenizeError<Infallible> {
    type Target = UnescapeError;

    #[inline]
    fn deref(&self) -> &Self::Target {
        match self {
            TokenizeError::Escape(e) => e,
            TokenizeError::Scanner(i) => match *i {},
        }
    }
}

impl<E: fmt::Display> fmt::Display for TokenizeError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TokenizeError::Escape(e) => fmt::Display::fmt(e, f),
            TokenizeError::Scanner(e) => fmt::Display::fmt(e, f),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for TokenizeError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            TokenizeError::Escape(e) => Some(e),
            TokenizeError::Scanner(e) => Some(e),
        }
    }
}

impl<E> From<UnescapeError> for TokenizeError<E> {
    #[inline]
    fn from(e: UnescapeError) -> Self {
        TokenizeError::Escape(e)
    }
}

impl From<TokenizeError<Infallible>> for UnescapeError {
    #[inline]
    fn from(e: TokenizeError<Infallible>) -> Self {
        e.into_escape()
    }
}

impl<E> From<Infallible> for TokenizeError<E> {
    #[inline]
    fn from(i: Infallible) -> Self {
        match i {}
    }
}

impl<E1, E2> PartialEq<TokenizeError<E2>> for TokenizeError<E1>
where
    E1: PartialEq<E2>,
{
    fn eq(&self, other: &TokenizeError<E2>) -> bool {
        match (self, other) {
            (TokenizeError::Escape(a), TokenizeError::Escape(b)) => a == b,
            (TokenizeError::Scanner(a), TokenizeError::Scanner(b)) => a == b,
            _ => false,
        }
    }
}

// =============================================================================
// Utf8TokenizeError Implementations
// =============================================================================

impl<E> Utf8TokenizeError<E> {
    /// Returns the inner [`TokenizeError`] if present.
    #[inline]
    pub fn tokenize(&self) -> Option<&TokenizeError<E>> {
        match self {
            Utf8TokenizeError::Utf8(_) => None,
            Utf8TokenizeError::Tokenize(e) => Some(e),
        }
    }

    /// Returns the inner [`core::str::Utf8Error`] if present.
    #[inline]
    pub fn utf8(&self) -> Option<&Utf8Error> {
        match self {
            Utf8TokenizeError::Utf8(e) => Some(e),
            Utf8TokenizeError::Tokenize(_) => None,
        }
    }
}

impl<E: fmt::Display> fmt::Display for Utf8TokenizeError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Utf8TokenizeError::Utf8(e) => fmt::Display::fmt(e, f),
            Utf8TokenizeError::Tokenize(e) => fmt::Display::fmt(e, f),
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for Utf8TokenizeError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Utf8TokenizeError::Tokenize(e) => Some(e),
            Utf8TokenizeError::Utf8(e) => Some(e),
        }
    }
}

impl<E> From<TokenizeError<E>> for Utf8TokenizeError<E> {
    #[inline]
    fn from(e: TokenizeError<E>) -> Self {
        Utf8TokenizeError::Tokenize(e)
    }
}

impl<E> From<UnescapeError> for Utf8TokenizeError<E> {
    #[inline]
    fn from(e: UnescapeError) -> Self {
        Utf8TokenizeError::Tokenize(TokenizeError::Escape(e))
    }
}

impl<E> From<Infallible> for Utf8TokenizeError<E> {
    #[inline]
    fn from(i: Infallible) -> Self {
        match i {}
    }
}

impl<E> From<Utf8Error> for Utf8TokenizeError<E> {
    #[inline]
    fn from(e: Utf8Error) -> Self {
        Utf8TokenizeError::Utf8(e)
    }
}

#[cfg(feature = "std")]
pub(crate) fn invalid_data_io(
    err: impl std::error::Error + Send + Sync + 'static,
) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, err)
}
