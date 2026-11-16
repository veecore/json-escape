use super::consts::{FAST_HEX, UNESCAPED_TOKEN_TABLE};
use crate::error::{
    InvalidEscapeError, InvalidHexError, LoneSurrogateError, UnescapeError, UnescapeErrorKind,
};
use crate::utils::Consumed;

pub type TokenStr<'a> = Token<&'a str>;
pub type TokenBytes<'a> = Token<&'a [u8]>;

/// A literal token represented as a byte slice.
pub type LiteralToken<S> = S;

/// An unescaped token represented by its decoded UTF-8 bytes.
#[derive(Clone, Copy, Debug)]
pub struct UnescapedToken {
    pub(super) buf: [u8; 4],
    pub(super) len: u8,
}

/// A token representing a piece of an unescaped JSON string.
#[derive(Debug, Clone, Copy)]
pub enum Token<S> {
    /// A slice of the original input that did not require unescaping.
    Literal(LiteralToken<S>),
    /// A single character that was unescaped from an escape sequence.
    Unescaped(UnescapedToken),
}

// =============================================================================
// UnescapedToken Implementations
// =============================================================================

macro_rules! declare_common_unescaped {
    ($($(#[$meta:meta])* $name:ident => $cp:literal),* $(,)?) => {
        impl UnescapedToken {
            $(
                $(#[$meta])*
                pub const $name: Self = Self::from_bmp_unchecked($cp as u16);
            )*
        }
    };
}

declare_common_unescaped! {
    /// Unescaped double quote (`"`).
    QUOTE => b'"',
    /// Unescaped backslash (`\`).
    BACKSLASH => b'\\',
    /// Unescaped backspace (`\b`).
    BACKSPACE => b'\x08',
    /// Unescaped form feed (`\f`).
    FORM_FEED => b'\x0C',
    /// Unescaped newline (`\n`).
    NEWLINE => b'\n',
    /// Unescaped carriage return (`\r`).
    CARRIAGE_RETURN => b'\r',
    /// Unescaped tab (`\t`).
    TAB => b'\t',
}

impl UnescapedToken {
    /// Returns the character represented by this token.
    #[inline(always)]
    pub fn as_char(&self) -> char {
        match self.len {
            1 => self.buf[0] as char,
            2 => {
                let c = ((self.buf[0] & 0x1F) as u32) << 6 | ((self.buf[1] & 0x3F) as u32);
                // SAFETY: buf contains valid UTF-8
                unsafe { char::from_u32_unchecked(c) }
            }
            3 => {
                let c = ((self.buf[0] & 0x0F) as u32) << 12
                    | ((self.buf[1] & 0x3F) as u32) << 6
                    | ((self.buf[2] & 0x3F) as u32);
                // SAFETY: buf contains valid UTF-8
                unsafe { char::from_u32_unchecked(c) }
            }
            _ => {
                let c = ((self.buf[0] & 0x07) as u32) << 18
                    | ((self.buf[1] & 0x3F) as u32) << 12
                    | ((self.buf[2] & 0x3F) as u32) << 6
                    | ((self.buf[3] & 0x3F) as u32);
                // SAFETY: buf contains valid UTF-8
                unsafe { char::from_u32_unchecked(c) }
            }
        }
    }

    /// Parses a JSON escape sequence starting **at** the leading backslash (`\`).
    ///
    /// - **On success:** Returns `Consumed<UnescapedToken>` with the decoded token and number of bytes consumed.
    /// - **On failure:** Returns an [`UnescapeError`].
    ///
    /// # Panics
    /// Panics if `bytes` does not start with `b'\\'`.
    #[inline(always)]
    pub fn parse_at_backslash(bytes: &[u8]) -> Result<Consumed<Self>, UnescapeError> {
        assert!(
            matches!(bytes.first(), Some(b'\\')),
            "parse_at_backslash called on slice not starting with '\\'"
        );

        // SAFETY: bytes was just verified to start with b'\\' (len >= 1).
        let slice = unsafe { bytes.get_unchecked(1..) };
        let consumed = Self::parse(slice)?;
        Ok(Consumed::new(consumed.consumed + 1, consumed.token))
    }

    /// Parses a JSON escape sequence where `bytes` is positioned **after** the leading backslash (`\`).
    ///
    /// Returns `Consumed<UnescapedToken>` with the decoded token and number of bytes consumed from `bytes`.
    #[inline(always)]
    pub fn parse(bytes: &[u8]) -> Result<Consumed<Self>, UnescapeError> {
        match bytes.first() {
            Some(b'u') => {
                let slice = &bytes[1..];
                let consumed = Self::from_unicode(slice)?;
                Ok(Consumed::new(consumed.consumed + 1, consumed.token))
            }
            Some(&byte) => {
                let token = Self::from_control(byte).ok_or_else(|| UnescapeError {
                    kind: UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: byte }),
                    // The invalid character is 1 byte after '\'.
                    offset: core::num::NonZeroU8::new(1).unwrap(),
                })?;
                Ok(Consumed::new(1, token))
            }
            None => Err(UnescapeError {
                kind: UnescapeErrorKind::UnexpectedEof,
                offset: core::num::NonZeroU8::new(1).unwrap(),
            }),
        }
    }

    /// Parses a Unicode escape sequence (`uXXXX` or surrogate pair `uXXXX\uYYYY`).
    ///
    /// **Input Requirement:** `bytes` must be positioned **after** the leading `\u`.
    ///
    /// # Errors
    /// Returns an [`UnescapeError`] if hex digits are invalid, surrogates are mismatched, or input ends prematurely.
    #[inline(always)]
    pub fn from_unicode(bytes: &[u8]) -> Result<Consumed<Self>, UnescapeError> {
        let first = parse_hex4(bytes, 2)?;
        let slice = &bytes[4..];

        if (0xD800..=0xDBFF).contains(&first) {
            // High surrogate -> we expect \uXXXX
            if slice.get(..2) == Some(b"\\u") {
                let low = parse_hex4(&slice[2..], 8)?;
                if (0xDC00..=0xDFFF).contains(&low) {
                    // SAFETY: we just verified they are high and low surrogates
                    let token = unsafe { Self::from_surrogate_pair_unchecked(first, low) };
                    return Ok(Consumed::new(10, token));
                }
            }
            return Err(cold_lone_surrogate_error(slice, first));
        }

        // Lone low surrogate check
        if (0xDC00..=0xDFFF).contains(&first) {
            return Err(UnescapeError {
                kind: UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: first }),
                offset: core::num::NonZeroU8::new(6).unwrap(),
            });
        }

        Ok(Consumed::new(4, Self::from_bmp_unchecked(first)))
    }

    /// Creates a new `UnescapedToken` from a `char`, encoding it to UTF-8.
    #[inline]
    pub const fn from_char(c: char) -> Self {
        let code = c as u32;
        if code < 0x10000 {
            Self::from_bmp_unchecked(code as u16)
        } else {
            // SAFETY: code >= 0x10000 derived from char, so it is a valid 4-byte UTF-8 codepoint.
            unsafe { Self::from_u32_unchecked(code) }
        }
    }

    /// Creates an UnescapedToken from a valid surrogate pair.
    ///
    /// # Safety
    /// Caller must ensure `high` is a valid high surrogate and `low` is a valid low surrogate.
    #[inline(always)]
    pub const unsafe fn from_surrogate_pair_unchecked(high: u16, low: u16) -> Self {
        let high_t = high as u32;
        let low_t = low as u32;
        let code = 0x10000 + (((high_t - 0xD800) << 10) | (low_t - 0xDC00));

        // SAFETY: high and low surrogates produce a valid codepoint >= 0x10000.
        unsafe { Self::from_u32_unchecked(code) }
    }

    /// Creates an UnescapedToken from a non-surrogate BMP codepoint.
    ///
    /// # Safety
    /// The caller must ensure the codepoint is a valid non-surrogate (not in 0xD800..=0xDFFF).
    #[inline(always)]
    pub const fn from_bmp_unchecked(code: u16) -> Self {
        let mut buf = [0u8; 4];
        let len = if code < 0x80 {
            buf[0] = code as u8;
            1
        } else if code < 0x800 {
            buf[0] = (code >> 6) as u8 | 0xC0;
            buf[1] = (code & 0x3F) as u8 | 0x80;
            2
        } else {
            buf[0] = (code >> 12) as u8 | 0xE0;
            buf[1] = ((code >> 6) & 0x3F) as u8 | 0x80;
            buf[2] = (code & 0x3F) as u8 | 0x80;
            3
        };

        Self { buf, len }
    }

    /// Parses a simple control escape sequence based on the byte following `\`.
    #[inline(always)]
    pub fn from_control(byte: u8) -> Option<Self> {
        UNESCAPED_TOKEN_TABLE[byte as usize]
    }

    /// # Safety
    /// The caller must ensure `code` is a valid Unicode scalar value in the range `0x10000..=0x10FFFF`.
    #[inline(always)]
    const unsafe fn from_u32_unchecked(code: u32) -> Self {
        let mut buf = [0u8; 4];
        buf[0] = (code >> 18) as u8 | 0xF0;
        buf[1] = ((code >> 12) & 0x3F) as u8 | 0x80;
        buf[2] = ((code >> 6) & 0x3F) as u8 | 0x80;
        buf[3] = (code & 0x3F) as u8 | 0x80;
        Self { buf, len: 4 }
    }
}

#[cold]
fn cold_lone_surrogate_error(slice: &[u8], high_surrogate: u16) -> UnescapeError {
    match (slice.first(), slice.get(1)) {
        (Some(b'\\'), Some(b'u')) => {
            match parse_hex4(&slice[2..], 8) {
                Ok(_) => {
                    // It was hex, but not a low surrogate
                    UnescapeError {
                        kind: UnescapeErrorKind::LoneSurrogate(LoneSurrogateError {
                            surrogate: high_surrogate,
                        }),
                        offset: core::num::NonZeroU8::new(12).unwrap(),
                    }
                }
                Err(err) => err,
            }
        }
        (Some(b'\\'), None) => UnescapeError {
            kind: UnescapeErrorKind::UnexpectedEof,
            offset: core::num::NonZeroU8::new(7).unwrap(),
        },
        (None, None) => UnescapeError {
            kind: UnescapeErrorKind::UnexpectedEof,
            offset: core::num::NonZeroU8::new(6).unwrap(),
        },
        _ => UnescapeError {
            kind: UnescapeErrorKind::LoneSurrogate(LoneSurrogateError {
                surrogate: high_surrogate,
            }),
            offset: core::num::NonZeroU8::new(6).unwrap(),
        },
    }
}

/// Internal helper: Parses 4 ASCII hex digits with custom offset tracking for error diagnostics.
#[inline(always)]
fn parse_hex4(slice: &[u8], base_offset: u8) -> Result<u16, UnescapeError> {
    if let Some(chunk) = slice.get(..4) {
        let v0 = FAST_HEX[chunk[0] as usize];
        let v1 = FAST_HEX[chunk[1] as usize];
        let v2 = FAST_HEX[chunk[2] as usize];
        let v3 = FAST_HEX[chunk[3] as usize];

        if (v0 | v1 | v2 | v3) < 16 {
            let result = (v0 as u16) << 12 | (v1 as u16) << 8 | (v2 as u16) << 4 | (v3 as u16);
            return Ok(result);
        }
    }

    #[cold]
    fn handle_error(slice: &[u8], base_offset: u8) -> UnescapeError {
        for (i, &b) in slice.iter().enumerate() {
            if FAST_HEX[b as usize] == 0xFF {
                let offset = base_offset + i as u8;
                return UnescapeError {
                    kind: UnescapeErrorKind::InvalidHex(InvalidHexError { found: b }),
                    offset: core::num::NonZeroU8::new(offset).unwrap(),
                };
            }
        }

        UnescapeError {
            kind: UnescapeErrorKind::UnexpectedEof,
            offset: core::num::NonZeroU8::new(base_offset + slice.len() as u8).unwrap(),
        }
    }

    Err(handle_error(slice, base_offset))
}

implement_enum_token!(Unescaped(UnescapedToken));

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_valid_simple_escapes() {
        let valid_cases: &[(&[u8], char)] = &[
            (b"\\\"rest", '"'),
            (b"\\\\rest", '\\'),
            (b"\\/rest", '/'),
            (b"\\brest", '\x08'),
            (b"\\frest", '\x0C'),
            (b"\\nrest", '\n'),
            (b"\\rrest", '\r'),
            (b"\\trest", '\t'),
        ];

        for &(input, expected) in valid_cases {
            let res = UnescapedToken::parse_at_backslash(input).unwrap();
            assert_eq!(res.token, UnescapedToken::from_char(expected));
            assert_eq!(&input[res.consumed..], b"rest");
        }
    }

    #[test]
    fn test_valid_unicode_escapes() {
        // Standard non-surrogate codepoint
        let input: &[u8] = b"\\u00A2tail";
        let res = UnescapedToken::parse_at_backslash(input).unwrap();
        assert_eq!(res.token, UnescapedToken::from_char('¢'));
        assert_eq!(&input[res.consumed..], b"tail");

        // Surrogate pair (Grinning face: U+1F600)
        let input: &[u8] = b"\\uD83D\\uDE00tail";
        let res = UnescapedToken::parse_at_backslash(input).unwrap();
        assert_eq!(res.token, UnescapedToken::from_char('😀'));
        assert_eq!(&input[res.consumed..], b"tail");
    }

    #[test]
    fn test_invalid_escape_characters() {
        let input: &[u8] = b"\\x12";
        let err = UnescapedToken::parse_at_backslash(input).unwrap_err();
        assert_eq!(
            err.kind,
            UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: b'x' })
        );
        assert_eq!(err.offset.get(), 1);
    }

    #[test]
    fn test_unexpected_eof() {
        // Just backslash
        let input: &[u8] = b"\\";
        let err = UnescapedToken::parse_at_backslash(input).unwrap_err();
        assert_eq!(err.kind, UnescapeErrorKind::UnexpectedEof);
        assert_eq!(err.offset.get(), 1);

        // Incomplete unicode
        let input: &[u8] = b"\\u12";
        let err = UnescapedToken::parse_at_backslash(input).unwrap_err();
        assert_eq!(err.kind, UnescapeErrorKind::UnexpectedEof);
        assert_eq!(err.offset.get(), 4);
    }

    #[test]
    fn test_invalid_hex_digits() {
        let input: &[u8] = b"\\u12G4";
        let err = UnescapedToken::parse_at_backslash(input).unwrap_err();
        assert_eq!(
            err.kind,
            UnescapeErrorKind::InvalidHex(InvalidHexError { found: b'G' })
        );
        assert_eq!(err.offset.get(), 4);
    }

    #[test]
    fn test_lone_surrogates() {
        // High surrogate not followed by low surrogate
        let input: &[u8] = b"\\uD83Dtail";
        let err = UnescapedToken::parse_at_backslash(input).unwrap_err();
        assert_eq!(
            err.kind,
            UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: 0xD83D })
        );
        assert_eq!(err.offset.get(), 6);

        // High surrogate followed by incomplete escape
        let input: &[u8] = b"\\uD83D\\u12";
        let err = UnescapedToken::parse_at_backslash(input).unwrap_err();
        assert_eq!(err.kind, UnescapeErrorKind::UnexpectedEof);
        assert_eq!(err.offset.get(), 10);

        // Low surrogate by itself
        let input: &[u8] = b"\\uDC00tail";
        let err = UnescapedToken::parse_at_backslash(input).unwrap_err();
        assert_eq!(
            err.kind,
            UnescapeErrorKind::LoneSurrogate(LoneSurrogateError { surrogate: 0xDC00 })
        );
        assert_eq!(err.offset.get(), 6);
    }
}
