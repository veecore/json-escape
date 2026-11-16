use crate::escape::consts::ASCII_ESCAPE_TABLE;
use crate::utils::Consumed;

pub type TokenStr<'a> = Token<&'a str>;
pub type TokenBytes<'a> = Token<&'a [u8]>;

/// A string slice representing a literal token
pub type LiteralToken<S> = S;

/// An inline, stack-allocated buffer for JSON escape sequences.
///
/// Maximum length is 12 bytes, which perfectly fits a surrogate pair escape (e.g., `\uD83D\uDE00`).
#[derive(Debug, Clone, Copy)]
pub struct EscapedToken {
    /// The escaped character representation.
    pub(super) buf: [u8; 12],
    /// The number of bytes written to `buf`.
    pub(super) len: u8,
}

/// A token representing a piece of an escaped JSON string.
#[derive(Debug, Clone, Copy)]
pub enum Token<S> {
    /// A slice of the original input that did not require escaping.
    Literal(LiteralToken<S>),
    /// A string slice representing one or more characters that were escaped.
    Escaped(EscapedToken),
}

// =============================================================================
// EscapedToken Implementations
// =============================================================================

impl EscapedToken {
    /// Encodes an escape sequence at the start of `s`, returning `Some(Consumed<EscapedToken>)` or `None` if `s` is empty.
    #[inline]
    pub fn parse_at_str(s: &str) -> Option<Consumed<Self>> {
        if s.is_empty() {
            return None;
        }
        // SAFETY: s is non-empty string.
        Some(unsafe { Self::parse_at_str_unchecked(s) })
    }

    /// Encodes an escape sequence at the start of `s` without checking if `s` is empty.
    ///
    /// # Safety
    /// `s` must not be empty.
    #[inline(always)]
    pub unsafe fn parse_at_str_unchecked(s: &str) -> Consumed<Self> {
        debug_assert!(!s.is_empty());

        let first_byte = s.as_bytes()[0];

        if first_byte.is_ascii() {
            // SAFETY: We checked first_byte is ascii
            let token = unsafe { Self::from_ascii_unchecked(first_byte) };
            return Consumed::new(1, token);
        }

        // SAFETY: Input is a valid `&str`, chars().next() will yield a character.
        let c = unsafe { s.chars().next().unwrap_unchecked() };
        let consumed = c.len_utf8();

        // SAFETY: We checked `first_byte >= 128` above, so `c` is definitely non-ASCII.
        let token = unsafe { Self::from_non_ascii_unchecked(c) };
        Consumed::new(consumed, token)
    }

    /// Creates an EscapedToken from an ASCII character, unchecked
    ///
    /// # Safety
    /// `b` must be an ASCII byte (`b < 128`).
    #[inline(always)]
    pub const unsafe fn from_ascii_unchecked(b: u8) -> Self {
        debug_assert!(b.is_ascii());
        ASCII_ESCAPE_TABLE[b as usize]
    }

    /// Encodes a non-ASCII character into a JSON Unicode escape sequence.
    ///
    /// # Safety
    /// The caller must ensure that `c as u32 > 0x7F`. Calling this with an ASCII
    /// character will result in invalid JSON escaping.
    #[inline(always)]
    pub unsafe fn from_non_ascii_unchecked(c: char) -> Self {
        debug_assert!(
            (c as u32) > 0x7F,
            "encode_non_ascii_unchecked called with ASCII"
        );

        let mut buf = [0; 12];
        buf[0] = b'\\';
        buf[1] = b'u';

        let cp = c as u32;

        if cp <= 0xFFFF {
            // BMP character (e.g. \u20AC for €). 6 bytes total.
            write_hex_u16(cp as u16, &mut buf, 2);
            Self { buf, len: 6 }
        } else {
            // Astral character (e.g. \uD83D\uDE00 for 😀). 12 bytes total.
            // Direct UTF-16 surrogate pair math avoids the branching in `char::encode_utf16`

            let cp_prime = cp - 0x10000;
            let high_surrogate = 0xD800 | ((cp_prime >> 10) as u16);
            let low_surrogate = 0xDC00 | ((cp_prime & 0x3FF) as u16);

            write_hex_u16(high_surrogate, &mut buf, 2);
            buf[6] = b'\\';
            buf[7] = b'u';
            write_hex_u16(low_surrogate, &mut buf, 8);

            Self { buf, len: 12 }
        }
    }
}

/// Helper to write a `u16` as 4 uppercase hex digits directly into the buffer.
#[inline(always)]
fn write_hex_u16(val: u16, buf: &mut [u8; 12], offset: usize) {
    const HEX: &[u8; 16] = b"0123456789ABCDEF";
    buf[offset] = HEX[((val >> 12) & 0xF) as usize];
    buf[offset + 1] = HEX[((val >> 8) & 0xF) as usize];
    buf[offset + 2] = HEX[((val >> 4) & 0xF) as usize];
    buf[offset + 3] = HEX[(val & 0xF) as usize];
}

macro_rules! declare_common_escaped {
    ($($(#[$meta:meta])* $name:ident => $cp:literal),* $(,)?) => {
        impl EscapedToken {
            $(
                $(#[$meta])*
                // SAFETY: `$cp` is a valid ASCII byte literal.
                pub const $name: Self = unsafe { Self::from_ascii_unchecked($cp) };
            )*
        }
    };
}

declare_common_escaped! {
    /// Escaped double quote (`\"`).
    QUOTE => b'"',
    /// Escaped backslash (`\\`).
    BACKSLASH => b'\\',
    /// Escaped backspace (`\b`).
    BACKSPACE => b'\x08',
    /// Escaped form feed (`\f`).
    FORM_FEED => b'\x0C',
    /// Escaped newline (`\n`).
    NEWLINE => b'\n',
    /// Escaped carriage return (`\r`).
    CARRIAGE_RETURN => b'\r',
    /// Escaped tab (`\t`).
    TAB => b'\t',
}

implement_enum_token!(Escaped(EscapedToken));

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_escaped_token_consts() {
        assert_eq!(EscapedToken::QUOTE.as_str(), "\\\"");
        assert_eq!(EscapedToken::BACKSLASH.as_str(), "\\\\");
        assert_eq!(EscapedToken::NEWLINE.as_str(), "\\n");
        assert_eq!(EscapedToken::TAB.as_str(), "\\t");
    }

    #[test]
    fn test_escaped_token_from_char() {
        // BMP character
        // SAFETY: '¢' is a non-ASCII character (> 0x7F).
        let tok = unsafe { EscapedToken::from_non_ascii_unchecked('¢') };
        assert_eq!(tok.as_str(), "\\u00A2");
        assert_eq!(tok.len(), 6);

        // Astral character
        // SAFETY: '😀' is a non-ASCII character (> 0x7F).
        let tok = unsafe { EscapedToken::from_non_ascii_unchecked('😀') };
        assert_eq!(tok.as_str(), "\\uD83D\\uDE00");
        assert_eq!(tok.len(), 12);
    }

    #[test]
    fn test_parse_at_str() {
        assert!(EscapedToken::parse_at_str("").is_none());

        let res = EscapedToken::parse_at_str("hello").unwrap();
        assert_eq!(res.consumed, 1);
        assert_eq!(res.token.as_str(), "h");
    }
}
