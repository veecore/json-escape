// A const lookup table for JSON escape sequences.
// Maps a byte to its escaped `&'static str` representation.
// `None` indicates the byte does not need to be escaped.
// Escape table: maps the byte after '\' to its escaped representation.

/// A fast lookup table for hex digits.
/// Valid hex characters map to their value (0-15).
/// Invalid characters map to `0xFF`.
pub const FAST_HEX: [u8; 256] = {
    let mut table = [0xFF; 256];
    let mut i = 0;
    while i < 256 {
        if let Some(val) = HEX[i] {
            table[i] = val;
        }
        i += 1;
    }
    table
};

#[doc(hidden)]
pub const UNESCAPE_TABLE: [Option<char>; 256] = {
    let mut tbl: [Option<char>; 256] = [None; 256];
    tbl[b'"' as usize] = Some('\"');
    tbl[b'\\' as usize] = Some('\\');
    tbl[b'/' as usize] = Some('/');
    tbl[b'b' as usize] = Some('\x08');
    tbl[b'f' as usize] = Some('\x0C');
    tbl[b'n' as usize] = Some('\n');
    tbl[b'r' as usize] = Some('\r');
    tbl[b't' as usize] = Some('\t');
    tbl
};

use crate::unescape::UnescapedToken;

// A const lookup table for JSON escape sequences, mapping to UnescapedToken.
// This allows simple escapes to bypass runtime UTF-8 encoding entirely.
#[doc(hidden)]
pub const UNESCAPED_TOKEN_TABLE: [Option<UnescapedToken>; 256] = {
    let mut table = [None; 256];
    let mut i = 0;
    while i < 256 {
        if let Some(c) = UNESCAPE_TABLE[i] {
            table[i] = Some(UnescapedToken::from_bmp_unchecked(c as u16));
        }
        i += 1;
    }
    table
};

// --- Look-Up Table for Hex Decoding ---
pub const HEX: [Option<u8>; 256] = {
    let mut table = [None; 256];
    let mut i = 0;
    while i < 256 {
        table[i] = match i as u8 {
            b'0'..=b'9' => Some(i as u8 - b'0'),
            b'a'..=b'f' => Some(i as u8 - b'a' + 10),
            b'A'..=b'F' => Some(i as u8 - b'A' + 10),
            _ => None,
        };
        i += 1;
    }
    table
};
