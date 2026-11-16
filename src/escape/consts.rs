use crate::escape::token::EscapedToken;

/// Maps each byte to its JSON escape sequence, if one is needed.
/// Used by [`EscapedToken::escape`] and [`EscapeTokens`].
#[doc(hidden)]
pub const ESCAPE_TABLE: [Option<&'static str>; 256] = {
    let mut table: [Option<&'static str>; 256] = [None; 256];
    table[b'\"' as usize] = Some(r#"\""#);
    table[b'\\' as usize] = Some(r#"\\"#);
    table[0x08] = Some(r#"\b"#);
    table[0x09] = Some(r#"\t"#);
    table[0x0A] = Some(r#"\n"#);
    table[0x0C] = Some(r#"\f"#);
    table[0x0D] = Some(r#"\r"#);
    table[0x00] = Some(r#"\u0000"#);
    table[0x01] = Some(r#"\u0001"#);
    table[0x02] = Some(r#"\u0002"#);
    table[0x03] = Some(r#"\u0003"#);
    table[0x04] = Some(r#"\u0004"#);
    table[0x05] = Some(r#"\u0005"#);
    table[0x06] = Some(r#"\u0006"#);
    table[0x07] = Some(r#"\u0007"#);
    table[0x0B] = Some(r#"\u000b"#);
    table[0x0E] = Some(r#"\u000e"#);
    table[0x0F] = Some(r#"\u000f"#);
    table[0x10] = Some(r#"\u0010"#);
    table[0x11] = Some(r#"\u0011"#);
    table[0x12] = Some(r#"\u0012"#);
    table[0x13] = Some(r#"\u0013"#);
    table[0x14] = Some(r#"\u0014"#);
    table[0x15] = Some(r#"\u0015"#);
    table[0x16] = Some(r#"\u0016"#);
    table[0x17] = Some(r#"\u0017"#);
    table[0x18] = Some(r#"\u0018"#);
    table[0x19] = Some(r#"\u0019"#);
    table[0x1A] = Some(r#"\u001a"#);
    table[0x1B] = Some(r#"\u001b"#);
    table[0x1C] = Some(r#"\u001c"#);
    table[0x1D] = Some(r#"\u001d"#);
    table[0x1E] = Some(r#"\u001e"#);
    table[0x1F] = Some(r#"\u001f"#);
    table
};

/// A boolean lookup table derived from [`crate::escape::token::ESCAPE_TABLE`].
/// `1` means the byte requires escaping; `0` means it does not.
/// Compact (256 bytes) and L1-cache-friendly — used by the SIMD path.
#[doc(hidden)]
pub const ESCAPE_DECISION_TABLE: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut i = 0;
    while i < 256 {
        if ESCAPE_TABLE[i].is_some() {
            table[i] = 1;
        }
        i += 1;
    }
    table
};

/// A fully populated, flat lookup table for all 128 ASCII characters.
/// Zero options, zero branching.
pub const ASCII_ESCAPE_TABLE: [EscapedToken; 128] = {
    let mut table = [EscapedToken {
        buf: [0; 12],
        len: 1,
    }; 128];

    // First, populate identity mappings for standard printable ASCII (default is len: 1)
    let mut i: u8 = 0;
    while i < 128 {
        table[i as usize].buf[0] = i;
        table[i as usize].len = 1;
        i += 1;
    }

    let mut i: u8 = 0;
    while i < 128 {
        if let Some(esc) = ESCAPE_TABLE[i as usize] {
            table[i as usize] = escaped_from_static(esc)
        }
        i += 1;
    }

    table
};

/// Creates a new [`EscapedToken`] from a static string slice.
/// Panics at compile time if the string is longer than 12 bytes.
#[inline]
pub(super) const fn escaped_from_static(s: &'static str) -> EscapedToken {
    let bytes = s.as_bytes();
    assert!(bytes.len() <= 12, "Escape sequence too long");

    let mut buf = [0u8; 12];
    let mut i = 0;
    while i < bytes.len() {
        buf[i] = bytes[i];
        i += 1;
    }

    EscapedToken {
        buf,
        len: bytes.len() as u8,
    }
}
