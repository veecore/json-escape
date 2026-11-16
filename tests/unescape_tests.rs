#![cfg(feature = "std")]

use core::fmt::{self, Display};
use json_escape::error::{InvalidEscapeError, UnescapeErrorKind};
use json_escape::unescape::unescape;
use json_escape::{ControlCharRejectScanner, JsonScanner, TokensExt};
use std::io::Read as _;
use std::{string::String, string::ToString as _, vec::Vec};
// ===================== Unescape ===================== //

fn test_unescape_typical(input: &str, want: &str) {
    let got: String = unescape(input).collect_as().unwrap();
    assert_eq!(got, want);

    // Test PartialEq too
    assert_eq!(unescape(input), want);

    // Help display
    assert_display(unescape(input).display(), Ok(want));
}

#[test]
fn test_unicode_escape_basic_unescape() {
    // \u4E16 => 世 (E4 B8 96)
    let s = "X\\u4E16Y";
    test_unescape_typical(s, "X世Y");

    let s = "Snow: \\u2603"; // \u2603 => ☃
    test_unescape_typical(s, "Snow: ☃");

    let s = "A \\u03A9 B"; // Ω is U+03A9
    test_unescape_typical(s, "A Ω B");
}

#[test]
fn test_surrogate_pair_unescape() {
    // 😀 is U+1F600 -> in JSON: \uD83D\uDE00
    let s = "A\\uD83D\\uDE00B";
    test_unescape_typical(s, "A😀B")
}

#[test]
fn test_invalid_escape_unescape() {
    let s = b"\\x";
    let mut u = unescape(s);

    match u.next() {
        Some(Err(e)) => {
            assert!(matches!(
                e.kind(),
                UnescapeErrorKind::InvalidEscape(InvalidEscapeError { found: b'x', .. })
            ));
            assert_eq!(e.offset(), 1);
        }
        _ => panic!("expected invalid escape"),
    }
}

#[test]
fn test_simple_unescape() {
    let input = "Hello\\nWorld\\\"!"; // "Hello\nWorld\"!"
    test_unescape_typical(input, "Hello\nWorld\"!")
}

#[test]
fn test_truncated_unicode() {
    let input = "Trunc: \\u12"; // too short
    let it = unescape(input);
    let mut found = false;
    for r in it {
        match r {
            Ok(_) => continue,
            Err(e) if matches!(e.kind(), UnescapeErrorKind::UnexpectedEof) && e.offset() == 4 => {
                found = true;
                break;
            }
            Err(_) => break,
        }
    }
    assert!(found);

    let mut iter_token = unescape(input);
    assert!(iter_token.next().unwrap().is_ok());
    let err = iter_token.next().unwrap().unwrap_err();
    assert!(matches!(err.kind(), UnescapeErrorKind::UnexpectedEof));
    assert_eq!(err.offset(), 4);
}

// ===================== Unescape Read ===================== //

#[test]
fn test_read_simple() {
    let input = br#"hello world"#;
    let mut reader = unescape(input).reader();
    let mut buf = [0u8; 20];

    let bytes_read = reader.read(&mut buf).unwrap();

    assert_eq!(bytes_read, 11);
    assert_eq!(&buf[..bytes_read], b"hello world");

    // Second read should return 0 (EOF)
    let bytes_read_eof = reader.read(&mut buf).unwrap();
    assert_eq!(bytes_read_eof, 0);
}

#[test]
fn test_read_with_simple_escapes() {
    let input = br#"hello\tworld\nline2"#;
    let mut reader = unescape(input).reader();
    let mut buf = Vec::new();

    reader.read_to_end(&mut buf).unwrap();

    assert_eq!(buf, b"hello\tworld\nline2");
}

#[test]
fn test_read_into_small_buffer_multiple_calls() {
    let input = br#"this is a long string with no escapes"#;
    let mut reader = unescape(input).reader();
    let mut buf = [0u8; 10];
    let mut result = Vec::new();

    loop {
        match reader.read(&mut buf) {
            Ok(0) => break, // EOF
            Ok(n) => {
                result.extend_from_slice(&buf[..n]);
            }
            Err(e) => panic!("Read error: {}", e),
        }
    }

    assert_eq!(result, input);
}

#[test]
fn test_read_multibyte_char_across_buffer_boundary() {
    // The grinning face emoji 😀 is \uD83D\uDE00, which is 4 bytes in UTF-8: 0xF0 0x9F 0x98 0x80
    let input = br#"emoji: \uD83D\uDE00 is here"#;
    let mut reader = unescape(input).reader();

    // Buffer is small, forcing the 4-byte emoji to be written across multiple calls
    let mut buf = [0u8; 8];
    let mut result = Vec::new();

    // First read: "emoji: " (7 bytes) + first byte of emoji
    let n1 = reader.read(&mut buf).unwrap();
    assert_eq!(n1, 8);
    assert_eq!(&buf[..n1], b"emoji: \xF0");
    result.extend_from_slice(&buf[..n1]);

    // Second read: next 3 bytes of emoji + " is h"
    let n2 = reader.read(&mut buf).unwrap();
    assert_eq!(n2, 8);
    assert_eq!(&buf[..n2], b"\x9F\x98\x80 is h");
    result.extend_from_slice(&buf[..n2]);

    // Third read: "ere"
    let n3 = reader.read(&mut buf).unwrap();
    assert_eq!(n3, 3);
    assert_eq!(&buf[..n3], b"ere");
    result.extend_from_slice(&buf[..n3]);

    // Final read should be EOF
    let n4 = reader.read(&mut buf).unwrap();
    assert_eq!(n4, 0);

    assert_eq!(result, b"emoji: \xF0\x9F\x98\x80 is here");
    assert_eq!(result, "emoji: 😀 is here".as_bytes());
}

#[test]
fn test_read_error_invalid_escape() {
    let input = br#"hello \q world"#;
    let mut reader = unescape(input).reader();
    let mut buf = [0u8; 20];

    let result = reader.read(&mut buf);

    assert!(result.is_err());
    let err = result.unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("invalid escape"));
}

#[test]
fn test_read_error_lone_surrogate() {
    let input = br#"\uD83D rest of data seen"#; // High surrogate without a following low one
    let mut reader = unescape(input).reader();
    let mut buf = [0u8; 10];

    let err = reader.read(&mut buf).unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("lone surrogate"));
}

#[test]
fn test_read_empty_input() {
    let input = b"";
    let mut reader = unescape(input).reader();
    let mut buf = [0u8; 10];
    let bytes_read = reader.read(&mut buf).unwrap();
    assert_eq!(bytes_read, 0);
}

#[test]
fn test_read_into_empty_buffer() {
    let input = b"hello";
    let mut reader = unescape(input).reader();
    let mut buf = [0u8; 0];
    let bytes_read = reader.read(&mut buf).unwrap();
    // A read into an empty buffer should always succeed and return 0.
    assert_eq!(bytes_read, 0);
}

#[test]
fn test_read_to_end_optimized() {
    use std::io::Read;
    let input = br#"first\nsecond\tthird \uD83D\uDE00 last"#;
    let mut reader = unescape(input).reader();
    let mut buf = Vec::new();

    let bytes_read = reader.read_to_end(&mut buf).unwrap();
    let expected = b"first\nsecond\tthird \xF0\x9F\x98\x80 last";

    assert_eq!(bytes_read, expected.len());
    assert_eq!(buf, expected);
}

#[test]
fn test_bytes_consumed_partial_read() {
    use std::io::Read;

    let input = "hello world \\n next";
    let mut unescaper = unescape(input).reader();

    let mut buf = [0u8; 3];

    // Read 3 bytes ("hel")
    let n = unescaper.read(&mut buf).unwrap();
    assert_eq!(n, 3);
    assert_eq!(&buf[..n], b"hel");
    assert_eq!(unescaper.bytes_consumed(), 3);

    // Read next 3 bytes ("lo ")
    let n = unescaper.read(&mut buf).unwrap();
    assert_eq!(n, 3);
    assert_eq!(&buf[..n], b"lo ");
    assert_eq!(unescaper.bytes_consumed(), 6);

    // Read next 5 bytes into a 5-byte buffer ("world")
    let mut buf5 = [0u8; 5];
    let n = unescaper.read(&mut buf5).unwrap();
    assert_eq!(n, 5);
    assert_eq!(&buf5[..n], b"world");
    assert_eq!(unescaper.bytes_consumed(), 11);

    // Read space before escape (1 byte)
    // Note: Unescape will copy ' ' into buf1, then loop and prefetch the following '\n'
    // into its internal Unicode buffer, advancing input bytes_consumed to 14.
    let mut buf1 = [0u8; 1];
    let n = unescaper.read(&mut buf1).unwrap();
    assert_eq!(n, 1);
    assert_eq!(&buf1[..n], b" ");
    assert_eq!(unescaper.bytes_consumed(), 12);

    // Read unescaped '\n' (served from the prefetched Unicode buffer)
    let n = unescaper.read(&mut buf1).unwrap();
    assert_eq!(n, 1);
    assert_eq!(&buf1[..n], b"\n");
    assert_eq!(unescaper.bytes_consumed(), 14); // served from buffer, no new input consumed
}

// ===================== Unescape Display ===================== //

fn assert_display(display: impl Display, want: Result<&str, ()>) {
    let mut w = String::new();
    let res = fmt::write(&mut w, format_args!("{display}"));

    match want {
        Ok(want) => {
            assert!(res.is_ok());
            assert_eq!(w, want)
        }
        Err(_) => assert!(
            res.is_err(),
            "strict mode should return Err on invalid bytes"
        ),
    }
}

// -- NON-LOSSY TESTS (must be perfect) --

#[test]
fn test_display_simple_string() {
    let display = unescape("hello world").display();
    assert_display(display, Ok("hello world"));
}

#[test]
fn test_display_empty_string() {
    assert_display(unescape("").display(), Ok(""));
}

#[test]
fn test_display_standard_escapes() {
    let input = br#"\" \\ \/ \b \f \n \r \t"#;
    let expected = "\" \\ / \x08 \x0C \n \r \t";
    assert_display(unescape(input).display(), Ok(expected));
}

#[test]
fn test_display_non_escaped_utf8() {
    let input = "你好, world".as_bytes();
    let expected = "你好, world";
    assert_display(unescape(input).display(), Ok(expected));
}

#[test]
fn test_display_unicode_escape_bmp() {
    // cent sign: \u00A2 -> C2 A2 (2 bytes)
    let input = br"a\u00A2b";
    let expected = "a¢b";
    assert_display(unescape(input).display(), Ok(expected));
}

#[test]
fn test_display_mixed_content() {
    let input = br#"Text with \n, \u00A2, and \uD83D\uDE0E emojis."#;
    let expected = "Text with \n, ¢, and 😎 emojis.";
    assert_display(unescape(input).display(), Ok(expected));
}

#[test]
fn test_display_starts_and_ends_with_escape() {
    let input = br#"\u00A2hello\t"#;
    let expected = "¢hello\t";
    assert_display(unescape(input).display(), Ok(expected));
}

// -- NON-LOSSY ERROR TESTS --

#[test]
fn test_display_err_invalid_escape() {
    assert_display(unescape(br"hello \z world").display(), Err(()));
}

#[test]
fn test_display_err_incomplete_unicode() {
    assert_display(unescape(br"\u123").display(), Err(()));
}

#[test]
fn test_display_err_invalid_hex_in_unicode() {
    assert_display(unescape(br"\u123g").display(), Err(()));
}

#[test]
fn test_display_err_lone_high_surrogate() {
    assert_display(unescape(br"\uD800").display(), Err(()));
}

#[test]
fn test_display_err_high_surrogate_not_followed_by_low() {
    assert_display(unescape(br"\uD800\uABCD").display(), Err(()));
}

#[test]
fn test_display_err_invalid_source_utf8() {
    // A valid UTF-8 sequence for 'h' followed by an invalid byte
    assert_display(unescape(b"h\x80ello").display(), Err(()));
}

#[test]
fn strict_valid_multi_byte_split() {
    // "€" U+20AC => bytes [0xE2, 0x82, 0xAC]
    let input = &[0xE2, 0x82, 0xAC];
    let display = unescape(input).display();
    assert_display(display, Ok("€"));
}

#[test]
fn strict_errors_on_invalid_start_byte() {
    let input = &[0xFF, b'a'];
    let display = unescape(input).display();

    assert_display(display, Err(()));
}

// -- LOSSY TESTS --

#[test]
fn lossy_replaces_invalid_start_byte() {
    // 0xFF is invalid as a leading UTF-8 byte.
    let input = &[0xFF, b'a']; // invalid byte then ASCII 'a';
    let display = unescape(input).lossy().display();
    // replacement char + 'a'
    assert_display(display, Ok("\u{FFFD}a"));
}

#[test]
fn lossy_handles_trailing_incomplete_bytes() {
    // A trailing incomplete 3-byte sequence: [0xE2, 0x82] (missing 0xAC)
    let input: &[u8] = &[0xE2, 0x82];
    let display = unescape(input).lossy().display();
    // Should replace incomplete tail with U+FFFD.
    assert_display(display, Ok("\u{FFFD}"));
}

#[test]
fn test_display_lossy_invalid_source_utf8() {
    // The invalid byte sequence should be replaced.
    let input = b"valid\xF0\x90\x80invalid";
    let expected = "valid\u{FFFD}invalid";
    assert_display(unescape(input).lossy().display(), Ok(expected));
}

#[test]
fn test_display_lossy_invalid_escape_truncates() {
    // In lossy mode, an invalid JSON escape stops the processing.
    let input = br"this is ok \n but this is not \z";
    let mut w = String::new();
    let res = fmt::write(
        &mut w,
        format_args!("{}", unescape(input).lossy().display()),
    );
    assert!(res.is_err());
    assert_eq!(w, "this is ok \n but this is not ");
}

#[test]
fn test_display_lossy_incomplete_unicode_truncates() {
    let input = br"truncate after \n \uD83D";
    let mut w = String::new();
    let res = fmt::write(
        &mut w,
        format_args!("{}", unescape(input).lossy().display()),
    );
    assert!(res.is_err());
    assert_eq!(w, "truncate after \n ");
}

// Inspired by and copied from memchr
#[test]
fn sync_regression() {
    use core::panic::{RefUnwindSafe, UnwindSafe};
    use json_escape::{Escape, Unescape};

    fn assert_send_sync<T: Send + Sync + UnwindSafe + RefUnwindSafe>() {}
    assert_send_sync::<Unescape<&str>>();
    assert_send_sync::<Escape<&str>>();
}

#[test]
fn test_fallible_scanner_collect_as() {
    use json_escape::error::{ControlCharError, TokenizeError};
    use json_escape::unescape::unescape_with_scanner;

    // 1. Clean input with JsonStringScanner
    let input = b"Hello \\uD83D\\uDE00 World\"tail";
    let u = unescape_with_scanner(input, JsonScanner);
    let decoded: String = u.lossy().collect_as().unwrap();
    assert_eq!(decoded, "Hello 😀 World");

    // 2. Control character in input causes TokenizeError::Scanner
    let bad_input = b"Hello \x07 World";
    let u_bad = unescape_with_scanner(bad_input, ControlCharRejectScanner);
    let err = u_bad.lossy().collect_as::<String>().unwrap_err();
    assert!(matches!(
        err,
        TokenizeError::Scanner(ControlCharError { found: 0x07, .. })
    ));

    // 3. collect_as::<Vec<u8>>() works for fallible scanner
    let u_cow = unescape_with_scanner(input, JsonScanner);
    let cow_bytes: Result<Vec<u8>, TokenizeError<_>> = u_cow.collect_as();
    assert_eq!(cow_bytes.unwrap(), "Hello 😀 World".as_bytes());

    // 4. Repairing iterator recovers from scanner errors by skipping offending control byte!
    let bad_input = b"Hello \x07 World";
    let u_repairing = unescape_with_scanner(bad_input, ControlCharRejectScanner).repairing();
    let repaired_decoded: String = u_repairing.lossy().collect_as();
    assert_eq!(repaired_decoded, "Hello  World");
}

#[test]
fn test_repairing_exact_escape_skipping() {
    // 1. Invalid simple escape: \z (skip 2 bytes)
    let s = b"Hello\\zWorld";
    let repaired: String = unescape(s).repairing().lossy().collect_as();
    assert_eq!(repaired, "HelloWorld");

    // 2. Malformed hex in unicode escape: \u0x12 (skip 4 bytes up to non-hex)
    let s = b"Hello\\u0x12World";
    let repaired: String = unescape(s).repairing().lossy().collect_as();
    assert_eq!(repaired, "Hello12World");

    // 3. Incomplete unicode escape at end: \u12 (skips 4 bytes)
    let s = b"Hello\\u12";
    let repaired: String = unescape(s).repairing().lossy().collect_as();
    assert_eq!(repaired, "Hello");

    // 4. Lone surrogate: \uD83D followed by World (skips 6 bytes)
    let s = b"Hello\\uD83DWorld";
    let repaired: String = unescape(s).repairing().lossy().collect_as();
    assert_eq!(repaired, "HelloWorld");
}

#[test]
fn test_repairing_chained_multiple_errors() {
    let input = b"Part1\\zPart2\\xPart3\\u0x12Part4\\uD83DPart5";
    let repaired: String = unescape(input).repairing().lossy().collect_as();
    assert_eq!(repaired, "Part1Part2Part312Part4Part5");
}

#[test]
fn test_repairing_fallible_scanners_chained() {
    use json_escape::unescape::unescape_with_scanner;

    let input = b"A\x01B\\nC\x02D\\u03A9E\x03";
    let repaired: String = unescape_with_scanner(input, ControlCharRejectScanner)
        .repairing()
        .lossy()
        .collect_as();
    assert_eq!(repaired, "AB\nCDΩE");
}

#[test]
fn test_repairing_reader_io() {
    use std::io::Read as _;

    let input = b"Hello\\zWorld\\u0x12Reader";
    let mut reader = unescape(input).repairing().reader();

    let mut out = String::new();
    reader.read_to_string(&mut out).unwrap();
    assert_eq!(out, "HelloWorld12Reader");

    let mut reader2 = unescape(input).repairing().reader();
    let mut buf = Vec::new();
    reader2.read_to_end(&mut buf).unwrap();
    assert_eq!(buf, b"HelloWorld12Reader");
}
