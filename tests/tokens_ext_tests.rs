#![cfg(feature = "std")]

use json_escape::TokensExt;
use json_escape::escape::TokensExt as _;
use json_escape::escape::escape;
use json_escape::unescape::unescape;
use std::io::Read;
use std::string::String;

#[test]
fn test_tokens_ext_collect_as() {
    let input = "hello\\nworld\\uD83D\\uDE00";
    let got: Result<String, _> = unescape(input).collect_as();
    assert_eq!(got.unwrap(), "hello\nworld😀");

    let escaped = "hello\nworld😀";
    let got_esc: String = escape(escaped).collect_as();
    assert_eq!(got_esc, "hello\\nworld😀");

    // Test with AsciiOnlyScanner to escape non-ascii to unicode hex escapes
    use json_escape::escape::escape_with_scanner;
    use json_escape::escape::scan::AsciiOnlyScanner;
    let got_esc_ascii: String = escape_with_scanner(escaped, AsciiOnlyScanner).collect_as();
    assert_eq!(got_esc_ascii, "hello\\nworld\\uD83D\\uDE00");
}

#[test]
fn test_tokens_ext_display() {
    let input = "hello\\nworld";
    let disp = unescape(input).display();
    assert_eq!(format!("{}", disp), "hello\nworld");

    let escaped = "hello\nworld";
    let disp_esc = escape(escaped).display();
    assert_eq!(format!("{}", disp_esc), "hello\\nworld");
}

#[test]
fn test_tokens_ext_lossy() {
    let input = b"hello\\uD83D"; // lone surrogate
    let got: String = unescape(input).repairing().lossy().collect_as();
    assert_eq!(got, "hello");
}

#[test]
fn test_tokens_ext_reader() {
    let input = "hello\\nworld";
    let mut reader = unescape(input).reader();
    let mut buf = String::new();
    reader.read_to_string(&mut buf).unwrap();
    assert_eq!(buf, "hello\nworld");
}

#[test]
fn test_tokens_ext_repairing() {
    // Contains invalid escape character \x
    let input = b"hello\\xworld";
    let got: String = unescape(input).repairing().lossy().collect_as();
    assert_eq!(got, "helloworld");
}
