#[cfg(feature = "macros")]
mod macro_tests {
    use json_escape::{escape, escape_file, unescape, unescape_file};

    #[test]
    fn test_escape_macro() {
        assert_eq!(escape!("hello\nworld"), "hello\\nworld");
        assert_eq!(escape!("\"quotes\""), "\\\"quotes\\\"");
        assert_eq!(escape!("\x08\x0C"), "\\b\\f");
    }

    #[test]
    fn test_unescape_macro() {
        assert_eq!(unescape!("hello\\nworld"), "hello\nworld");
        assert_eq!(unescape!("\\\"quotes\\\""), "\"quotes\"");
        assert_eq!(unescape!("\\uD83D\\uDE00"), "😀");
    }

    #[test]
    fn test_escape_file_macro() {
        let escaped = escape_file!("Cargo.toml");
        assert!(escaped.contains("[package]"));
        assert!(escaped.contains("name = \\\"json-escape\\\""));
    }

    #[test]
    fn test_unescape_file_macro() {
        let unescaped = unescape_file!("Cargo.toml");
        assert!(unescaped.contains("[package]"));
        assert!(unescaped.contains("name = \"json-escape\""));
    }
}
