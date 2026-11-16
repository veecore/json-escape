use json_escape::{TokensExt, unescape};

fn main() {
    let input = r#"Emoji: \uD83D\uDE00 and a tab\t!"#;
    let expected = "Emoji: 😀 and a tab\t!";

    // `unescape` returns an iterator over tokens.
    // `.lossy().collect_as()` collects and validates into a `String`.
    let decoded: String = unescape(input).lossy().collect_as().unwrap();

    assert_eq!(decoded, expected);
    println!("Unescaped string: {}", decoded);
}
