use json_escape::unescape::{Token, UnescapedToken, unescape};

#[test]
fn main() {
    let mut a = unescape(br#"\uD83D\uDE0E \u00A2 Let's go"#);
    let b = unescape(br#"\u00A2 Let's go"#);

    // Read the Unicode escape sequence
    assert_eq!(
        a.next().unwrap().unwrap(),
        Token::<&[u8]>::Unescaped(UnescapedToken::from_char('😎'))
    );

    // Read the space
    assert_eq!(a.next().unwrap().unwrap(), Token::Literal(b" ".as_slice()));

    // Now a and b are equal...
    assert_eq!(a, b);
}
