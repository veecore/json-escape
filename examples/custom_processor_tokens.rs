//! Shows how to use the low-level token API for custom processing.

use json_escape::escape::escape;
use json_escape::{unescape::Token, unescape::unescape};

fn main() {
    let raw = "Hello, \"world\"!\nThis is a backslash: \\";
    println!("Original: {}", raw);

    // Escape using tokens
    let escaped: String = escape(raw).map(|t| t.to_string()).collect();

    println!("Escaped: {}", escaped);

    // Unescape back into tokens
    let mut unescaped = String::new();
    for res in unescape(escaped.as_str()) {
        match res.unwrap() {
            Token::Literal(text) => unescaped.push_str(text),
            Token::Unescaped(c) => unescaped.push_str(c.as_str()),
        }
    }

    println!("Round-tripped: {}", unescaped);
}
