use json_escape::{TokensExt, unescape::Token, unescape_until_quote};

/// A mock deserializer that tries to parse a JSON string,
/// including handling the starting and ending quotes.
pub struct StringDeserializer<'a> {
    input: &'a [u8],
    offset: usize,
}

impl<'a> StringDeserializer<'a> {
    pub fn new(input: &'a [u8]) -> Self {
        Self { input, offset: 0 }
    }

    /// Tries to parse a JSON string from the current offset.
    /// Returns the parsed String and advances the offset.
    pub fn parse_string(&mut self) -> Result<String, String> {
        if self.offset >= self.input.len() {
            return Err("EOF before string".into());
        }

        // 1. Check for starting quote
        if self.input[self.offset] != b'"' {
            return Err("Expected starting quote".into());
        }
        self.offset += 1;

        // We don't need to pre-scan anymore! We can just pass the unbounded tail
        // and let UnescapeTokens with JsonScanner handle the quotes.
        let string_content = &self.input[self.offset..];

        let mut result = String::new();
        let mut unescaper = unescape_until_quote(string_content);

        for res in unescaper.by_ref() {
            match res {
                Ok(Token::Literal(bytes)) => {
                    let s = std::str::from_utf8(bytes).map_err(|_| "Invalid UTF-8")?;
                    result.push_str(s);
                }
                Ok(Token::Unescaped(ch)) => {
                    result.push_str(ch.as_str());
                }
                Err(e) => return Err(format!("Unescape error: {:?}", e)),
            }
        }

        // The unescaper stopped at the terminator (quote).
        // We can inspect the remnant to verify.
        if !unescaper.ended_on_closing_quote() {
            return Err("Expected closing quote".into());
        }

        // Update the offset to point AFTER the quote
        let remnant = unescaper.remnant();
        self.offset += (string_content.len() - remnant.len()) + 1;

        Ok(result)
    }
}

fn main() {
    let mut de = StringDeserializer::new(br#"  "hello \"world\"\n"  "#);
    de.offset = 2; // skip spaces

    match de.parse_string() {
        Ok(s) => println!("Parsed: {}", s),
        Err(e) => eprintln!("Error: {}", e),
    }
}
