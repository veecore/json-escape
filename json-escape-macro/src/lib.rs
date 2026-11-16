extern crate proc_macro;

use proc_macro::TokenStream;
use quote::quote;
use std::fmt::Write;
use std::path::PathBuf;
use syn::{LitStr, parse_macro_input};

/// Escapes a string at compile time.
#[proc_macro]
pub fn escape(input: TokenStream) -> TokenStream {
    let lit_str = parse_macro_input!(input as LitStr);
    let escaped = escape_string(&lit_str.value());
    let output = quote! { #escaped };
    output.into()
}

/// Unescapes a JSON string at compile time.
#[proc_macro]
pub fn unescape(input: TokenStream) -> TokenStream {
    let lit_str = parse_macro_input!(input as LitStr);
    match unescape_string(&lit_str.value()) {
        Ok(unescaped) => {
            let output = quote! { #unescaped };
            output.into()
        }
        Err(e) => syn::Error::new(lit_str.span(), format!("Failed to unescape: {}", e))
            .to_compile_error()
            .into(),
    }
}

/// Reads a file and escapes its contents at compile time.
#[proc_macro]
pub fn escape_file(input: TokenStream) -> TokenStream {
    let lit_str = parse_macro_input!(input as LitStr);
    let path = resolve_path(&lit_str.value());
    match std::fs::read_to_string(&path) {
        Ok(content) => {
            let escaped = escape_string(&content);
            let output = quote! { #escaped };
            output.into()
        }
        Err(e) => syn::Error::new(
            lit_str.span(),
            format!("Failed to read file '{}': {}", path.display(), e),
        )
        .to_compile_error()
        .into(),
    }
}

/// Reads a file and unescapes its contents at compile time.
#[proc_macro]
pub fn unescape_file(input: TokenStream) -> TokenStream {
    let lit_str = parse_macro_input!(input as LitStr);
    let path = resolve_path(&lit_str.value());
    match std::fs::read_to_string(&path) {
        Ok(content) => match unescape_string(&content) {
            Ok(unescaped) => {
                let output = quote! { #unescaped };
                output.into()
            }
            Err(e) => syn::Error::new(
                lit_str.span(),
                format!("Failed to unescape file '{}': {}", path.display(), e),
            )
            .to_compile_error()
            .into(),
        },
        Err(e) => syn::Error::new(
            lit_str.span(),
            format!("Failed to read file '{}': {}", path.display(), e),
        )
        .to_compile_error()
        .into(),
    }
}

fn resolve_path(rel_path: &str) -> PathBuf {
    let mut path = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap());
    path.push(rel_path);
    path
}

fn escape_string(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    for c in input.chars() {
        match c {
            '\x08' => out.push_str("\\b"),
            '\x09' => out.push_str("\\t"),
            '\x0A' => out.push_str("\\n"),
            '\x0C' => out.push_str("\\f"),
            '\x0D' => out.push_str("\\r"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if (c as u32) < 0x20 => {
                write!(out, "\\u{:04x}", c as u32).unwrap();
            }
            c => out.push(c),
        }
    }
    out
}

fn unescape_string(input: &str) -> Result<String, String> {
    let mut out = String::with_capacity(input.len());
    let mut chars = input.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('/') => out.push('/'),
                Some('b') => out.push('\x08'),
                Some('f') => out.push('\x0C'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('u') => {
                    let mut hex = String::new();
                    for _ in 0..4 {
                        if let Some(hc) = chars.next() {
                            hex.push(hc);
                        } else {
                            return Err("unexpected EOF in hex escape".into());
                        }
                    }
                    let val = u16::from_str_radix(&hex, 16).map_err(|_| "invalid hex format")?;

                    if (0xD800..=0xDBFF).contains(&val) {
                        // High surrogate, expect low surrogate
                        if chars.next() == Some('\\') && chars.next() == Some('u') {
                            let mut hex2 = String::new();
                            for _ in 0..4 {
                                if let Some(hc) = chars.next() {
                                    hex2.push(hc);
                                } else {
                                    return Err("unexpected EOF in second hex escape".into());
                                }
                            }
                            let val2 = u16::from_str_radix(&hex2, 16)
                                .map_err(|_| "invalid hex format for low surrogate")?;
                            let decoded = std::char::decode_utf16([val, val2].iter().copied())
                                .next()
                                .unwrap()
                                .map_err(|_| "invalid surrogate pair sequence")?;
                            out.push(decoded);
                        } else {
                            return Err("expected low surrogate after high surrogate".into());
                        }
                    } else {
                        let decoded = std::char::decode_utf16([val].iter().copied())
                            .next()
                            .unwrap()
                            .map_err(|_| "invalid unicode point")?;
                        out.push(decoded);
                    }
                }
                Some(other) => return Err(format!("invalid escape sequence: \\{}", other)),
                None => return Err("unexpected EOF after backslash".into()),
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}
