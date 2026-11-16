//! # Streaming JSON String Escape/Unescape
//!
//! Welcome to a highly efficient, `no_std` compatible library for handling JSON string escaping and unescaping. This crate provides iterator-based tools that process strings on the fly, avoiding heap allocations for the entire result. It's designed for performance-critical applications, such as parsing large JSON files or working in memory-constrained environments. ⚡
//!
//! The core of the library is two iterator structs:
//! - **[`Escape`]**: Takes a string slice (`&str`) and yields escaped string slices ready for JSON serialization.
//! - **[`Unescape`]**: Takes an [`Input`] representing the content of a JSON string and yields decoded byte slices.
//!
//! ## Key Features
//! - **Zero-Copy Slicing**: For sequences of characters that don't need modification, the iterators yield slices that borrow directly from the input, avoiding unnecessary data copying.
//! - **Comprehensive JSON Support**: Correctly handles all standard JSON escapes: `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`.
//! - **Full Unicode Handling**: Correctly decodes `\uXXXX` sequences, including full support for UTF-16 surrogate pairs (e.g., `\uD83D\uDE00` for `😀`).
//! - **Robust Error Handling**: The `Unescape` iterator returns descriptive errors (`UnescapeError`) for invalid or truncated escape sequences, making debugging straightforward.
//! - **Allocation Control** (with `alloc` feature): Provides convenient methods to collect the iterator's output into owned types like `String` or `Cow<str>`.
//! - **`std::io` Integration** (with `std` feature): The `Unescape` iterator implements `std::io::Read`, allowing it to be used as an efficient reader for I/O streams.
//!
//! ## Quick Start: Escaping a String
//!
//! ```
//! use json_escape::escape;
//! use json_escape::escape::Token;
//!
//! let input = "Hello, \"world\"!\nThis contains a \\ backslash.";
//! let expected = r#"Hello, \"world\"!\nThis contains a \\ backslash."#;
//!
//! // The `escape` function returns an iterator.
//! let mut escaper = escape(input);
//!
//! // You can iterate over the chunks:
//! assert_eq!(escaper.next().unwrap().as_str(), "Hello, ");
//! assert_eq!(escaper.next().unwrap().as_str(), r#"\""#);
//! assert_eq!(escaper.next().unwrap().as_str(), "world");
//! // ...and so on.
//! ```
//!
//! ## Quick Start: Unescaping a String
//!
//! ```
//! use json_escape::unescape;
//!
//! let input = r#"A 😀 emoji: \uD83D\uDE00 and a tab\t!"#;
//!
//! // The unescape iterator yields `Result<Token, _>`.
//! let unescaper = unescape(input);
//! ```
//!
//! ## Quick Start: Compile-Time Macros
//!
//! If your strings are known at compile time, you can eliminate runtime overhead entirely by enabling the `macros` feature. This provides `escape!`, `unescape!`, `escape_file!`, and `unescape_file!` which execute during compilation and yield `&'static str`.
//!
//! ```
//! # #[cfg(feature = "macros")]
//! # {
//! use json_escape::{escape, unescape};
//!
//! let safe = escape!("hello\nworld"); // -> "hello\\nworld"
//! let raw = unescape!(r#"hello\nworld"#); // -> "hello\nworld"
//! # }
//! ```
//!
//! This crate is designed for high-performance, zero-allocation escaping and
//! unescaping. For most use cases, the functions in this root module provide the
//! best balance of ergonomics and speed.
#![no_std]
#![deny(clippy::undocumented_unsafe_blocks)]
#![deny(missing_debug_implementations, missing_copy_implementations)]
#![cfg_attr(all(feature = "simd", nightly), feature(portable_simd))]

#[cfg(any(test, feature = "std"))]
extern crate std;

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "macros")]
pub use json_escape_macro::{escape, escape_file, unescape, unescape_file};

#[macro_use]
pub(crate) mod utils;

pub mod error;
pub mod escape;
pub mod input;
pub mod unescape;

pub use error::{TokenizeError, TokenizeResult, UnescapeError, Utf8TokenizeResult};
pub use escape::escape;
pub use escape::{Escape, Token as EscapeToken};
pub use input::Input;
pub use unescape::token::{TokensExt, TryExtendTokens, TryToken};
pub use unescape::{
    ControlCharRejectScanner, JsonScanner, LiteralTokenResult, QuoteScanner,
    Token as UnescapeToken, TokenResult, TokenStep, Unescape, unescape, unescape_maybe_quoted,
    unescape_until_quote, unescape_with_scanner,
};
