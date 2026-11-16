# json-escape

[![crates.io](https://img.shields.io/crates/v/json-escape.svg)](https://crates.io/crates/json-escape)
[![docs.rs](https://docs.rs/json-escape/badge.svg)](https://docs.rs/json-escape)
[![CI](https://github.com/veecore/json-escape/actions/workflows/ci.yml/badge.svg)](https://github.com/veecore/json-escape/actions)

A highly **ergonomic**, well-tested, `no_std` library for streaming JSON string escaping and unescaping. It processes JSON strings with **zero-copy slicing** and **no intermediate allocations**, ensuring both high performance and **RFC-compliant** correctness, ideal for parsers, I/O operations, and memory-constrained environments. ✅

The library provides a layered API to fit your needs:

- **High-Level Iterators**: The `escape_str` and `unescape` functions provide a simple, iterator-based way to process entire string slices.
- **Streaming for I/O**: The `stream::UnescapeStream` struct processes data in chunks, perfect for reading from files or network sockets.
- **Low-Level Tokens**: The `token` module offers the most granular control for building custom processors.

This multi-faceted approach avoids allocating a single large buffer for the result, making it incredibly efficient for large data processing.

---

## Key Features

- **🎯 Ergonomic & Intuitive**: Simple-to-use functions that integrate cleanly with Rust's ecosystem.
- **🚀 True Streaming for I/O**: The `stream` module handles chunked data from any source, correctly parsing escape sequences that are split across buffer boundaries.
- **✨ Zero-Copy Slicing**: For sequences that don't need modification, the iterators yield slices borrowed directly from the input.
- **✅ Correct & Compliant**: Fully compliant with RFC 8259 for all escape sequences, including full support for UTF-16 surrogate pairs (`\uD83D\uDE00` for 😀).
- **🧩 `no_std` Compatible**: Usable in embedded systems and other memory-constrained environments (with the `alloc` feature for owned conversions).
- **⚙️ Full Functionality**: Implements `PartialEq` for convenient testing and provides `std::io::Read` integration (with the `std` feature) for plugging directly into libraries like `serde_json`.

---

## Quick Start

### Escaping a String

```rust
use json_escape::escape_str;
use std::borrow::Cow;

let input = "Hello, \"world\"!\nThis is a backslash: \\";
let expected = r#"Hello, \"world\"!\nThis is a backslash: \\"#;

// escape_str returns an iterator. Collect it into a String.
let escaped_string: String = escape_str(input).collect();
assert_eq!(escaped_string, expected);
````

### Unescaping a String Slice

```rust
use json_escape::unescape;
use std::borrow::Cow;

let input = r#"Emoji: \uD83D\uDE00 and a tab\t!"#;
let expected = "Emoji: 😀 and a tab\t!";

// unescape returns an iterator over Result<&[u8], _>.
// The `decode_utf8` helper collects and validates the output.
let decoded_cow: Cow<str> = unescape(input).decode_utf8().unwrap();
assert_eq!(decoded_cow, expected);
```


### Compile-Time Macros

If your JSON strings are known at compile time, you can eliminate runtime overhead entirely by enabling the `macros` feature:

```toml
[dependencies]
json-escape = { version = "0.3.1", features = ["macros"] }
```

```rust
use json_escape::{escape, unescape};

// These compile down directly to static string literals!
let safe = escape!("hello\nworld"); // -> "hello\\nworld"
let raw = unescape!(r#"hello\nworld"#); // -> "hello\nworld"
```

-----

## Streaming Unescape for I/O (Powered by Colorless) 🚀

The crate provides allocation-free, incremental unescaping of chunked streams via `stream::UnescapeStream`. It correctly stitches boundary-spanning escape sequences—such as UTF-16 surrogate pairs (`\uD83D\uDE00`) or standard multi-byte escapes split across buffer boundaries.

### Write-Once Sync & Async Control Flow

The streaming engine is built on [**Colorless**](https://github.com/veecore/colorless-rs), an experimental Rust toolkit for write-once control flow across multiple execution contexts. By parameterizing over `ChunkSource` and `TokenSink`, the exact same unescape loop operates seamlessly across:
- **Synchronous execution** (e.g. `std::io::Read`, in-memory iterators)
- **Asynchronous state machines** (e.g. async I/O streams, network sockets)

without runtime boxing, dynamic dispatch, or code duplication.

### Example: Streaming from a File or Reader

```rust
use std::fs::File;
use colorless::FallibleExt;
use json_escape::unescape::DefaultScanner;
use json_escape::unescape::stream::{ChunkedReadSource, UnescapeStream};

let file = File::open("tests/data/escaped.txt")?;
let mut output = Vec::new();

// UnescapeStream stitches boundary chunks directly into any TokenSink (e.g. Vec<u8> or String)
UnescapeStream::new(ChunkedReadSource::new(file), DefaultScanner)
    .unescape_into(&mut output)
    .result_()??;

println!("Unescaped: {}", String::from_utf8_lossy(&output));
```

### Example: Streaming In-Memory Chunks

```rust
use colorless::IdentityExt;
use colorless::iter::from_iter;
use json_escape::unescape::DefaultScanner;
use json_escape::unescape::stream::{IterSource, UnescapeStream};

// A surrogate pair \uD83D\uDE00 (😀) split across chunk boundaries
let chunks = vec![
    r#"Hello, \"world\"! \uD83D"#,
    r#"\uDE00 Goodbye!"#,
];
let mut output = String::new();

let mut stream = UnescapeStream::new(IterSource(from_iter(chunks)), DefaultScanner);
stream.unescape_into(&mut output).sync_().unwrap();

assert_eq!(output, "Hello, \"world\"! 😀 Goodbye!");
```

### Async Streams

When working with async sources and sinks, drive the pipeline with `colorless::AsyncExt`:

```rust
use colorless::AsyncExt;

// Drives the exact same unescape state machine asynchronously:
stream.unescape_into(&mut async_sink).async_().await?;
```

To enable streaming support, include the `stream` feature in `Cargo.toml`:

```toml
[dependencies]
json-escape = { version = "0.4.0", features = ["stream"] }
```

-----

## Performance

> [!WARNING]
> **Advisory on v0.4.0 Performance & Experimental Focus**
> In this release, the codebase underwent extensive restructuring to experiment with modular architectures, pluggable boundary scanners, compile-time macros, and integration with `colorless`.
> **This release has not yet been audited or tuned for raw performance.** Recent benchmarks indicate that streaming is currently not decisively faster than buffering, and users may experience a non-severe throughput drop compared to v0.3.x. If your existing production workloads rely strictly on peak streaming throughput from v0.3.x, you may wish to remain on v0.3.1 while we profile and optimize the new implementation for a future release.

The library's design focuses on minimizing allocations and maximizing throughput. A SWAR-based (SIMD Within a Register) algorithm makes scanning for escapes nearly free, but the biggest advantage comes from the `UnescapeStream` API for I/O tasks.

### True Streaming Performance: `UnescapeStream` vs. Buffering

To quantify the advantage of true streaming, we benchmarked `UnescapeStream` against the traditional approach of collecting all I/O chunks into a single buffer *before* unescaping.

The results below reflect benchmarks from earlier v0.3 releases:

| Workload | Chunk Size | Performance Advantage (Streaming vs. Buffering) |
| :--- | :--- | :--- |
| **Dense & Unicode Escapes** | All Sizes | 🚀 Up to **5× faster** |
| **Sparse Escapes** | All Sizes | ✅ Up to **2.2× faster** |
| **No Escapes (Ideal I/O)**| Typical (≥1KB) | 👍 **1.7× faster** |

**Why is streaming so much faster?**

- **Single-Pass Processing**: The streaming API processes data *as it arrives*. It avoids the massive overhead of the "collect-then-process" model, which must first perform a full memory copy of the entire dataset into a new buffer before it can even begin unescaping.
- **Immediate Output**: This single-pass architecture means work gets done sooner, which can lead to lower latency in interactive applications.
- **Lower Memory Footprint**: While not measured here, the streaming approach uses constant, minimal memory (just a tiny internal buffer), whereas the buffering method requires enough memory to hold the *entire* dataset at once.

The only scenario where buffering has a slight edge is with trivial data (no escapes) and unrealistically small chunks (e.g., 64 bytes), where the overhead of repeated function calls outweighs the memory copy cost. For any typical I/O pattern, `UnescapeStream` is the superior choice.

-----

## Low-Level APIs (`token` and `scan`)

For advanced use cases, the `token` and `scan` modules provide granular control:

  - `json_escape::token`: The lowest-level API. It yields `UnescapedToken` and `EscapedToken` enums, which separate literal slices from processed characters. This is the most flexible and composable API, ideal for building custom state machines or parsers.
  - `json_escape::scan`: Pluggable boundary scanners (`Scanner`, `DefaultScanner`, `JsonScanner`, `QuoteScanner`) to customize when escaping and unescaping pause or split chunks (e.g. strict control-character and quote detection for deserializers).

-----

## Examples

You can find complete, runnable examples in the [`examples/`](examples) directory of the project repository. These are great for copy-pasting and learning how to use the library in different scenarios:

  - `simple_unescape.rs`: Basic usage of the high-level `unescape` iterator.
  - `stream_file.rs`: A practical example of using `UnescapeStream` to read and process a file.
  - `zero_copy_serde.rs`: Demonstrates how to parse a JSON field containing an escaped JSON string directly into a `serde` struct without intermediate allocations.
  - `mock_deserializer.rs`: Demonstrates how to parse a JSON string with `unescape_until_quote` without manual pre-scanning.

-----

## Changelog

This project follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/). All notable changes, including new features, bug fixes, and performance improvements, are documented in the **[`CHANGELOG.md`](CHANGELOG.md)** file. We encourage users to review it for transparency between releases.

-----

## Installation

Add this to your `Cargo.toml`:

```toml
[dependencies]
json-escape = "0.4.0"
```

### Feature Flags

  - `alloc` (enabled by default): Provides `Cow`, `String`, and `Vec` conversions.
  - `std` (enabled by default): Provides `std::io::Read` and `std::error::Error` implementations.
  - `macros`: Provides compile-time `escape!`, `unescape!`, `escape_file!`, and `unescape_file!`.
  - `stream`: Enables `UnescapeStream` for streaming I/O.

For `no_std` environments without an allocator, use:

```toml
[dependencies]
json-escape = { version = "0.4.0", default-features = false }
```

## License

This project is licensed under either of

  - Apache License, Version 2.0, ([LICENSE-APACHE](http://www.apache.org/licenses/LICENSE-2.0))
  - MIT license ([LICENSE-MIT](http://opensource.org/licenses/MIT))

at your option.