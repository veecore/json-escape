# json_escape Examples

This directory contains small, self-contained examples that demonstrate how to use
`json_escape` in different ways — from basic string unescaping to streaming I/O with
[Colorless](https://github.com/veecore/colorless-rs) and zero-copy integration with `serde_json`.

Each example is runnable with:

```bash
cargo run --example <name> --all-features
```

---

## Examples

### 1. [`simple_unescape.rs`](simple_unescape.rs)

* **What it shows**: The basics of unescaping a string slice.
* **Key API**: [`unescape`] + `.decode_utf8()`
* **Run**:

  ```bash
  cargo run --example simple_unescape
  ```

---

### 2. [`stream_file.rs`](stream_file.rs)

* **What it shows**:
  Streaming unescape from a file using [`UnescapeStream`] powered by [Colorless](https://github.com/veecore/colorless-rs).
* **How it works**:
  * Wraps a `File` in `ChunkedReadSource`.
  * Feeds chunks into `UnescapeStream` with `DefaultScanner`.
  * Sinks unescaped tokens directly into a `Vec<u8>` using `.unescape_into(&mut result).result_()??`.
* **Why it matters**:
  Demonstrates chunked I/O unescaping that handles boundary-spanning escapes without buffering the entire input.
* **Run**:

  ```bash
  cargo run --example stream_file --features stream
  ```

---

### 3. [`mock_deserializer.rs`](mock_deserializer.rs)

* **What it shows**:
  Building a JSON string parser using `unescape_until_quote`.
* **How it works**:
  * Passes the unbounded tail of the input directly to `unescape_until_quote`.
  * Unescapes tokens while scanning for the terminating quote.
  * Checks `.ended_on_closing_quote()` and retrieves the `.remnant()` to advance the deserializer's offset.
* **Why it matters**:
  Eliminates manual pre-scanning in deserializers and parsers.
* **Run**:

  ```bash
  cargo run --example mock_deserializer
  ```

---

### 4. [`zero_copy_serde.rs`](zero_copy_serde.rs)

* **What it shows**:
  Advanced integration with [`serde_json`] using `RawValue`.
* **How it works**:
  * Parses outer JSON with a raw, escaped payload.
  * Uses [`unescape_quoted`] to create a streaming reader.
  * Deserializes the inner payload directly without allocating an intermediate string.
* **Why it matters**:
  Demonstrates **zero-copy JSON parsing** for maximum efficiency.
* **Run**:

  ```bash
  cargo run --example zero_copy_serde
  ```

---

### 5. [`custom_processor_tokens.rs`](custom_processor_tokens.rs)

* **What it shows**:
  How to work directly with the low-level token API.
* **How it works**:
  * Iterates over `Token::Literal` and `Token::Unescaped`.
  * Custom processing logic (e.g. transforming or filtering tokens on the fly).
* **Why it matters**:
  Gives you maximum control if you need custom escape/unescape behavior.
* **Run**:

  ```bash
  cargo run --example custom_processor_tokens
  ```

---

## Suggested Learning Order

1. Start with **`simple_unescape.rs`** to understand the basics.
2. Explore **`mock_deserializer.rs`** for quote-bounded parsing.
3. Move to **`stream_file.rs`** to see chunked I/O streaming.
4. Explore **`zero_copy_serde.rs`** for advanced serde integration.
5. Finally, dive into **`custom_processor_tokens.rs`** for low-level control.

---

## Running All Examples

```bash
cargo test --examples --all-features
```
