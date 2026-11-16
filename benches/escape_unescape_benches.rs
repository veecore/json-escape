use colorless::IdentityExt;
use colorless::iter::from_iter;
use criterion::{BenchmarkId, Criterion, black_box, criterion_group, criterion_main};
use json_escape::unescape::DefaultScanner;
use json_escape::unescape::stream::{IterSource, UnescapeStream};
use json_escape::{UnescapeToken as Token, escape as escape_str, unescape};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// --- Benchmark Data ---
// A string with no characters that need escaping to test the best-case scenario.
const NO_ESCAPES: &str = "This is a simple string without any special characters to escape. It's just plain ASCII text, designed to test the best-case performance scenario where the iterator can yield the entire string as a single slice without any processing.";
// A string with a few common escape sequences to represent a typical workload.
const SPARSE_ESCAPES: &str = r#"Here's a string with a "quote" and a \\ backslash.
It also includes a newline and a	tab. This represents a more typical use case for JSON strings."#;
// A string with many characters requiring escaping to stress-test the logic.
const DENSE_ESCAPES: &str = r#""\"\\\/\b\f\n\r\t""#;
// Raw and escaped versions of a string focused on Unicode escapes, including surrogate pairs.
const UNICODE_ESCAPES_RAW: &str = r#"Unicode test: éàçüö. Emoji: 😀. More symbols: ❤️✅."#;
const UNICODE_ESCAPES_ESCAPED: &str = r#"Unicode test: \u00e9\u00e0\u00e7\u00fc\u00f6. Emoji: \uD83D\uDE00. More symbols: \u2764\uFE0F\u2705."#;

fn benchmark_find_escape_char(c: &mut Criterion) {
    use json_escape::escape::scan::{DefaultScanner, Scanner};

    let mut group = c.benchmark_group("Find Escape Char");

    fn find_escape_char_plain(bytes: &[u8]) -> Option<usize> {
        bytes
            .iter()
            .position(|&b| b == b'"' || b == b'\\' || b < 0x20)
    }

    for (id, input) in [
        ("No Escapes", NO_ESCAPES),
        ("Sparse Escapes", SPARSE_ESCAPES),
        ("Dense Escapes", DENSE_ESCAPES),
        ("Unicode", UNICODE_ESCAPES_RAW),
    ]
    .iter()
    {
        group.bench_with_input(*id, input, |b, i| {
            let mut scanner = DefaultScanner;
            b.iter(|| black_box(scanner.scan(black_box(i))))
        });

        group.bench_with_input(format!("Plain/{id}"), input, |b, i| {
            b.iter(|| black_box(find_escape_char_plain(black_box(i.as_bytes()))))
        });
    }

    group.finish();
}

macro_rules! benchmark_pair {
    (
        $group:expr,
        $bench_name:literal,
        ($input_id:expr, $input_val:expr),
        $func_name:ident,
        |$b:ident, $i:ident, $api_fn:ident| $body:block
    ) => {
        $group.bench_with_input(
            BenchmarkId::new($bench_name, $input_id),
            $input_val,
            |$b, &$i| {
                let $api_fn = $func_name;
                $body
            },
        );
    };
}

/// Benchmarks for the `escape_str` functionality.
fn escape_benchmarks(c: &mut Criterion) {
    let mut group = c.benchmark_group("Escape");

    for (id, input) in [
        ("No Escapes", NO_ESCAPES),
        ("Sparse Escapes", SPARSE_ESCAPES),
        ("Dense Escapes", DENSE_ESCAPES),
        ("Unicode", UNICODE_ESCAPES_RAW),
    ]
    .iter()
    {
        benchmark_pair!(
            &mut group,
            "Iterate Only",
            (id, input),
            escape_str,
            |b, i, a_fn| {
                b.iter(|| {
                    for chunk in a_fn(i) {
                        black_box(chunk);
                    }
                })
            }
        );

        benchmark_pair!(
            &mut group,
            "Collect to String",
            (id, input),
            escape_str,
            |b, i, a_fn| {
                b.iter(|| {
                    let s: String = a_fn(i).collect();
                    black_box(s);
                })
            }
        );

        benchmark_pair!(
            &mut group,
            "Write to Sink",
            (id, input),
            escape_str,
            |b, i, a_fn| {
                struct CountWriter(usize);
                impl std::fmt::Write for CountWriter {
                    fn write_str(&mut self, s: &str) -> std::fmt::Result {
                        self.0 += s.len();
                        Ok(())
                    }
                }
                b.iter(|| {
                    let mut sink = CountWriter(0);
                    use std::fmt::Write;
                    write!(sink, "{}", a_fn(i)).unwrap();
                    black_box(sink.0);
                })
            }
        );
    }

    group.bench_function("Escape::collect String (No Escapes)", |b| {
        b.iter(|| {
            let escaped: String = escape_str(NO_ESCAPES).collect();
            black_box(escaped);
        })
    });

    group.bench_function("Escape::collect String (Sparse Escapes)", |b| {
        b.iter(|| {
            let escaped: String = escape_str(SPARSE_ESCAPES).collect();
            black_box(escaped);
        })
    });

    group.finish();
}

/// Benchmarks for the `unescape` functionality.
fn unescape_benchmarks(c: &mut Criterion) {
    let mut group = c.benchmark_group("Unescape");

    for (id, input_escaped) in [
        ("No Escapes", NO_ESCAPES),
        ("Sparse Escapes", SPARSE_ESCAPES),
        ("Dense Escapes", DENSE_ESCAPES),
        ("Unicode", UNICODE_ESCAPES_ESCAPED),
    ]
    .iter()
    {
        benchmark_pair!(
            &mut group,
            "Iterate Only",
            (id, input_escaped),
            unescape,
            |b, i, a_fn| {
                b.iter(|| {
                    for r in a_fn(i) {
                        let _ = black_box(r);
                    }
                })
            }
        );

        group.bench_with_input(
            BenchmarkId::new("Read to Vec", id),
            input_escaped,
            |b, &i| {
                b.iter(|| {
                    let reader = unescape(i);
                    let mut buf = Vec::with_capacity(i.len());
                    for token in reader {
                        let token = token.unwrap();
                        match token {
                            Token::Literal(s) => buf.extend_from_slice(s.as_bytes()),
                            Token::Unescaped(ch) => buf.extend_from_slice(ch.as_bytes()),
                        }
                    }
                    black_box(buf);
                })
            },
        );

        benchmark_pair!(
            &mut group,
            "Decode UTF-8",
            (id, input_escaped),
            unescape,
            |b, i, a_fn| {
                b.iter(|| {
                    let mut s = String::with_capacity(i.len());
                    for token in a_fn(i) {
                        match token.unwrap() {
                            Token::Literal(text) => {
                                s.push_str(text);
                            }
                            Token::Unescaped(ch) => s.push_str(ch.as_str()),
                        }
                    }
                    black_box(s);
                })
            }
        );
    }

    group.finish();
}

fn unescape_streaming_benchmarks(c: &mut Criterion) {
    let mut group = c.benchmark_group("Unescape Stream vs Buffer");

    const TOTAL_SIZE: usize = 1024 * 1024; // 1 MiB total data
    const CHUNK_SIZES: &[usize] = &[64, 1024, 16 * 1024];

    fn generate_data(base: &str, size: usize) -> Vec<u8> {
        let mut data = Vec::with_capacity(size);
        let base_bytes = base.as_bytes();
        if base_bytes.is_empty() {
            return data;
        }
        while data.len() + base_bytes.len() <= size {
            data.extend_from_slice(base_bytes);
        }
        data
    }

    for (id, base_str) in [
        ("NoEscapes", NO_ESCAPES),
        ("SparseEscapes", SPARSE_ESCAPES),
        ("DenseEscapes", DENSE_ESCAPES),
        ("UnicodeEscapes", UNICODE_ESCAPES_ESCAPED),
    ]
    .iter()
    {
        let source_data = generate_data(base_str, TOTAL_SIZE);

        for &chunk_size in CHUNK_SIZES {
            let bench_id = format!("{}/{}B_chunks", id, chunk_size);

            group.bench_with_input(
                BenchmarkId::new("Streaming", &bench_id),
                &(source_data.clone(), chunk_size),
                |b, (data, cs)| {
                    b.iter(move || {
                        let mut stream = UnescapeStream::new(
                            IterSource(from_iter(data.chunks(*cs))),
                            DefaultScanner,
                        );
                        let mut output = Vec::with_capacity(TOTAL_SIZE);
                        stream.unescape_into(&mut output).sync_().unwrap();
                        black_box(output);
                    });
                },
            );

            group.bench_with_input(
                BenchmarkId::new("Buffering", &bench_id),
                &(source_data.clone(), chunk_size),
                |b, (data, cs)| {
                    b.iter(|| {
                        let mut full_buffer = Vec::with_capacity(TOTAL_SIZE);
                        for chunk in data.chunks(*cs) {
                            full_buffer.extend_from_slice(chunk);
                        }

                        let mut result = String::with_capacity(full_buffer.len());
                        for token in unescape(&full_buffer) {
                            match token.unwrap() {
                                Token::Literal(bytes) => {
                                    result.push_str(unsafe { std::str::from_utf8_unchecked(bytes) })
                                }
                                Token::Unescaped(ch) => result.push_str(ch.as_str()),
                            }
                        }
                        black_box(result);
                    });
                },
            );
        }
    }

    group.finish();
}

#[derive(Deserialize)]
struct OuterPayload<'a> {
    #[serde(borrow)]
    json_string: &'a serde_json::value::RawValue,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
struct InnerPayload {
    id: u64,
    name: String,
    is_active: bool,
    scores: Vec<i32>,
    metadata: HashMap<String, String>,
}

fn generate_nested_json_string(size: usize) -> String {
    let mut metadata = HashMap::new();
    for i in 0..size / 2 {
        metadata.insert(format!("key_{i}"), format!("value_{i}"));
    }

    let inner = InnerPayload {
        id: 12345,
        name: "Benchmark Payload".to_string(),
        is_active: true,
        scores: (0..size as i32).collect(),
        metadata,
    };

    let inner_json_str = serde_json::to_string(&inner).unwrap();

    let outer_json = serde_json::json!({
        "json_string": inner_json_str
    });

    serde_json::to_string(&outer_json).unwrap()
}

fn nested_json_benchmarks(c: &mut Criterion) {
    let mut group = c.benchmark_group("Nested JSON Parsing");

    for &size in &[10, 100, 1000] {
        let nested_json = generate_nested_json_string(size);

        group.bench_with_input(
            BenchmarkId::new("Heap Allocation", size),
            &nested_json,
            |b, data| {
                b.iter(|| {
                    let outer: OuterPayload<'_> = serde_json::from_str(data).unwrap();
                    let unescaped_string: String =
                        serde_json::from_str(outer.json_string.get()).unwrap();
                    let inner: InnerPayload = serde_json::from_str(&unescaped_string).unwrap();
                    black_box(inner);
                })
            },
        );

        group.bench_with_input(
            BenchmarkId::new("Streaming (json_escape)", size),
            &nested_json,
            |b, data| {
                b.iter(|| {
                    let outer: OuterPayload<'_> = serde_json::from_str(data).unwrap();
                    let raw = outer.json_string.get();
                    let inner_slice = &raw[1..raw.len() - 1];
                    let reader = unescape(inner_slice);
                    let mut s = String::new();
                    for token in reader {
                        match token.unwrap() {
                            Token::Literal(text) => {
                                s.push_str(text);
                            }
                            Token::Unescaped(ch) => s.push_str(ch.as_str()),
                        }
                    }
                    let inner: InnerPayload = serde_json::from_str(&s).unwrap();
                    black_box(inner);
                })
            },
        );
    }

    group.finish();
}

fn comparison_benchmarks(c: &mut Criterion) {
    let mut group = c.benchmark_group("Comparison vs serde_json");

    for (id, input) in [
        ("No Escapes", NO_ESCAPES),
        ("Sparse Escapes", SPARSE_ESCAPES),
        ("Unicode", UNICODE_ESCAPES_RAW),
    ]
    .iter()
    {
        group.bench_with_input(
            BenchmarkId::new("escape/serde_json::to_string", id),
            input,
            |b, &i| {
                b.iter(|| {
                    black_box(serde_json::to_string(i).unwrap());
                })
            },
        );

        let json_literal = format!(r#""{}""#, escape_str(*input).collect::<String>());

        group.bench_with_input(
            BenchmarkId::new("unescape/serde_json::from_str", id),
            &json_literal,
            |b, i| {
                b.iter(|| {
                    let s: String = serde_json::from_str(i).unwrap();
                    black_box(s);
                })
            },
        );
    }
    group.finish();
}

criterion_group!(
    benches,
    // benchmark_find_escape_char,
    // escape_benchmarks,
    // unescape_benchmarks,
    unescape_streaming_benchmarks,
    // nested_json_benchmarks,
    // comparison_benchmarks
);
criterion_main!(benches);
