//! Demonstrates streaming unescape from a file using `UnescapeStream`.

use colorless::FallibleExt;
use json_escape::unescape::DefaultScanner;
use json_escape::unescape::stream::{ChunkedReadSource, UnescapeStream};
use std::error::Error;
use std::fs::File;
use std::path::PathBuf;

fn main() -> Result<(), Box<dyn Error>> {
    let file_path = get_file_path();

    // Example input file: contains escaped JSON string like
    //   "Hello, \\\"stream\\\"! \\uD83D\\uDE00 Goodbye!"
    let file = File::open(file_path)
        .expect("Failed to open tests/data/escaped.txt. Make sure the file exists.");

    let mut result = Vec::new();

    UnescapeStream::new(ChunkedReadSource::new(file), DefaultScanner)
        .unescape_into(&mut result)
        .result_()??;

    println!(
        "Unescaped file content:\n{}",
        String::from_utf8_lossy(&result)
    );
    Ok(())
}

fn get_file_path() -> PathBuf {
    let manifest_dir = env!("CARGO_MANIFEST_DIR");
    let mut file_path = PathBuf::from(manifest_dir);
    file_path.push("tests/data/escaped.txt");
    file_path
}
