//! Pluggable boundary scanners for JSON string unescaping.
//!
//! The [`Scanner`] trait is the single extension point that lets callers control
//! *how* the unescape engine traverses a byte slice. Implement it to add custom
//! boundary detection — for example, to stop at a closing `"`, or to reject
//! unescaped control characters as required by the JSON specification.
//!
//! # Built-in scanners
//!
//! | Type | Stops at `"` | Rejects control chars | Use case |
//! |---|---|---|---|
//! | [`DefaultScanner`] | no | no | raw byte unescaping |
//! | [`QuoteScanner`] | yes | no | JSON string extraction |
//! | [`ControlCharRejectScanner`] | no | yes | validate-only |
//! | [`JsonScanner`] | yes | yes | full JSON string parsing |

use crate::error::ControlCharError;
use ::sealed::sealed;
use core::convert::Infallible;
use memchr::{memchr, memchr2};

// =============================================================================
// Core Traits & Markers (The Interface)
// =============================================================================
/// A pluggable boundary detector for the unescaping engine.
///
/// The [`Unescape`](crate::Unescape) iterator calls `scan` on each candidate
/// byte slice to decide where the next literal run ends and an escape sequence
/// (or scanner-level stop) begins.
///
/// # Contract
///
/// - When `input.is_empty()`, **must** return `Ok(None)`.
/// - `Ok(Some(0))` — boundary is at the very first byte (a `\`).
/// - `Ok(Some(n))` where `0 < n ≤ bytes.len()` — `n` literal bytes precede the
///   next boundary. `n == bytes.len()` means no boundary was found.
/// - `Ok(None)` on non-empty input — the scanner has **halted** (e.g., hit a
///   closing `"`). Callers distinguish "input exhausted" from "halted" by
///   checking whether `bytes` is empty.
/// - `Err(e)` — `bytes[0]` is an illegal byte (e.g. a control character).
///   **The scanner must never return `Err` when `bytes[0]` is a valid byte;**
///   it returns `Ok(Some(n))` first to yield preceding literals, and only
///   `Err` on the subsequent call when the bad byte is at position 0.
///
/// # Safety and Soundness Invariants
/// Custom implementors must guarantee that if the input `bytes` is derived from a
/// valid UTF-8 string, any returned non-zero offset `n` (`Ok(Some(n))`) MUST land
/// on a valid UTF-8 character boundary (i.e. `bytes` sliced at `n` yields a valid UTF-8 boundary).
/// Since all ASCII escape characters (like `\`, `"`, control characters) are 1-byte UTF-8 code points,
/// this is naturally satisfied by stopping on these ASCII chars.
///
/// # Error position
///
/// The [`Unescape`](crate::Unescape) iterator does *not* advance its internal
/// slice on a scanner `Err` (the same behaviour as for escape-parse errors).
/// This means subsequent calls will call `scan` with the same bytes again until
/// the caller uses a repairing iterator or stops consuming.
#[sealed(pub(crate))]
pub trait Scanner {
    /// The error type produced when an illegal source byte is detected.
    ///
    /// Use [`Infallible`] for scanners that can never error (e.g. [`DefaultScanner`]).
    type Error;

    // #[colorless]
    // fn scan(&mut self, bytes: &[u8]) -> Consumed<usize>
    /// Scans `input` for the next boundary or error.
    fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Self::Error>;

    /// Scans a single byte.
    ///
    /// Returns:
    /// - `Ok(Some(true))` — byte is a boundary (`\`)
    /// - `Ok(Some(false))` — byte is a plain literal
    /// - `Ok(None)` — scanner halted (e.g. `"` with [`QuoteScanner`])
    /// - `Err(e)` — byte is illegal
    ///
    /// Implementors should keep this consistent with [`scan`](Self::scan) on a
    /// one-byte input.
    fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, Self::Error> {
        Ok(self.scan(&[byte])?.map(|n| n == 0))
    }

    /// Returns the number of bytes to skip when a scanner error `err` occurs at `bytes[0]`.
    ///
    /// The default implementation returns `bytes.len()`, safely discarding the rest of the
    /// slice without assuming the length or structure of an arbitrary scanner error.
    /// Specific scanners override this method for pinpoint recovery.
    #[inline]
    fn recover(&mut self, _err: &Self::Error, input: &[u8]) -> usize {
        input.len()
    }
}

/// A marker trait for [`Scanner`] implementations that guarantee fused behavior.
///
/// Once a `FusedScanner` returns `Ok(None)` on non-empty input (or reaches EOF/terminator),
/// all subsequent calls to `scan` or `scan_byte` will consistently return `Ok(None)`.
pub trait FusedScanner: Scanner {}

/// Marker trait for [`Scanner`] implementations that preserve streaming invariants across chunk boundaries in [`UnescapeStream`](crate::unescape::stream::UnescapeStream).
///
/// # Safety
///
/// Implementors must guarantee the following safety invariants:
/// 1. **Escape Halting**: Whenever candidate bytes start with an escape prefix (`bytes[0] == b'\\'`), `scan(bytes)` MUST return `Ok(Some(0))`.
/// 2. **Empty Input Halting**: Whenever `bytes.is_empty()`, `scan(bytes)` MUST return `Ok(None)`.
pub unsafe trait StreamSafeScanner: Scanner {}

/// Trait alias helper for scanners that never error (`Error = Infallible`).
pub trait InfallibleScanner: Scanner<Error = Infallible> {}
impl<S: Scanner<Error = Infallible> + ?Sized> InfallibleScanner for S {}

/// Trait alias helper for fused scanners that never error.
pub trait FusedInfallibleScanner: FusedScanner + InfallibleScanner {}
impl<S: FusedScanner + InfallibleScanner + ?Sized> FusedInfallibleScanner for S {}

// =============================================================================
// Scanner Definitions
// =============================================================================

/// The default scanner: searches only for the backslash character (`\`).
///
/// All other bytes are treated as literal content. This scanner **never errors**
/// and **never halts** before the end of input, making it the fastest option
/// for raw unescaping where quotes and control characters need no special handling.
///
/// This is the scanner used by [`unescape`](crate::unescape()) and
/// [`Unescape::new`](crate::Unescape::new).
#[derive(Debug, Clone, Copy, Default)]
pub struct DefaultScanner;

/// A scanner that stops at the closing double-quote of a JSON string.
///
/// Searches for `\` (escape start) and `"` (string terminator). When a `"` is
/// found at position 0 of the current slice, returns `Ok(None)` to halt the
/// iterator. When found at a later position, returns `Ok(Some(pos))` first to
/// yield the preceding literal bytes; on the next call the `"` will be at
/// position 0 and `Ok(None)` is returned.
///
/// This scanner **does not** validate control characters. Use
/// [`JsonScanner`] for full JSON string compliance.
#[derive(Debug, Clone, Copy, Default)]
pub struct QuoteScanner;

/// A scanner that rejects unescaped ASCII control characters (bytes `< 0x20`).
///
/// The JSON specification (RFC 8259 §7) requires that control characters be
/// escaped inside strings. This scanner enforces that rule without adding
/// any terminator logic. Use [`JsonScanner`] when you also need to stop at a
/// closing `"`.
///
/// # Errors
///
/// Returns [`ControlCharError`] when `bytes[0] < 0x20`.
#[derive(Debug, Clone, Copy, Default)]
pub struct ControlCharRejectScanner;

/// A full JSON string scanner: stops at `"` and rejects unescaped control chars.
///
/// This is the scanner you need for compliant JSON string parsing, equivalent to
/// combining [`QuoteScanner`] and [`ControlCharRejectScanner`] in one efficient pass.
/// It is the intended scanner for `serde_json`'s `forbid_control_characters` mode.
///
/// # Behaviour
///
/// - `"` at position 0 → `Ok(None)` (scanner halts; string is closed)
/// - `\` found → `Ok(Some(pos))` (literal up to backslash, then escape parsing)
/// - `"` at position `n > 0` → `Ok(Some(n))` (literal, then halt on next call)
/// - byte `< 0x20` at position 0 → `Err(ControlCharError { found })`
/// - byte `< 0x20` at position `n > 0` → `Ok(Some(n))` then `Err` on next call
///
/// # Errors
///
/// Returns [`ControlCharError`] when an unescaped control byte is the next byte.
#[derive(Debug, Clone, Copy, Default)]
pub struct JsonScanner;

// =============================================================================
// Blanket Implementations
// =============================================================================

#[sealed]
impl<T: Scanner + ?Sized> Scanner for &mut T {
    type Error = T::Error;

    #[inline(always)]
    fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, T::Error> {
        T::scan(self, bytes)
    }

    #[inline(always)]
    fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, T::Error> {
        T::scan_byte(self, byte)
    }

    #[inline(always)]
    fn recover(&mut self, err: &T::Error, bytes: &[u8]) -> usize {
        T::recover(self, err, bytes)
    }
}

impl<T: FusedScanner + ?Sized> FusedScanner for &mut T {}

// =============================================================================
// DefaultScanner Implementations
// =============================================================================

// SAFETY: escape is valid utf8 so it works on str backed input
#[sealed]
impl Scanner for DefaultScanner {
    type Error = Infallible;

    #[inline(always)]
    fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Infallible> {
        if bytes.is_empty() {
            return Ok(None);
        }
        Ok(Some(memchr(b'\\', bytes).unwrap_or(bytes.len())))
    }

    #[inline(always)]
    fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, Infallible> {
        Ok(Some(byte == b'\\'))
    }
}

impl FusedScanner for DefaultScanner {}
// SAFETY: DefaultScanner returns Ok(None) on empty input.
unsafe impl StreamSafeScanner for DefaultScanner {}

// =============================================================================
// QuoteScanner Implementations
// =============================================================================

#[sealed]
impl Scanner for QuoteScanner {
    type Error = Infallible;

    #[inline(always)]
    fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, Infallible> {
        if bytes.is_empty() || bytes[0] == b'"' {
            return Ok(None);
        }
        Ok(Some(memchr2(b'\\', b'"', bytes).unwrap_or(bytes.len())))
    }

    #[inline(always)]
    fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, Infallible> {
        match byte {
            b'\\' => Ok(Some(true)),
            b'"' => Ok(None),
            _ => Ok(Some(false)),
        }
    }
}

impl FusedScanner for QuoteScanner {}
// SAFETY: QuoteScanner returns Ok(None) on empty input.
unsafe impl StreamSafeScanner for QuoteScanner {}

// =============================================================================
// AsciiControlForbidScanner Implementations
// =============================================================================

#[sealed]
impl Scanner for ControlCharRejectScanner {
    type Error = ControlCharError;

    #[inline]
    fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, ControlCharError> {
        if bytes.is_empty() {
            return Ok(None);
        }
        if bytes[0] < 0x20 {
            return Err(ControlCharError { found: bytes[0] });
        }
        let memchr_pos = memchr(b'\\', bytes).unwrap_or(bytes.len());
        if let Some(c_pos) = find_control_char(&bytes[..memchr_pos]) {
            return Ok(Some(c_pos));
        }
        Ok(Some(memchr_pos))
    }

    #[inline]
    fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, ControlCharError> {
        match byte {
            b'\\' => Ok(Some(true)),
            b if b < 0x20 => Err(ControlCharError { found: b }),
            _ => Ok(Some(false)),
        }
    }

    #[inline]
    fn recover(&mut self, _err: &ControlCharError, bytes: &[u8]) -> usize {
        debug_assert!(
            !bytes.is_empty() && bytes[0] < 0x20,
            "recover called when bytes[0] is not a control byte"
        );
        1
    }
}

impl FusedScanner for ControlCharRejectScanner {}
// SAFETY: ControlCharRejectScanner returns Ok(None) on empty input.
unsafe impl StreamSafeScanner for ControlCharRejectScanner {}

// =============================================================================
// JsonStringScanner Implementations
// =============================================================================

#[sealed]
impl Scanner for JsonScanner {
    type Error = ControlCharError;

    #[inline]
    fn scan(&mut self, bytes: &[u8]) -> Result<Option<usize>, ControlCharError> {
        if bytes.is_empty() {
            return Ok(None);
        }
        // Fast-path: halt immediately on a closing quote.
        if bytes[0] == b'"' {
            return Ok(None);
        }
        // Error immediately on a control character at position 0.
        if bytes[0] < 0x20 {
            return Err(ControlCharError { found: bytes[0] });
        }

        let memchr_pos = memchr2(b'\\', b'"', bytes).unwrap_or(bytes.len());
        if let Some(c_pos) = find_control_char(&bytes[..memchr_pos]) {
            return Ok(Some(c_pos));
        }
        Ok(Some(memchr_pos))
    }

    #[inline]
    fn scan_byte(&mut self, byte: u8) -> Result<Option<bool>, ControlCharError> {
        match byte {
            b'\\' => Ok(Some(true)),
            b'"' => Ok(None),
            b if b < 0x20 => Err(ControlCharError { found: b }),
            _ => Ok(Some(false)),
        }
    }

    #[inline]
    fn recover(&mut self, _err: &ControlCharError, bytes: &[u8]) -> usize {
        debug_assert!(
            !bytes.is_empty() && bytes[0] < 0x20,
            "recover called when bytes[0] is not a control byte"
        );
        1
    }
}

impl FusedScanner for JsonScanner {}
// SAFETY: JsonScanner returns Ok(None) on empty input.
unsafe impl StreamSafeScanner for JsonScanner {}

// =============================================================================
// SWAR / Internal Acceleration Routines
// =============================================================================

#[inline(always)]
fn find_control_char(bytes: &[u8]) -> Option<usize> {
    const WORD_SIZE: usize = core::mem::size_of::<usize>();
    const MSB_MASK: usize = repeat_byte(0x80);
    const THR_MASK: usize = repeat_byte(0x20);

    #[inline(always)]
    const fn repeat_byte(b: u8) -> usize {
        (b as usize) * (usize::MAX / 255)
    }

    let mut i = 0;
    while i + WORD_SIZE <= bytes.len() {
        // SAFETY: i + WORD_SIZE <= bytes.len(), reading unaligned usize is within slice bounds.
        let word = unsafe { (bytes.as_ptr().add(i) as *const usize).read_unaligned() };
        let control_bits = (word.wrapping_sub(THR_MASK) & !word) & MSB_MASK;
        if control_bits != 0 {
            let byte_idx = if cfg!(target_endian = "little") {
                (control_bits.trailing_zeros() as usize) / 8
            } else {
                (control_bits.leading_zeros() as usize) / 8
            };
            return Some(i + byte_idx);
        }
        i += WORD_SIZE;
    }

    while i < bytes.len() {
        if bytes[i] < 0x20 {
            return Some(i);
        }
        i += 1;
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── DefaultScanner ────────────────────────────────────────────────────────

    #[test]
    fn default_scanner_empty() {
        assert_eq!(DefaultScanner.scan(&[]), Ok(None));
    }

    #[test]
    fn default_scanner_no_backslash() {
        assert_eq!(DefaultScanner.scan(b"hello"), Ok(Some(5)));
    }

    #[test]
    fn default_scanner_backslash_at_start() {
        assert_eq!(DefaultScanner.scan(b"\\n"), Ok(Some(0)));
    }

    #[test]
    fn default_scanner_backslash_in_middle() {
        assert_eq!(DefaultScanner.scan(b"abc\\n"), Ok(Some(3)));
    }

    #[test]
    fn default_scanner_byte() {
        assert_eq!(DefaultScanner.scan_byte(b'\\'), Ok(Some(true)));
        assert_eq!(DefaultScanner.scan_byte(b'a'), Ok(Some(false)));
        assert_eq!(DefaultScanner.scan_byte(b'"'), Ok(Some(false)));
    }

    // ── QuoteScanner ──────────────────────────────────────────────────────────

    #[test]
    fn quote_scanner_empty() {
        assert_eq!(QuoteScanner.scan(&[]), Ok(None));
    }

    #[test]
    fn quote_scanner_quote_at_start() {
        // Bug fix: was previously returning Some(0) which caused escape parser to run on `"`
        assert_eq!(QuoteScanner.scan(b"\"rest"), Ok(None));
    }

    #[test]
    fn quote_scanner_quote_in_middle() {
        assert_eq!(QuoteScanner.scan(b"abc\"rest"), Ok(Some(3)));
    }

    #[test]
    fn quote_scanner_backslash_before_quote() {
        assert_eq!(QuoteScanner.scan(b"a\\\""), Ok(Some(1)));
    }

    #[test]
    fn quote_scanner_no_boundary() {
        assert_eq!(QuoteScanner.scan(b"hello"), Ok(Some(5)));
    }

    #[test]
    fn quote_scanner_byte() {
        assert_eq!(QuoteScanner.scan_byte(b'\\'), Ok(Some(true)));
        assert_eq!(QuoteScanner.scan_byte(b'"'), Ok(None));
        assert_eq!(QuoteScanner.scan_byte(b'a'), Ok(Some(false)));
    }

    // ── AsciiControlForbidScanner ─────────────────────────────────────────────

    #[test]
    fn control_forbid_clean_input() {
        assert_eq!(ControlCharRejectScanner.scan(b"hello"), Ok(Some(5)));
    }

    #[test]
    fn control_forbid_control_at_start() {
        assert_eq!(
            ControlCharRejectScanner.scan(b"\x01rest"),
            Err(ControlCharError { found: 0x01 })
        );
    }

    #[test]
    fn control_forbid_control_after_literal() {
        // Should yield the literal first, then error on next call.
        assert_eq!(ControlCharRejectScanner.scan(b"abc\x01"), Ok(Some(3)));
    }

    #[test]
    fn control_forbid_backslash() {
        assert_eq!(ControlCharRejectScanner.scan(b"abc\\n"), Ok(Some(3)));
    }

    // ── JsonStringScanner ─────────────────────────────────────────────────────

    #[test]
    fn json_scanner_stops_at_quote() {
        assert_eq!(JsonScanner.scan(b"\"rest"), Ok(None));
    }

    #[test]
    fn json_scanner_quote_after_literal() {
        assert_eq!(JsonScanner.scan(b"abc\""), Ok(Some(3)));
    }

    #[test]
    fn json_scanner_control_at_start() {
        assert_eq!(
            JsonScanner.scan(b"\x09rest"),
            Err(ControlCharError { found: 0x09 })
        );
    }

    #[test]
    fn json_scanner_control_after_literal() {
        assert_eq!(JsonScanner.scan(b"abc\x09"), Ok(Some(3)));
    }

    #[test]
    fn json_scanner_clean_input() {
        assert_eq!(JsonScanner.scan(b"hello world"), Ok(Some(11)));
    }

    #[test]
    fn test_scanners_utf8_char_boundary() {
        let test_cases = [
            "hello",
            "café",
            "🦀 rust",
            "hello 🦀 world",
            "hello 🦀 world\n",
            "hello 🦀 world\"",
            "hello\\🦀world",
        ];

        for text in test_cases {
            let bytes = text.as_bytes();
            let check = |scanner: &mut dyn Scanner<Error = Infallible>, name: &str| {
                if let Ok(Some(pos)) = scanner.scan(bytes) {
                    assert!(
                        text.is_char_boundary(pos),
                        "{} returned bad boundary {} on '{}'",
                        name,
                        pos,
                        text
                    );
                }
            };

            check(&mut DefaultScanner, "DefaultScanner");
            check(&mut QuoteScanner, "QuoteScanner");

            let check_fallible = |scanner: &mut dyn Scanner<Error = ControlCharError>,
                                  name: &str| {
                if let Ok(Some(pos)) = scanner.scan(bytes) {
                    assert!(
                        text.is_char_boundary(pos),
                        "{} returned bad boundary {} on '{}'",
                        name,
                        pos,
                        text
                    );
                }
            };

            check_fallible(&mut ControlCharRejectScanner, "ControlCharRejectScanner");
            check_fallible(&mut JsonScanner, "JsonScanner");
        }
    }

    #[test]
    fn dynable() {
        struct __Unescape {
            scanner: &'static dyn Scanner<Error = Infallible>,
        }
    }
}
