//! Pluggable boundary scanners for JSON string escaping.

#[allow(unused_imports)]
use crate::escape::consts::ESCAPE_DECISION_TABLE;

// =============================================================================
// Core Traits & Markers (The Interface)
// =============================================================================

/// Trait implemented by algorithms that scan string slices for JSON escape boundaries.
///
/// Escaping is inherently infallible for any valid string slice, so scanners return `Option<usize>`
/// without error types.
///
/// # Safety and Soundness Invariants
/// Custom implementors must guarantee that if the input `text` is a valid UTF-8 string,
/// any returned non-zero offset `n` (`Some(n)`) MUST land on a valid UTF-8 character boundary
/// (i.e. `text.is_char_boundary(n)` is `true`). Violating this invariant causes downstream
/// tokenizers to split multi-byte characters, resulting in undefined behavior or panic.
pub trait Scanner {
    /// Scans `text` for the next escape boundary.
    ///
    /// Returns:
    /// - `Some(n)` — `n` literal bytes ahead before an escape character (or `text.len()` if clean).
    /// - `None` — input is empty or scanner halted.
    fn scan(&mut self, text: &str) -> Option<usize>;
}

/// A marker trait for [`Scanner`] implementations that guarantee fused behavior.
///
/// Once a `FusedScanner` returns `None` on non-empty input (or reaches EOF/terminator),
/// all subsequent calls to `scan` will consistently return `None`.
pub trait FusedScanner: Scanner {}

// /// Marker trait for [`Scanner`] implementations that preserve streaming invariants in [`EscapeStream`](crate::escape::stream::EscapeStream).
// ///
// /// # Safety
// ///
// /// Implementors must guarantee the following safety invariant:
// /// 1. **Empty Input Halting**: Whenever `text.is_empty()`, `scan(text)` MUST return `None`.
// pub unsafe trait StreamSafeScanner: Scanner {}

// =============================================================================
// Scanner Definitions
// =============================================================================

/// The default JSON escaper scanner implementation using SIMD/SWAR acceleration.
#[derive(Debug, Clone, Copy, Default)]
pub struct DefaultScanner;

/// A scanner that enforces ASCII-only output by escaping all non-ASCII bytes (`>= 0x80`).
#[derive(Debug, Clone, Copy, Default)]
pub struct AsciiOnlyScanner;

// =============================================================================
// Blanket & Pointer Implementations
// =============================================================================

impl<T: Scanner + ?Sized> Scanner for &mut T {
    #[inline(always)]
    fn scan(&mut self, text: &str) -> Option<usize> {
        T::scan(self, text)
    }
}

impl<T: FusedScanner + ?Sized> FusedScanner for &mut T {}

// =============================================================================
// DefaultScanner Implementations
// =============================================================================

impl Scanner for DefaultScanner {
    #[inline]
    fn scan(&mut self, text: &str) -> Option<usize> {
        if text.is_empty() {
            return None;
        }
        let pos = match find_escape_char(text.as_bytes()) {
            Some(p) => p,
            None => text.len(),
        };
        Some(pos)
    }
}

impl FusedScanner for DefaultScanner {}

// // SAFETY: DefaultScanner returns `None` on empty input.
// unsafe impl StreamSafeScanner for DefaultScanner {}

// =============================================================================
// AsciiOnlyScanner Implementations
// =============================================================================

impl Scanner for AsciiOnlyScanner {
    #[inline]
    fn scan(&mut self, text: &str) -> Option<usize> {
        if text.is_empty() {
            return None;
        }
        let bytes = text.as_bytes();
        let memchr_pos = memchr::memchr2(b'"', b'\\', bytes).unwrap_or(bytes.len());
        if let Some(c_pos) = find_non_ascii_or_control(&bytes[..memchr_pos]) {
            Some(c_pos)
        } else {
            Some(memchr_pos)
        }
    }
}

impl FusedScanner for AsciiOnlyScanner {}

// // SAFETY: AsciiOnlyScanner returns `None` on empty input.
// unsafe impl StreamSafeScanner for AsciiOnlyScanner {}

// =============================================================================
// SWAR / SIMD Acceleration Routines
// =============================================================================

#[inline(always)]
fn find_non_ascii_or_control(bytes: &[u8]) -> Option<usize> {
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
        let non_ascii = word & MSB_MASK;
        let control_bits = (word.wrapping_sub(THR_MASK) & !word) & MSB_MASK;
        let combined = non_ascii | control_bits;
        if combined != 0 {
            let byte_idx = if cfg!(target_endian = "little") {
                (combined.trailing_zeros() as usize) / 8
            } else {
                (combined.leading_zeros() as usize) / 8
            };
            return Some(i + byte_idx);
        }
        i += WORD_SIZE;
    }

    while i < bytes.len() {
        if bytes[i] < 0x20 || bytes[i] >= 0x80 {
            return Some(i);
        }
        i += 1;
    }

    None
}

#[doc(hidden)]
#[cfg(all(feature = "simd", nightly))]
#[inline]
#[doc(alias = "find_escape_char_simd_nightly")]
pub fn find_escape_char(bytes: &[u8]) -> Option<usize> {
    use core::simd::{Simd, prelude::SimdPartialEq, prelude::SimdPartialOrd};

    const LANES: usize = 16;
    let mut i = 0;

    while i + LANES <= bytes.len() {
        let chunk = Simd::<u8, LANES>::from_slice(&bytes[i..]);

        let space_v = Simd::splat(b' ' - 1);
        let quote_v = Simd::splat(b'"');
        let slash_v = Simd::splat(b'\\');

        let lt_space_mask = chunk.simd_le(space_v);
        let eq_quote_mask = chunk.simd_eq(quote_v);
        let eq_slash_mask = chunk.simd_eq(slash_v);

        let combined_mask = lt_space_mask | eq_quote_mask | eq_slash_mask;

        if combined_mask.any() {
            let first_match_index = combined_mask.to_bitmask().trailing_zeros() as usize;
            return Some(i + first_match_index);
        }

        i += LANES;
    }

    if i < bytes.len() {
        if let Some(pos) = bytes[i..]
            .iter()
            .position(|&b| ESCAPE_DECISION_TABLE[b as usize] != 0)
        {
            return Some(i + pos);
        }
    }

    None
}

#[doc(hidden)]
#[cfg(all(feature = "simd", not(nightly), target_arch = "x86_64"))]
#[inline]
#[doc(alias = "find_escape_char_simd_intel")]
pub fn find_escape_char(bytes: &[u8]) -> Option<usize> {
    use std::arch::x86_64::*;

    let mut i = 0;
    const LANES: usize = 16;

    #[target_feature(enable = "sse2")]
    unsafe fn find_in_chunk(bytes: &[u8], i: usize) -> Option<usize> {
        debug_assert!(
            i + LANES <= bytes.len(),
            "find_in_chunk: attempted to load past end of slice"
        );

        let chunk = unsafe { _mm_loadu_si128(bytes.as_ptr().add(i) as *const _) };

        let quote_v = _mm_set1_epi8(b'"' as i8);
        let slash_v = _mm_set1_epi8(b'\\' as i8);

        let bias = _mm_set1_epi8(0x80u8 as i8);
        let space_v = _mm_set1_epi8(b' ' as i8);

        let biased_chunk = _mm_xor_si128(chunk, bias);
        let biased_space_v = _mm_xor_si128(space_v, bias);

        let lt_space_mask = _mm_cmplt_epi8(biased_chunk, biased_space_v);

        let eq_quote_mask = _mm_cmpeq_epi8(chunk, quote_v);
        let eq_slash_mask = _mm_cmpeq_epi8(chunk, slash_v);

        let combined_mask = _mm_or_si128(lt_space_mask, _mm_or_si128(eq_quote_mask, eq_slash_mask));

        let mask = _mm_movemask_epi8(combined_mask);

        if mask != 0 {
            Some(i + mask.trailing_zeros() as usize)
        } else {
            None
        }
    }

    if cfg!(target_feature = "sse2") {
        while i + LANES <= bytes.len() {
            if let Some(result) = unsafe { find_in_chunk(bytes, i) } {
                return Some(result);
            }
            i += LANES;
        }
    }

    if i < bytes.len()
        && let Some(pos) = bytes[i..]
            .iter()
            .position(|&b| ESCAPE_DECISION_TABLE[b as usize] != 0)
    {
        return Some(i + pos);
    }

    None
}

#[doc(hidden)]
#[inline]
#[cfg(any(not(feature = "simd"), all(not(nightly), not(target_arch = "x86_64"))))]
#[doc(alias = "find_escape_char_swar")]
pub fn find_escape_char(bytes: &[u8]) -> Option<usize> {
    use core::mem::size_of;

    const WORD_SIZE: usize = size_of::<usize>();
    const THRESH: u8 = 0x20;

    const fn repeat(b: u8) -> usize {
        let mut m: usize = 0;
        let mut i = 0;
        while i < WORD_SIZE {
            m = (m << 8) | (b as usize);
            i += 1;
        }
        m
    }

    const ONE_MASK: usize = repeat(0x01);
    const MSB_MASK: usize = repeat(0x80);
    const QUOTE_MASK: usize = repeat(b'"');
    const SLASH_MASK: usize = repeat(b'\\');
    const THR_MASK: usize = repeat(THRESH);

    let mut i = 0usize;
    while i + 2 * WORD_SIZE <= bytes.len() {
        // SAFETY: i + 2 * WORD_SIZE <= bytes.len(), reading unaligned usizes is within bounds.
        let (w1, w2) = unsafe {
            (
                (bytes.as_ptr().add(i) as *const usize).read_unaligned(),
                (bytes.as_ptr().add(i + WORD_SIZE) as *const usize).read_unaligned(),
            )
        };

        let xq1 = w1 ^ QUOTE_MASK;
        let q1 = (xq1.wrapping_sub(ONE_MASK) & !xq1) & MSB_MASK;
        let xs1 = w1 ^ SLASH_MASK;
        let s1 = (xs1.wrapping_sub(ONE_MASK) & !xs1) & MSB_MASK;
        let c1 = (w1.wrapping_sub(THR_MASK) & !w1) & MSB_MASK;
        let comb1 = q1 | s1 | c1;

        let xq2 = w2 ^ QUOTE_MASK;
        let q2 = (xq2.wrapping_sub(ONE_MASK) & !xq2) & MSB_MASK;
        let xs2 = w2 ^ SLASH_MASK;
        let s2 = (xs2.wrapping_sub(ONE_MASK) & !xs2) & MSB_MASK;
        let c2 = (w2.wrapping_sub(THR_MASK) & !w2) & MSB_MASK;
        let comb2 = q2 | s2 | c2;

        if (comb1 | comb2) != 0 {
            if comb1 != 0 {
                let byte_index = if cfg!(target_endian = "little") {
                    (comb1.trailing_zeros() as usize) / 8
                } else {
                    (comb1.leading_zeros() as usize) / 8
                };
                return Some(i + byte_index);
            } else {
                let byte_index = if cfg!(target_endian = "little") {
                    (comb2.trailing_zeros() as usize) / 8
                } else {
                    (comb2.leading_zeros() as usize) / 8
                };
                return Some(i + WORD_SIZE + byte_index);
            }
        }

        i += 2 * WORD_SIZE;
    }

    while i + WORD_SIZE <= bytes.len() {
        // SAFETY: i + WORD_SIZE <= bytes.len(), reading unaligned usize is within bounds.
        let word = unsafe { (bytes.as_ptr().add(i) as *const usize).read_unaligned() };

        let xq = word ^ QUOTE_MASK;
        let quote_bits = (xq.wrapping_sub(ONE_MASK) & !xq) & MSB_MASK;

        let xs = word ^ SLASH_MASK;
        let slash_bits = (xs.wrapping_sub(ONE_MASK) & !xs) & MSB_MASK;

        let control_bits = (word.wrapping_sub(THR_MASK) & !word) & MSB_MASK;

        let combined = quote_bits | slash_bits | control_bits;

        if combined != 0 {
            let byte_index = if cfg!(target_endian = "little") {
                (combined.trailing_zeros() as usize) / 8
            } else {
                (combined.leading_zeros() as usize) / 8
            };
            return Some(i + byte_index);
        }

        i += WORD_SIZE;
    }

    if i < bytes.len()
        && let Some(pos) = bytes[i..]
            .iter()
            .position(|&b| ESCAPE_DECISION_TABLE[b as usize] != 0)
    {
        {
            return Some(i + pos);
        }
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_default_scanner_empty() {
        assert_eq!(DefaultScanner.scan(""), None);
    }

    #[test]
    fn test_default_scanner_clean_short_and_long() {
        assert_eq!(DefaultScanner.scan("a"), Some(1));
        assert_eq!(DefaultScanner.scan("hello world"), Some(11));
        let long_clean = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!@#$%^&*()_+-=[]{}|;:,.<>?";
        assert_eq!(DefaultScanner.scan(long_clean), Some(long_clean.len()));
    }

    #[test]
    fn test_default_scanner_quote() {
        assert_eq!(DefaultScanner.scan("\""), Some(0));
        assert_eq!(DefaultScanner.scan("hello\"world"), Some(5));
        assert_eq!(DefaultScanner.scan("hello world\""), Some(11));
    }

    #[test]
    fn test_default_scanner_backslash() {
        assert_eq!(DefaultScanner.scan("\\"), Some(0));
        assert_eq!(DefaultScanner.scan("hello\\world"), Some(5));
        assert_eq!(DefaultScanner.scan("hello world\\"), Some(11));
    }

    #[test]
    fn test_default_scanner_control_characters() {
        for b in 0..=0x1Fu8 {
            let buf = [
                b'p', b'r', b'e', b'f', b'i', b'x', b, b's', b'u', b'f', b'f', b'i', b'x',
            ];
            let s = core::str::from_utf8(&buf).unwrap();
            assert_eq!(DefaultScanner.scan(s), Some(6), "Failed on byte {:#04x}", b);
        }
    }

    #[test]
    fn test_default_scanner_unaligned_offsets() {
        let text = "0123456789abcdef0123456789abcdef\"";
        for offset in 0..text.len() {
            let sub = &text[offset..];
            let expected = sub.find('"').unwrap();
            assert_eq!(DefaultScanner.scan(sub), Some(expected));
        }
    }

    #[test]
    fn test_ascii_only_scanner_empty() {
        assert_eq!(AsciiOnlyScanner.scan(""), None);
    }

    #[test]
    fn test_ascii_only_scanner_clean() {
        assert_eq!(AsciiOnlyScanner.scan("hello world"), Some(11));
    }

    #[test]
    fn test_ascii_only_scanner_non_ascii() {
        assert_eq!(AsciiOnlyScanner.scan("café"), Some(3));
        assert_eq!(AsciiOnlyScanner.scan("🦀 rust"), Some(0));
        assert_eq!(AsciiOnlyScanner.scan("hello 🦀 world"), Some(6));
    }

    #[test]
    fn test_ascii_only_scanner_escapes_and_controls() {
        assert_eq!(AsciiOnlyScanner.scan("hello\"world"), Some(5));
        assert_eq!(AsciiOnlyScanner.scan("hello\\world"), Some(5));
        assert_eq!(AsciiOnlyScanner.scan("hello\nworld"), Some(5));
    }

    #[test]
    fn test_find_escape_char_exact_matches() {
        let buf = b"0123456701234567\n0123456701234567";
        assert_eq!(find_escape_char(buf), Some(16));
        let buf2 = b"01234567012345670123456701234567\"";
        assert_eq!(find_escape_char(buf2), Some(32));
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
            if let Some(pos) = DefaultScanner.scan(text) {
                assert!(
                    text.is_char_boundary(pos),
                    "DefaultScanner returned bad boundary {} on '{}'",
                    pos,
                    text
                );
            }
            if let Some(pos) = AsciiOnlyScanner.scan(text) {
                assert!(
                    text.is_char_boundary(pos),
                    "AsciiOnlyScanner returned bad boundary {} on '{}'",
                    pos,
                    text
                );
            }
        }
    }
}
