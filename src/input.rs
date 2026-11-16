//! Unified input trait for zero-copy JSON escaping and unescaping.
//!
//! This module provides the [`Input`] trait, which abstracts over borrowed and owned
//! string and byte containers (`&str`, `&[u8]`, `Cow`, `bytestring::ByteString`,
//! `bytes::Bytes`, etc.) to provide zero-copy boundary scanning and subslice slicing.

use crate::utils::utf8::Utf8Lossy;
#[cfg(feature = "alloc")]
use alloc::{borrow::Cow, borrow::ToOwned, string::String, vec::Vec};
use core::ops::Range;
use sealed::sealed;

pub trait ByteChunk: Input<Slice = Self, View = Self::V> {
    type V: AsRef<[u8]>;
}

impl<I: Input<Slice = I>> ByteChunk for I
where
    I::View: AsRef<[u8]>,
{
    type V = I::View;
}

/// A contiguous JSON string or byte input for escaping or unescaping.
///
/// Implementors represent borrowed or owned data slices that can be scanned for
/// escape boundaries and sliced without unnecessary allocation.
#[sealed]
pub trait Input {
    /// The view type for boundary scanning and remnant slicing (e.g. `&str` for strings, `&[u8]` for bytes).
    type View: Copy;

    /// The slice type produced when slicing chunks from this input (e.g., `&str` for `&str`, `&[u8]` for `&[u8]`, `ByteString` for `&ByteString`).
    type Slice;

    /// Returns the remnant view from `cursor` to the end of the input.
    fn remnant(&self, cursor: usize) -> Self::View;

    /// Returns the total input length in bytes.
    fn total_bytes(&self) -> usize;

    /// Returns the view of the entire input.
    #[inline]
    fn as_view(&self) -> Self::View {
        self.remnant(0)
    }

    /// Returns the slice for `range` without performing bounds checks.
    ///
    /// # Safety
    ///
    /// The caller must ensure that `range.start <= range.end <= self.total_bytes()` and that
    /// `range` starts and ends on valid UTF-8 character boundaries (for string-based inputs).
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice;

    /// Returns the slice from `from` to the end of the input.
    #[inline]
    fn slice_off(&self, from: usize) -> Self::Slice {
        self.slice(from..self.total_bytes())
    }

    /// Returns the slice for `range` with bounds checking.
    #[inline]
    fn slice(&self, range: Range<usize>) -> Self::Slice {
        assert!(
            range.start <= range.end,
            "slice range start ({}) cannot exceed end ({})",
            range.start,
            range.end
        );
        assert!(
            range.end <= self.total_bytes(),
            "slice range end ({}) exceeds total input length ({})",
            range.end,
            self.total_bytes()
        );
        // SAFETY: `range` was checked against `self.total_bytes()`.
        unsafe { self.slice_unchecked(range) }
    }

    /// Wraps this input in a lossy UTF-8 decoder.
    #[inline]
    fn lossy(self) -> Utf8Lossy<Self>
    where
        Self: Sized,
    {
        Utf8Lossy(self)
    }
}

#[sealed]
impl<'a> Input for &'a str {
    type View = &'a str;
    type Slice = &'a str;

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()` and on char boundaries.
        unsafe { self.get_unchecked(cursor..) }
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        *self
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds and on char boundaries.
        unsafe { (*self).get_unchecked(range) }
    }
}

#[sealed]
impl<'a> Input for &'a [u8] {
    type View = &'a [u8];
    type Slice = &'a [u8];

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()`.
        unsafe { self.get_unchecked(cursor..) }
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        *self
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds.
        unsafe { (*self).get_unchecked(range) }
    }
}

#[sealed]
impl<'a, const N: usize> Input for &'a [u8; N] {
    type View = &'a [u8];
    type Slice = &'a [u8];

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()`.
        unsafe { self.as_slice().get_unchecked(cursor..) }
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        N
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        self.as_slice()
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds.
        unsafe { self.as_slice().get_unchecked(range) }
    }
}

#[cfg(feature = "alloc")]
#[sealed]
impl<'a> Input for &'a String {
    type View = &'a str;
    type Slice = &'a str;

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()` and on char boundaries.
        unsafe { self.as_str().get_unchecked(cursor..) }
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        self.as_str()
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds and on char boundaries.
        unsafe { (*self).get_unchecked(range) }
    }
}

#[cfg(feature = "alloc")]
#[sealed]
impl<'a> Input for &'a Vec<u8> {
    type View = &'a [u8];
    type Slice = &'a [u8];

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()`.
        unsafe { self.as_slice().get_unchecked(cursor..) }
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        self.as_slice()
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds.
        unsafe { (*self).as_slice().get_unchecked(range) }
    }
}

#[cfg(feature = "alloc")]
#[sealed]
impl<'a> Input for &'a Cow<'a, str> {
    type View = &'a str;
    type Slice = Cow<'a, str>;

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()` and on char boundaries.
        unsafe { self.as_view().get_unchecked(cursor..) }
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.as_view().len()
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        match *self {
            Cow::Borrowed(text) => text,
            Cow::Owned(text) => text.as_str(),
        }
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds and on char boundaries.
        unsafe {
            match *self {
                Cow::Borrowed(text) => Cow::Borrowed((*text).get_unchecked(range)),
                Cow::Owned(text) => Cow::Owned(text.get_unchecked(range).to_owned()),
            }
        }
    }
}

#[cfg(feature = "alloc")]
#[sealed]
impl<'a> Input for &'a Cow<'a, [u8]> {
    type View = &'a [u8];
    type Slice = Cow<'a, [u8]>;

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()`.
        unsafe { self.as_view().get_unchecked(cursor..) }
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.as_view().len()
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        match *self {
            Cow::Borrowed(bytes) => bytes,
            Cow::Owned(bytes) => bytes.as_slice(),
        }
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds.
        unsafe {
            match *self {
                Cow::Borrowed(bytes) => Cow::Borrowed((*bytes).get_unchecked(range)),
                Cow::Owned(bytes) => Cow::Owned(bytes.get_unchecked(range).to_vec()),
            }
        }
    }
}

#[cfg(feature = "bytestring")]
#[sealed]
impl<'a> Input for &'a bytestring::ByteString {
    type View = &'a str;
    type Slice = bytestring::ByteString;

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        (*self).as_ref()
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()` and on char boundaries.
        unsafe { self.as_view().get_unchecked(cursor..) }
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is on UTF-8 char boundaries and within bounds.
        (*self).slice_ref(unsafe { self.as_view().get_unchecked(range) })
    }
}

#[cfg(feature = "bytes")]
#[sealed]
impl<'a> Input for &'a bytes::Bytes {
    type View = &'a [u8];
    type Slice = bytes::Bytes;

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        (*self).as_ref()
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.len()
    }

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        // SAFETY: `cursor` is bounded by `self.total_bytes()`.
        unsafe { self.as_view().get_unchecked(cursor..) }
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` is within bounds.
        (*self).slice(range)
    }
}

#[sealed]
impl<T: Input> Input for Utf8Lossy<T> {
    type View = Utf8Lossy<T::View>;
    type Slice = Utf8Lossy<T::Slice>;

    #[inline(always)]
    fn remnant(&self, cursor: usize) -> Self::View {
        Utf8Lossy(self.0.remnant(cursor))
    }

    #[inline(always)]
    fn total_bytes(&self) -> usize {
        self.0.total_bytes()
    }

    #[inline(always)]
    fn as_view(&self) -> Self::View {
        Utf8Lossy(self.0.as_view())
    }

    #[inline(always)]
    unsafe fn slice_unchecked(&self, range: Range<usize>) -> Self::Slice {
        // SAFETY: Caller guarantees `range` satisfies slice_unchecked requirements for inner `T`.
        unsafe { Utf8Lossy(self.0.slice_unchecked(range)) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(feature = "alloc")]
    use alloc::string::ToString;

    #[test]
    fn test_str_input() {
        let input = "hello world";
        assert_eq!(Input::total_bytes(&input), 11);
        assert_eq!(Input::as_view(&input), "hello world");
        // SAFETY: 0..5 is within bounds and on char boundaries.
        assert_eq!(unsafe { Input::slice_unchecked(&input, 0..5) }, "hello");
        assert_eq!(Input::slice(&input, 6..11), "world");
        assert_eq!(Input::slice_off(&input, 6), "world");
        assert_eq!(Input::remnant(&input, 6), "world");
    }

    #[test]
    fn test_bytes_input() {
        let input: &[u8] = b"hello world";
        assert_eq!(Input::total_bytes(&input), 11);
        assert_eq!(Input::as_view(&input), b"hello world");
        // SAFETY: 0..5 is within bounds.
        assert_eq!(unsafe { Input::slice_unchecked(&input, 0..5) }, b"hello");
        assert_eq!(Input::slice(&input, 6..11), b"world");
        assert_eq!(Input::slice_off(&input, 6), b"world");
        assert_eq!(Input::remnant(&input, 6), b"world");
    }

    #[test]
    fn test_byte_array_input() {
        let input: &[u8; 11] = b"hello world";
        assert_eq!(Input::total_bytes(&input), 11);
        assert_eq!(Input::as_view(&input), b"hello world");
        // SAFETY: 0..5 is within bounds.
        assert_eq!(unsafe { Input::slice_unchecked(&input, 0..5) }, b"hello");
        assert_eq!(Input::slice(&input, 6..11), b"world");
        assert_eq!(Input::slice_off(&input, 6), b"world");
        assert_eq!(Input::remnant(&input, 6), b"world");
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_string_input() {
        let input = "hello world".to_string();
        assert_eq!(Input::total_bytes(&&input), 11);
        assert_eq!(Input::as_view(&&input), "hello world");
        assert_eq!(Input::slice(&&input, 0..5), "hello");
        assert_eq!(Input::slice_off(&&input, 6), "world");
        assert_eq!(Input::remnant(&&input, 6), "world");
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_vec_bytes_input() {
        let input = b"hello world".to_vec();
        assert_eq!(Input::total_bytes(&&input), 11);
        assert_eq!(Input::as_view(&&input), b"hello world");
        assert_eq!(Input::slice(&&input, 0..5), b"hello");
        assert_eq!(Input::slice_off(&&input, 6), b"world");
        assert_eq!(Input::remnant(&&input, 6), b"world");
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_cow_str_borrowed_and_owned() {
        let borrowed = Cow::Borrowed("hello world");
        assert_eq!(Input::total_bytes(&&borrowed), 11);
        assert_eq!(Input::as_view(&&borrowed), "hello world");
        let s_borrowed = Input::slice(&&borrowed, 0..5);
        assert_eq!(s_borrowed, Cow::Borrowed("hello"));
        assert!(matches!(s_borrowed, Cow::Borrowed(_)));

        let owned: Cow<'_, str> = Cow::Owned("hello world".to_string());
        assert_eq!(Input::total_bytes(&&owned), 11);
        assert_eq!(Input::as_view(&&owned), "hello world");
        let s_owned = Input::slice(&&owned, 0..5);
        assert_eq!(s_owned, Cow::Borrowed("hello"));
        assert!(matches!(s_owned, Cow::Owned(_)));
    }

    #[cfg(feature = "alloc")]
    #[test]
    fn test_cow_bytes_borrowed_and_owned() {
        let borrowed: Cow<'_, [u8]> = Cow::Borrowed(b"hello world");
        assert_eq!(Input::total_bytes(&&borrowed), 11);
        assert_eq!(Input::as_view(&&borrowed), b"hello world");
        let s_borrowed = Input::slice(&&borrowed, 0..5);
        assert_eq!(s_borrowed, Cow::Borrowed(b"hello".as_slice()));
        assert!(matches!(s_borrowed, Cow::Borrowed(_)));

        let owned: Cow<'_, [u8]> = Cow::Owned(b"hello world".to_vec());
        assert_eq!(Input::total_bytes(&&owned), 11);
        assert_eq!(Input::as_view(&&owned), b"hello world");
        let s_owned = Input::slice(&&owned, 0..5);
        assert_eq!(s_owned, Cow::Borrowed(b"hello".as_slice()));
        assert!(matches!(s_owned, Cow::Owned(_)));
    }

    #[cfg(feature = "bytestring")]
    #[test]
    fn test_bytestring_input() {
        let input = bytestring::ByteString::from_static("hello world");
        assert_eq!(Input::total_bytes(&&input), 11);
        assert_eq!(Input::as_view(&&input), "hello world");
        let slice: bytestring::ByteString = Input::slice(&&input, 0..5);
        assert_eq!(&*slice, "hello");
        assert_eq!(Input::remnant(&&input, 6), "world");
    }

    #[cfg(feature = "bytes")]
    #[test]
    fn test_bytes_input_feature() {
        let input = bytes::Bytes::from_static(b"hello world");
        assert_eq!(Input::total_bytes(&&input), 11);
        assert_eq!(Input::as_view(&&input), b"hello world");
        let slice: bytes::Bytes = Input::slice(&&input, 0..5);
        assert_eq!(slice.as_ref(), b"hello");
        assert_eq!(Input::remnant(&&input, 6), b"world");
    }

    #[test]
    fn test_lossy_wrapper() {
        let input = "hello world";
        let lossy = input.lossy();
        assert_eq!(lossy.total_bytes(), 11);
        assert_eq!(lossy.as_view().0, "hello world");
        assert_eq!(lossy.remnant(6).0, "world");
        assert_eq!(lossy.slice(0..5).0, "hello");
    }

    #[test]
    #[should_panic(expected = "slice range start (7) cannot exceed end (5)")]
    #[allow(clippy::reversed_empty_ranges)]
    fn test_slice_start_greater_than_end_panics() {
        let input = "hello world";
        let _ = Input::slice(&input, 7..5);
    }

    #[test]
    #[should_panic(expected = "slice range end (20) exceeds total input length (11)")]
    fn test_slice_end_out_of_bounds_panics() {
        let input = "hello world";
        let _ = Input::slice(&input, 0..20);
    }
}
