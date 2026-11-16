//! Shared UTF-8 utility functions used by both the escape and unescape layers.

use core::fmt;

#[cfg(feature = "std")]
use crate::error::invalid_data_io;
#[cfg(feature = "alloc")]
use alloc::borrow::Cow;
#[cfg(feature = "alloc")]
use alloc::{string::String, vec::Vec};
use core::convert::Infallible;
use core::ops::Range;
use core::str::Utf8Error;
use sealed::sealed;

/// A transparent wrapper to force lossy UTF-8 conversion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(transparent)]
pub struct Utf8Lossy<B>(pub B);

impl<B: AsRef<[u8]>> AsRef<[u8]> for Utf8Lossy<B> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<B: AsRef<[u8]>> fmt::Display for Utf8Lossy<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        display_bytes_utf8(self.0.as_ref(), f)
    }
}

#[cfg(feature = "alloc")]
impl<'a, B: Into<Cow<'a, [u8]>>> From<Utf8Lossy<B>> for Cow<'a, str> {
    fn from(val: Utf8Lossy<B>) -> Self {
        decode_utf8_lossy(val.0.into())
    }
}

#[cfg(feature = "alloc")]
impl<B: AsRef<[u8]>> Extend<Utf8Lossy<B>> for String {
    fn extend<T: IntoIterator<Item = Utf8Lossy<B>>>(&mut self, iter: T) {
        iter.into_iter()
            .for_each(|u| display_bytes_utf8(u.0.as_ref(), self).unwrap())
    }
}

#[sealed]
pub trait TryAsStr {
    type Error;

    /// Borrows the underlying data as a string slice.
    fn try_as_str(&self) -> Result<&str, Self::Error>;
}

#[sealed]
impl<'a> TryAsStr for &'a str {
    type Error = Infallible;

    #[inline]
    fn try_as_str(&self) -> Result<&'a str, Infallible> {
        Ok(self)
    }
}

// since we can't cover all
#[allow(dead_code)]
pub struct AsRefStrTryAsStr<S>(pub S);

#[allow(dead_code)]
pub struct AsRefBytesTryAsAstr<B>(pub B);

#[sealed]
impl<'a> TryAsStr for &'a [u8] {
    type Error = Utf8Error;

    #[inline]
    fn try_as_str(&self) -> Result<&'a str, Utf8Error> {
        core::str::from_utf8(self)
    }
}

#[sealed]
impl<S: AsRef<str>> TryAsStr for AsRefStrTryAsStr<S> {
    type Error = Infallible;

    #[inline]
    fn try_as_str(&self) -> Result<&str, Self::Error> {
        Ok(self.0.as_ref())
    }
}

#[sealed]
impl<B: AsRef<[u8]>> TryAsStr for AsRefBytesTryAsAstr<B> {
    type Error = Utf8Error;

    fn try_as_str(&self) -> Result<&str, Self::Error> {
        core::str::from_utf8(self.0.as_ref())
    }
}

#[inline]
pub(crate) fn unquote_range(bytes: &[u8]) -> Range<usize> {
    if bytes.len() >= 2 && bytes[0] == b'\"' && bytes[bytes.len() - 1] == b'\"' {
        1..bytes.len() - 1
    } else {
        0..bytes.len()
    }
}

/// Returns the single-byte `b` as a static `&[u8]` slice.
///
/// Used to avoid heap allocation when returning a `Cow::Borrowed` for a single byte.
#[inline]
pub(crate) fn byte_as_static_slice(b: u8) -> &'static [u8] {
    const TABLE: [[u8; 1]; 256] = {
        let mut t = [[0u8]; 256];
        let mut i = 0usize;
        while i < 256 {
            t[i] = [i as u8];
            i += 1;
        }
        t
    };
    &TABLE[b as usize]
}

/// Writes `bytes` to `f` as UTF-8 text.
///
/// - If `lossy` is `true`, invalid byte sequences are replaced with U+FFFD.
/// - If `lossy` is `false`, returns [`Err(fmt::Error)`](fmt::Error) on the
///   first invalid byte sequence, signalling that the source is not valid UTF-8.
pub(crate) fn display_bytes_utf8(bytes: &[u8], f: &mut impl fmt::Write) -> fmt::Result {
    for chunk in bytes.utf8_chunks() {
        f.write_str(chunk.valid())?;
        if !chunk.invalid().is_empty() {
            f.write_char(char::REPLACEMENT_CHARACTER)?
        }
    }
    Ok(())
}

/// Converts `Cow<'_, [u8]>` to `Cow<'_, str>` with lossy UTF-8 decoding.
///
/// When the input is an owned `Vec<u8>` that happens to be valid UTF-8 this
/// function avoids a redundant copy by reusing the allocation.
#[cfg(feature = "alloc")]
#[inline]
pub(crate) fn decode_utf8_lossy(input: Cow<'_, [u8]>) -> Cow<'_, str> {
    match input {
        Cow::Borrowed(bytes) => String::from_utf8_lossy(bytes),
        Cow::Owned(bytes) => {
            match String::from_utf8_lossy(bytes.as_ref()) {
                Cow::Borrowed(_) => {
                    // SAFETY: `from_utf8_lossy` returned `Borrowed`, which means every
                    // byte in `bytes` was valid UTF-8 (no substitution was needed).
                    // Reusing the allocation is therefore sound.
                    Cow::Owned(unsafe { String::from_utf8_unchecked(bytes) })
                }
                Cow::Owned(s) => Cow::Owned(s),
            }
        }
    }
}

/// A 6-byte stack buffer for storing and incrementally streaming a UTF-8 encoded `char`.
#[derive(Copy, Clone, Debug)]
pub(crate) struct UnicodeScratch {
    buffer: [u8; 4],
    len: u8,
    cursor: u8,
}

impl UnicodeScratch {
    #[inline]
    pub const fn empty() -> Self {
        Self {
            buffer: [0; 4],
            len: 0,
            cursor: 0,
        }
    }

    /// Encodes a `char` into the scratch buffer, resetting the read cursor.
    #[allow(dead_code)]
    #[inline]
    pub fn refill(&mut self, ch: char) {
        debug_assert!(
            self.is_exhausted(),
            "overwriting unexhausted scratch buffer"
        );
        self.overwrite(ch)
    }

    #[allow(dead_code)]
    #[inline]
    pub fn overwrite(&mut self, ch: char) {
        let str_ref = ch.encode_utf8(&mut self.buffer);
        self.len = str_ref.len() as u8;
        self.cursor = 0;
    }

    #[inline]
    pub fn refill_bytes(&mut self, bytes: &[u8]) {
        debug_assert!(
            self.is_exhausted(),
            "overwriting unexhausted scratch buffer"
        );
        self.overwrite_bytes(bytes)
    }

    #[inline]
    pub fn overwrite_bytes(&mut self, bytes: &[u8]) {
        debug_assert!(bytes.len() <= self.buffer.len());
        debug_assert!(core::str::from_utf8(bytes).is_ok_and(|s| s.chars().count() == 1));

        self.buffer[..bytes.len()].copy_from_slice(bytes);
        self.len = bytes.len() as u8;
        self.cursor = 0;
    }

    #[inline]
    pub const fn is_exhausted(&self) -> bool {
        debug_assert!(self.cursor <= self.len, "cursor overrun: pos > len");
        self.cursor == self.len
    }

    /// Returns the number of unconsumed bytes remaining in the buffer.
    #[inline]
    pub const fn remaining(&self) -> usize {
        debug_assert!(self.cursor <= self.len, "cursor overrun: pos > len");
        (self.len - self.cursor) as usize
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        debug_assert!(self.cursor <= self.len, "cursor overrun: pos > len");
        debug_assert!(self.len <= 4, "buffer corrupt: len > 4");

        let start = self.cursor as usize;
        let end = self.len as usize;

        // Direct slice guarantees pointer provenance back to `self.buf`
        &self.buffer[start..end]
    }

    /// Consumes and returns all remaining unread bytes as a slice,
    /// advancing the cursor to the end, and preserving strict
    /// pointer provenance to `self.buf`.
    #[allow(dead_code)]
    #[inline]
    pub fn take_remaining_bytes(&mut self) -> &[u8] {
        debug_assert!(self.cursor <= self.len, "cursor overrun: pos > len");
        debug_assert!(self.len <= 4, "buffer corrupt: len > 4");

        let start = self.cursor as usize;
        let end = self.len as usize;

        // Advance cursor immediately
        self.cursor = self.len;

        // Direct slice guarantees pointer provenance back to `self.buf`
        &self.buffer[start..end]
    }

    #[allow(dead_code)]
    #[inline]
    pub fn try_take_remaining_str(&mut self) -> Result<&str, Utf8Error> {
        match self.take_remaining_str() {
            Ok(s) => Ok(s),
            // SAFETY: b contains invalid partial UTF-8 bytes, so from_utf8(b) is guaranteed to return Err.
            Err(b) => unsafe {
                // Partial continuation bytes remaining in scratch is invalid UTF-8
                Err(core::str::from_utf8(b).unwrap_err_unchecked())
            },
        }
    }

    /// Consumes and returns all remaining unread bytes as a valid UTF-8 `&str` if unconsumed,
    /// or as a raw byte slice if mid-stream/partially read, preserving pointer provenance.
    #[allow(dead_code)]
    #[inline]
    pub fn take_remaining_str(&mut self) -> Result<&str, &[u8]> {
        if self.cursor == 0 {
            // Entire char buffer is unconsumed -> Guaranteed valid UTF-8
            let bytes = self.take_remaining_bytes();
            // SAFETY: `buf[0..len]` was populated directly by `char::encode_utf8`.
            Ok(unsafe { core::str::from_utf8_unchecked(bytes) })
        } else {
            // Partial byte stream remaining -> delegate to byte formatter
            Err(self.take_remaining_bytes())
        }
    }

    #[inline(always)]
    pub(crate) fn read_(&mut self, buf: &mut [u8]) -> usize {
        if self.is_exhausted() || buf.is_empty() {
            return 0;
        }

        let available = &self.buffer[self.cursor as usize..self.len as usize];
        let copy_amt = available.len().min(buf.len());

        buf[..copy_amt].copy_from_slice(&available[..copy_amt]);
        self.cursor += copy_amt as u8;

        copy_amt
    }

    #[allow(dead_code)]
    #[cfg(feature = "alloc")]
    #[inline(always)]
    pub(crate) fn read_to_end_(&mut self, buf: &mut Vec<u8>) -> usize {
        let remaining_bytes = self.take_remaining_bytes();
        buf.extend_from_slice(remaining_bytes);
        remaining_bytes.len()
    }

    #[allow(dead_code)]
    #[cfg(feature = "alloc")]
    #[inline(always)]
    pub(crate) fn read_to_string_(&mut self, buf: &mut String) -> Result<usize, Utf8Error> {
        let remaining_bytes = self.try_take_remaining_str()?;
        buf.push_str(remaining_bytes);
        Ok(remaining_bytes.len())
    }
}

impl PartialEq for UnicodeScratch {
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl Iterator for UnicodeScratch {
    type Item = u8;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.cursor < self.len {
            let b = self.buffer[self.cursor as usize];
            self.cursor += 1;
            Some(b)
        } else {
            None
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.remaining();
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for UnicodeScratch {}

#[cfg(feature = "std")]
impl std::io::Read for UnicodeScratch {
    #[inline]
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        Ok(self.read_(buf))
    }

    #[inline]
    fn read_to_end(&mut self, buf: &mut Vec<u8>) -> std::io::Result<usize> {
        Ok(self.read_to_end_(buf))
    }

    #[inline]
    fn read_to_string(&mut self, buf: &mut String) -> std::io::Result<usize> {
        self.read_to_string_(buf).map_err(invalid_data_io)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_byte_table() {
        assert_eq!(byte_as_static_slice(0), &[0]);
        assert_eq!(byte_as_static_slice(5), &[5]);
        assert_eq!(byte_as_static_slice(255), &[255]);
    }
}
