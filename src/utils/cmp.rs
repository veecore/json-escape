// Comparison utilities for checking equality of unescaped bytes against slices.

use crate::shortcircuit_iter;

pub(crate) fn byte_result_eq_try_iter<I, IOk, IErr, B, BErr>(
    a: &I,
    result: &Result<B, BErr>,
) -> bool
where
    I: PartialEq<B> + Iterator<Item = Result<IOk, IErr>> + Clone,
    IErr: PartialEq<BErr>,
{
    match result {
        Ok(expected_bytes) => <I as PartialEq<B>>::eq(a, expected_bytes),
        Err(expected_error) => {
            for result in a.clone() {
                if let Err(actual_error) = result {
                    // The iterator's first error is its final outcome.
                    // It must match the expected error exactly.
                    return actual_error == *expected_error;
                }
            }
            // `unescape` completed successfully, but an error was expected.
            false
        }
    }
}

pub(crate) fn try_iter_eq_bytes<'a, I, B, Ok, Err>(a: I, bytes: B) -> bool
where
    I: Iterator<Item = Result<Ok, Err>>,
    Ok: AsRef<[u8]> + 'a,
    B: AsRef<[u8]>,
{
    shortcircuit_iter!(a_error, a);
    if !iter_eq_bytes(&mut a, bytes) {
        false
    } else {
        a.for_each(|_| {});
        a_error.is_none()
    }
}

pub(crate) fn iter_eq_bytes<I, Ok, B>(a: I, bytes: B) -> bool
where
    I: Iterator<Item = Ok>,
    Ok: AsRef<[u8]>,
    B: AsRef<[u8]>,
{
    let mut other = bytes.as_ref();
    for chunk in a {
        let chunk = chunk.as_ref();
        if !other.starts_with(chunk) {
            return false;
        }
        other = &other[chunk.len()..];
    }
    // We completely searched it
    other.is_empty()
}

pub(crate) fn try_iters_eq_slow<I1, I2, Ok1, Ok2, E1, E2>(a: I1, b: I2) -> bool
where
    I1: Iterator<Item = Result<Ok1, E1>>,
    I2: Iterator<Item = Result<Ok2, E2>>,
    Ok1: AsRef<[u8]>,
    Ok2: AsRef<[u8]>,
    E1: PartialEq<E2>,
{
    shortcircuit_iter!(a_error, a);
    shortcircuit_iter!(b_error, b);

    let streams_match = chunks_eq(&mut a, &mut b);

    // Drain the iterators to ensure the error state is captured.
    a.for_each(|_| {});
    b.for_each(|_| {});

    match (a_error, b_error) {
        // Both errored: equality depends only on the errors being the same.
        (Some(a_err), Some(b_err)) => a_err == b_err,
        // Both succeeded: equality depends on the byte streams having been identical.
        (None, None) => streams_match,
        // One errored and the other didn't: they are not equal.
        _ => false,
    }
}

/// Compares two chunk iterators for byte-equality without materializing either.
///
/// Both iterators must yield items that implement `AsRef<[u8]>`. The comparison
/// is position-based: it does not require chunk boundaries to align.
///
/// # Examples
/// ```ignore
/// assert!(chunks_eq(["ab", "c"].iter(), ["a", "bc"].iter()));
/// ```
#[inline]
pub(crate) fn chunks_eq<'a, 'b, I1, I2, A, B>(mut a: I1, mut b: I2) -> bool
where
    I1: Iterator<Item = A>,
    I2: Iterator<Item = B>,
    A: AsRef<[u8]> + 'a,
    B: AsRef<[u8]> + 'b,
{
    let mut a_chunk: Option<A> = None;
    let mut b_chunk: Option<B> = None;
    let mut a_pos = 0usize;
    let mut b_pos = 0usize;

    loop {
        // Refill a_chunk when the current one is exhausted.
        while a_chunk.as_ref().is_none_or(|c| a_pos >= c.as_ref().len()) {
            match a.next() {
                Some(chunk) => {
                    a_chunk = Some(chunk);
                    a_pos = 0;
                }
                None => {
                    // `a` is done. `b` must also be fully consumed.
                    let b_rem = b_chunk
                        .as_ref()
                        .map_or(0, |c| c.as_ref().len().saturating_sub(b_pos));
                    return b_rem == 0 && b.next().is_none();
                }
            }
        }

        // Refill b_chunk when the current one is exhausted.
        while b_chunk.as_ref().is_none_or(|c| b_pos >= c.as_ref().len()) {
            match b.next() {
                Some(chunk) => {
                    b_chunk = Some(chunk);
                    b_pos = 0;
                }
                None => return false, // `b` is done but `a` still has bytes.
            }
        }

        let a_bytes = a_chunk.as_ref().unwrap().as_ref();
        let b_bytes = b_chunk.as_ref().unwrap().as_ref();
        let n = (a_bytes.len() - a_pos).min(b_bytes.len() - b_pos);
        if a_bytes[a_pos..a_pos + n] != b_bytes[b_pos..b_pos + n] {
            return false;
        }
        a_pos += n;
        b_pos += n;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{vec, vec::Vec};

    // ===================== Chunk_Eq ===================== //

    #[test]
    fn test_empty_iterators_are_equal() {
        let a: Vec<&[u8]> = vec![];
        let b: Vec<&[u8]> = vec![];
        assert!(chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_empty_vs_non_empty() {
        let a: Vec<&[u8]> = vec![];
        let b = vec![&[1, 2, 3]];
        assert!(!chunks_eq(a.into_iter(), b.into_iter()));

        // And the other way around
        let a = vec![&[1, 2, 3]];
        let b: Vec<&[u8]> = vec![];
        assert!(!chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_single_identical_chunks() {
        let a = vec!["hello world"];
        let b = vec!["hello world"];
        assert!(chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_different_chunk_boundaries_str() {
        let a = vec!["he", "llo", " ", "world"];
        let b = vec!["hello ", "wo", "rld"];
        assert!(chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_different_chunk_boundaries_bytes() {
        let a = vec![&[1, 2], &[3, 4, 5][..]];
        let b = vec![&[1, 2, 3], &[4, 5][..]];
        assert!(chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_one_long_vs_many_short() {
        let a = vec!["a-long-single-chunk"];
        let b = vec!["a", "-", "long", "-", "single", "-", "chunk"];
        assert!(chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_unequal_content_same_length() {
        let a = vec!["hello"];
        let b = vec!["hallo"];
        assert!(!chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_unequal_at_chunk_boundary() {
        let a = vec!["ab", "c"]; // "abc"
        let b = vec!["ab", "d"]; // "abd"
        assert!(!chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_one_is_prefix_of_other() {
        let a = vec!["user", "name"]; // "username"
        let b = vec!["user", "name", "123"]; // "username123"
        assert!(!chunks_eq(a.into_iter(), b.into_iter()));

        let a = vec!["user", "name", "123"];
        let b = vec!["user", "name"];
        assert!(!chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_complex_remainer_logic() {
        let a = vec![&[1, 2, 3], &[4, 5][..], &[6, 7, 8, 9], &[10]];
        let b = vec![&[1, 2], &[3, 4, 5, 6][..], &[7, 8], &[9, 10]];
        assert!(chunks_eq(a.into_iter(), b.into_iter()));
    }

    #[test]
    fn test_with_vec_references() {
        let v_a1 = vec![1, 2];
        let v_a2 = vec![3, 4, 5];
        let a_data = vec![&v_a1, &v_a2];

        let v_b1 = vec![1, 2, 3];
        let v_b2 = vec![4, 5];
        let b_data = vec![&v_b1, &v_b2];
        assert!(chunks_eq(a_data.into_iter(), b_data.into_iter()));
    }
}
