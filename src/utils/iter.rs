#[macro_export]
macro_rules! impl_iterator_traits {
    // =========================================================================
    // 1. Dispatchers (Handles 1 or 2 generics, with or without a lifetime)
    // =========================================================================
    ($kind:ident $iter_ty:ident < $tp1:ident >) => {
        $crate::impl_iterator_traits!($kind <> <$tp1> <> <__T21> $iter_ty);
    };
    ($kind:ident $iter_ty:ident < $tp1:ident, $tp2:ident >) => {
        $crate::impl_iterator_traits!($kind <> <$tp1, $tp2> <> <__T21, __T22> $iter_ty);
    };
    ($kind:ident $iter_ty:ident < $life:lifetime, $tp1:ident >) => {
        $crate::impl_iterator_traits!($kind <$life> <$tp1> <'__a> <__T21> $iter_ty);
    };
    ($kind:ident $iter_ty:ident < $life:lifetime, $tp1:ident, $tp2:ident >) => {
        $crate::impl_iterator_traits!($kind <$life> <$tp1, $tp2> <'__a> <__T21, __T22> $iter_ty);
    };

    // =========================================================================
    // 2. Fallible Iterators
    // =========================================================================
    (
        fallible
        <$($life:lifetime)?> <$($tp:ident),*>
        <$($life2:lifetime)?> <$($tp2:ident),*>
        $iter_ty:ident
    ) => {
        // Iterator == Bytes
        impl<$($life,)? $($tp,)* B, Ok, Err> PartialEq<B> for $iter_ty<$($life,)? $($tp),*>
        where
            B: AsRef<[u8]> + ?Sized,
            Self: Iterator<Item = Result<Ok, Err>> + Clone,
            Ok: AsRef<[u8]>,
        {
            #[inline]
            fn eq(&self, other: &B) -> bool {
                $crate::utils::cmp::try_iter_eq_bytes(self.clone(), other)
            }
        }

        // Result == Iterator
        impl<$($life,)? $($tp,)* B, Ok, Err, Err2> PartialEq<$iter_ty<$($life,)? $($tp),*>> for Result<B, Err2>
        where
            B: AsRef<[u8]>,
            $iter_ty<$($life,)? $($tp),*>: Iterator<Item = Result<Ok, Err>> + Clone,
            Ok: AsRef<[u8]>,
            Err: PartialEq<Err2>,
        {
            #[inline]
            fn eq(&self, other: &$iter_ty<$($life,)? $($tp),*>) -> bool {
                $crate::utils::cmp::byte_result_eq_try_iter(other, self)
            }
        }

        // Iterator == Iterator
        impl<$($life,)? $($life2,)? $($tp,)* $($tp2,)* Ok1, Err1, Ok2, Err2> PartialEq<$iter_ty<$($life2,)? $($tp2),*>> for $iter_ty<$($life,)? $($tp),*>
        where
            Self: Iterator<Item = Result<Ok1, Err1>> + Clone,
            $iter_ty<$($life2,)? $($tp2),*>: Iterator<Item = Result<Ok2, Err2>> + Clone,
            Ok1: AsRef<[u8]>,
            Ok2: AsRef<[u8]>,
            Err1: PartialEq<Err2>
        {
            #[inline]
            fn eq(&self, other: &$iter_ty<$($life2,)? $($tp2),*>) -> bool {
                $crate::utils::cmp::try_iters_eq_slow(self.clone(), other.clone())
            }
        }

        // Display
        impl<$($life,)? $($tp,)* Ok, Err> core::fmt::Display for $iter_ty<$($life,)? $($tp),*>
        where
            Self: Iterator<Item = Result<Ok, Err>> + Clone,
            Ok: core::fmt::Display,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                self.clone().try_for_each(|token| token.map_err(|_| core::fmt::Error)?.fmt(f))
            }
        }
    };

    // =========================================================================
    // 3. Infallible Iterators
    // =========================================================================
    (
        infallible
        <$($life:lifetime)?> <$($tp:ident),*>
        <$($life2:lifetime)?> <$($tp2:ident),*>
        $iter_ty:ident
    ) => {
        // Iterator == Bytes
        impl<$($life,)? $($tp,)* B> PartialEq<B> for $iter_ty<$($life,)? $($tp),*>
        where
            B: AsRef<[u8]> + ?Sized,
            Self: Iterator + Clone,
            <Self as Iterator>::Item: AsRef<[u8]>,
        {
            #[inline]
            fn eq(&self, other: &B) -> bool {
                $crate::utils::cmp::iter_eq_bytes(self.clone(), other)
            }
        }

        // Iterator == Iterator
        impl<$($life,)? $($life2,)? $($tp,)* $($tp2),*> PartialEq<$iter_ty<$($life2,)? $($tp2),*>> for $iter_ty<$($life,)? $($tp),*>
        where
            Self: Iterator + Clone,
            $iter_ty<$($life2,)? $($tp2),*>: Iterator + Clone,
            <Self as Iterator>::Item: AsRef<[u8]>,
            <$iter_ty<$($life2,)? $($tp2),*> as Iterator>::Item: AsRef<[u8]>
        {
            #[inline]
            fn eq(&self, other: &$iter_ty<$($life2,)? $($tp2),*>) -> bool {
                $crate::utils::cmp::chunks_eq(self.clone(), other.clone())
            }
        }

        // Display
        impl<$($life,)? $($tp),*> core::fmt::Display for $iter_ty<$($life,)? $($tp),*>
        where
            Self: Iterator + Clone,
            <Self as Iterator>::Item: core::fmt::Display,
        {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                self.clone().try_for_each(|token| token.fmt(f))
            }
        }
    };
}

#[macro_export]
macro_rules! shortcircuit_iter {
    ($error:ident, $iter:ident) => {
        let mut $error = None;

        #[allow(unused_mut)]
        let mut $iter = $iter.map_while(|result| match result {
            Ok(ok) => Some(ok),
            Err(err) => {
                $error = Some(err);
                None
            }
        });
    };
}

#[allow(dead_code)]
#[inline(always)]
pub(crate) fn coalesce_fast_on_first<I, T, R>(
    mut iter: I,
    on_single: impl FnOnce(T) -> R,
    on_multiple: impl FnOnce(T, T, I) -> R,
) -> R
where
    I: Iterator<Item = T>,
    R: Default,
{
    let Some(first) = iter.next() else {
        return R::default();
    };

    let Some(second) = iter.next() else {
        return on_single(first);
    };

    on_multiple(first, second, iter)
}

/// Consumes an infallible iterator, returning a default value for 0 items,
/// converting directly for 1 item, and deferring to a closure for 2+ items.
#[allow(dead_code)]
#[inline(always)]
pub(crate) fn coalesce_fast<I, T, R>(mut iter: I, f: impl FnOnce(T, T, I) -> R) -> R
where
    I: Iterator<Item = T>,
    T: Into<R>,
    R: Default,
{
    let Some(first) = iter.next() else {
        return R::default();
    };

    let Some(second) = iter.next() else {
        return first.into();
    };

    f(first, second, iter)
}

/// Consumes a fallible iterator, returning a default value for 0 items,
/// converting directly for 1 item, and deferring to a closure for 2+ items.
#[allow(dead_code)]
#[inline(always)]
pub(crate) fn try_coalesce_fast<I, T, E, R>(
    mut iter: I,
    f: impl FnOnce(T, T, I) -> Result<R, E>,
) -> Result<R, E>
where
    I: Iterator<Item = Result<T, E>>,
    T: Into<R>,
    R: Default,
{
    let Some(first) = iter.next().transpose()? else {
        return Ok(R::default());
    };

    let Some(second) = iter.next().transpose()? else {
        return Ok(first.into());
    };

    f(first, second, iter)
}
