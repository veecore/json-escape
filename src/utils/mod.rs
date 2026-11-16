pub(crate) mod cmp;
#[macro_use]
pub(crate) mod iter;
pub(crate) mod utf8;
#[macro_use]
pub(crate) mod token;
#[macro_use]
pub(crate) mod tokenizer;

/// A zero-cost wrapper indicating how many bytes were consumed during an operation,
/// regardless of whether the operation succeeded or failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[doc(hidden)]
pub struct Consumed<T> {
    pub consumed: usize,
    pub token: T,
}

impl<T> Consumed<T> {
    #[inline]
    pub const fn new(consumed: usize, token: T) -> Self {
        Consumed { consumed, token }
    }
}

impl<Ok, Err> Consumed<Result<Ok, Err>> {
    #[inline]
    pub fn zero() -> Self
    where
        Ok: Default,
    {
        Self {
            consumed: 0,
            token: Ok(Ok::default()),
        }
    }

    #[inline]
    pub fn map<U, F>(self, f: F) -> Consumed<Result<U, Err>>
    where
        F: FnOnce(usize, Ok) -> U,
    {
        let consumed = self.consumed;
        Consumed {
            consumed,
            token: self.token.map(|ok| f(consumed, ok)),
        }
    }

    #[inline]
    pub fn map_err<NewErr, F>(self, f: F) -> Consumed<Result<Ok, NewErr>>
    where
        F: FnOnce(usize, Err) -> NewErr,
    {
        let consumed = self.consumed;
        Consumed {
            consumed,
            token: self.token.map_err(|err| f(consumed, err)),
        }
    }
}
