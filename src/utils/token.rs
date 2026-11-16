macro_rules! branch_str {
    (Escaped) => {
        #[cfg(feature = "alloc")]
        impl<'a, S> From<Token<S>> for Cow<'a, str>
        where
            S: Into<Cow<'a, str>>,
        {
            #[inline]
            fn from(value: Token<S>) -> Self {
                match value {
                    Token::Literal(literal) => literal.into(),
                    Token::Escaped(s) => Cow::Owned(s.into()),
                }
            }
        }
    };
    (Unescaped) => {
        #[cfg(feature = "alloc")]
        impl<'a, S> TryFrom<Token<S>> for Cow<'a, str>
        where
            S: TryInto<Cow<'a, str>>,
        {
            type Error = S::Error;

            #[inline]
            fn try_from(token: Token<S>) -> Result<Self, Self::Error> {
                match token {
                    Token::Literal(bytes) => bytes.try_into(),
                    Token::Unescaped(tok) => Ok(Cow::Owned(tok.as_str().into())),
                }
            }
        }
    };
}

macro_rules! implement_enum_token {
    (
        $transformed_variant:ident($transformed_token:ident)
    ) => {

use $crate::utils::utf8::{TryAsStr, Utf8Lossy, UnicodeScratch};
#[cfg(feature = "std")]
use $crate::error::invalid_data_io;
#[cfg(feature = "alloc")]
use $crate::utils::iter::{coalesce_fast, coalesce_fast_on_first};
#[cfg(feature = "alloc")]
use alloc::{borrow::Cow, string::String, vec::Vec};
use core::{convert::Infallible, fmt, iter::Map, ops::Deref};

const _: () = {
    $transformed_token {
        len: 0,
        buf: [0; _],
    };
};
// =============================================================================
// $transformed_variantToken Implementations
// =============================================================================

impl $transformed_token {
    /// Returns the decoded UTF-8 string slice.
    #[inline]
    pub fn as_str(&self) -> &str {
        let bytes = &self.buf[..self.len as usize];
        debug_assert!(
            core::str::from_utf8(bytes).is_ok(),
            concat!(stringify!($transformed_token), " buffer contains invalid UTF-8")
        );
        // SAFETY: $transformed_token is constructed exclusively from valid UTF-8 sequences.
        unsafe { core::str::from_utf8_unchecked(bytes) }
    }

    /// Returns the decoded UTF-8 byte slice.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len as usize]
    }
}

impl Deref for $transformed_token {
    type Target = str;
    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_str()
    }
}

impl AsRef<str> for $transformed_token {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<[u8]> for $transformed_token {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

#[cfg(feature = "alloc")]
impl From<$transformed_token> for String {
    fn from(value: $transformed_token) -> String {
        let mut buf = String::with_capacity(value.len as usize);
        buf.push_str(value.as_str());
        buf
    }
}

impl fmt::Display for $transformed_token {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl PartialEq for $transformed_token {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_bytes() == other.as_bytes()
    }
}

impl Eq for $transformed_token {}

// =============================================================================
// Token Implementations
// =============================================================================

impl<S> Token<S> {
    /// Maps the inner literal slice to a new type.
    #[inline]
    pub fn map<F, T>(self, f: F) -> Token<T>
    where
        F: FnOnce(S) -> T,
    {
        match self {
            Token::Literal(l) => Token::Literal(f(l)),
            Token::$transformed_variant(tok) => Token::$transformed_variant(tok),
        }
    }

    /// Maps a reference of the inner literal slice to a new type.
    #[inline]
    pub fn map_as<'a, F, T>(&'a self, f: F) -> Token<T>
    where
        F: FnOnce(&'a S) -> T,
    {
        match self {
            Token::Literal(l) => Token::Literal(f(l)),
            Token::$transformed_variant(tok) => Token::$transformed_variant(*tok),
        }
    }

    /// Consumes the token, returning one that enforces lossy UTF-8 conversion.
    #[inline]
    pub fn lossy(self) -> Token<Utf8Lossy<S>> {
        self.map(Utf8Lossy)
    }

    /// Returns a new token containing a reference that enforces lossy UTF-8 conversion.
    #[inline]
    pub fn as_lossy(&self) -> Token<Utf8Lossy<&S>> {
        self.map_as(Utf8Lossy)
    }

    /// Returns `true` if this token is a literal.
    #[inline]
    pub const fn is_literal(&self) -> bool {
        matches!(self, Token::Literal(_))
    }

    /// Returns `true` if this token is transformed.
    #[inline]
    pub const fn is_transformed(&self) -> bool {
        matches!(self, Token::$transformed_variant(_))
    }

    /// Returns the literal slice if this token is a literal.
    #[inline]
    pub const fn literal(&self) -> Option<&S> {
        match self {
            Token::Literal(l) => Some(l),
            Token::$transformed_variant(_) => None,
        }
    }
}

impl<S: AsRef<[u8]>> Token<S> {
    /// Returns the raw bytes of this token.
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Token::Literal(bytes) => bytes.as_ref(),
            Token::$transformed_variant(tok) => tok.as_bytes(),
        }
    }

    /// Returns the number of bytes in this token.
    #[inline(always)]
    pub fn count_bytes(&self) -> usize {
        self.as_bytes().len()
    }

    /// Appends the bytes of this token to `vec`.
    #[cfg(feature = "alloc")]
    #[inline(always)]
    pub fn append_to_vec_from_slice(self, vec: &mut Vec<u8>) {
        vec.extend_from_slice(self.as_bytes());
    }
}

impl<S: AsRef<str>> Token<S> {
    /// Return the token as a string slice.
    #[inline]
    pub fn as_str(&self) -> &str {
        match self {
            Token::Literal(l) => l.as_ref(),
            Token::$transformed_variant(u) => u.as_str(),
        }
    }

    /// Appends the decoded string of this token to `string`.
    #[cfg(feature = "alloc")]
    #[inline]
    pub fn append_to_string_from_slice(self, string: &mut String) {
        string.push_str(self.as_str());
    }
}

impl<S: TryAsStr> Token<S> {
    /// Tries to return the token as a string slice.
    #[inline]
    pub fn try_as_str(&self) -> Result<&str, S::Error> {
        match self {
            Token::Literal(l) => l.try_as_str(),
            Token::$transformed_variant(u) => Ok(u.as_str()),
        }
    }

    /// Appends the decoded string of this token to `string`.
    #[cfg(feature = "alloc")]
    #[inline]
    pub fn try_append_to_string(&self, string: &mut String) -> Result<(), S::Error> {
        self.try_as_str().map(|s| string.push_str(s))
    }
}

#[cfg(feature = "alloc")]
impl<S> Token<S>
where
    String: Extend<S>,
{
    /// Appends the decoded string of this token to `string`.
    #[inline]
    pub fn append_to_string(self, string: &mut String) {
        match self {
            Token::Literal(l) => string.extend(core::iter::once(l)),
            Token::$transformed_variant(u) => {
                string.push_str(u.as_str());
            }
        }
    }
}

#[cfg(feature = "alloc")]
impl<S> Token<S>
where
    Vec<u8>: Extend<S>,
{
    /// Appends the bytes of this token to `vec`.
    #[inline]
    pub fn append_to_vec(self, vec: &mut Vec<u8>) {
        match self {
            Token::Literal(l) => vec.extend(core::iter::once(l)),
            Token::$transformed_variant(u) => {
                vec.extend_from_slice(u.as_bytes());
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Core Traits
// -----------------------------------------------------------------------------

impl<S: AsRef<[u8]>> AsRef<[u8]> for Token<S> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

impl<S: AsRef<str>> AsRef<str> for Token<S> {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl<S, U> PartialEq<Token<U>> for Token<S>
where
    S: PartialEq<U>,
{
    #[inline]
    fn eq(&self, other: &Token<U>) -> bool {
        match (self, other) {
            (Token::Literal(a), Token::Literal(b)) => a == b,
            (Token::$transformed_variant(a), Token::$transformed_variant(b)) => a == b,
            _ => false,
        }
    }
}

impl<S: Eq> Eq for Token<S> {}

impl<S: fmt::Display> fmt::Display for Token<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self {
            Token::Literal(l) => l.fmt(f),
            Token::$transformed_variant(tok) => f.write_str(tok.as_str()),
        }
    }
}

// -----------------------------------------------------------------------------
// Alloc/Collection Traits
// -----------------------------------------------------------------------------

#[cfg(feature = "alloc")]
impl<'a, S> From<Token<S>> for Cow<'a, [u8]>
where
    S: Into<Cow<'a, [u8]>>,
{
    #[inline]
    fn from(token: Token<S>) -> Self {
        match token {
            Token::Literal(bytes) => bytes.into(),
            Token::$transformed_variant(tok) => Cow::Owned(tok.as_bytes().to_vec()),
        }
    }
}

branch_str!($transformed_variant);

#[cfg(feature = "alloc")]
impl<S> Extend<Token<S>> for Vec<u8>
where
    S: AsRef<[u8]>,
{
    #[inline]
    fn extend<T: IntoIterator<Item = Token<S>>>(&mut self, iter: T) {
        iter.into_iter()
            .for_each(|token| token.append_to_vec_from_slice(self));
    }
}

#[cfg(feature = "alloc")]
impl<S> FromIterator<Token<S>> for Vec<u8>
where
    S: AsRef<[u8]>,
{
    #[inline]
    fn from_iter<T: IntoIterator<Item = Token<S>>>(iter: T) -> Vec<u8> {
        let iter = iter.into_iter();
        let (_, cap) = iter.size_hint();
        let mut vec = Vec::with_capacity(cap.unwrap_or_default());
        vec.extend(iter);
        vec
    }
}

#[cfg(feature = "alloc")]
impl<S> Extend<Token<S>> for String
where
    String: Extend<S>,
{
    #[inline]
    fn extend<T: IntoIterator<Item = Token<S>>>(&mut self, iter: T) {
        iter.into_iter()
            .for_each(|token| token.append_to_string(self));
    }
}

#[cfg(feature = "alloc")]
impl<S> FromIterator<Token<S>> for String
where
    String: Extend<S>,
{
    #[inline]
    fn from_iter<T: IntoIterator<Item = Token<S>>>(iter: T) -> String {
        let iter = iter.into_iter();
        let (_, cap) = iter.size_hint();
        let mut string = String::with_capacity(cap.unwrap_or_default());
        <String as Extend<Token<S>>>::extend(&mut string, iter);
        string
    }
}

#[cfg(feature = "alloc")]
impl<'a, S> FromIterator<Token<S>> for Cow<'a, [u8]>
where
    S: Into<Cow<'a, [u8]>> + AsRef<[u8]>,
{
    #[inline]
    fn from_iter<T: IntoIterator<Item = Token<S>>>(iter: T) -> Cow<'a, [u8]> {
        coalesce_fast(iter.into_iter(), |first, second, iter| {
            let mut vec = Vec::with_capacity(
                first.count_bytes() + second.count_bytes() + iter.size_hint().1.unwrap_or_default(),
            );

            first.append_to_vec_from_slice(&mut vec);
            second.append_to_vec_from_slice(&mut vec);
            vec.extend(iter);
            Cow::Owned(vec)
        })
    }
}

#[cfg(feature = "alloc")]
impl<'a, S> FromIterator<Token<S>> for Cow<'a, str>
where
    S: Into<Cow<'a, str>> + AsRef<[u8]>,
    String: Extend<S>,
{
    #[inline]
    fn from_iter<T: IntoIterator<Item = Token<S>>>(iter: T) -> Cow<'a, str> {
        coalesce_fast_on_first(
            iter.into_iter(),
            |first| match first {
                Token::Literal(l) => l.into(),
                Token::$transformed_variant(tok) => Cow::Owned(tok.as_str().into()),
            },
            |first, second, iter| {
                let mut string = String::with_capacity(
                    first.count_bytes()
                        + second.count_bytes()
                        + iter.size_hint().1.unwrap_or_default(),
                );

                first.append_to_string(&mut string);
                second.append_to_string(&mut string);
                <String as Extend<Token<S>>>::extend(&mut string, iter);

                Cow::Owned(string)
            },
        )
    }
}

// =============================================================================
// TryIntoToken & TryExtendTokens
// =============================================================================

/// A trait for items that can resolve into a `Token`, unifying fallible
/// and infallible token iteration.
#[sealed::sealed]
pub trait TryToken {
    /// The string or byte slice underlying the token.
    type TokenStr;
    /// The error generated when resolution fails.
    type Error;

    /// Workaround HKT
    type Wrapped<T>;

    /// Wraps a successful value into the implementor's native container.
    fn wrap_ok<T>(val: T) -> Self::Wrapped<T>;

    /// Wraps an error into the implementor's native container.
    fn wrap_err<T>(err: Self::Error) -> Self::Wrapped<T>;

    /// Converts the wrapped value back into a standard `Result`.
    fn unwrap<T>(wrapped: Self::Wrapped<T>) -> Result<T, Self::Error>;

    /// Evaluates the item into a standard Result containing a Token.
    fn try_into_token(self) -> Result<Token<Self::TokenStr>, Self::Error>;

    /// Maps the inner literal string/byte slice to a new type `T`,
    /// preserving the original container (Token, Option, or Result)
    /// as well as any $transformed_variant tokens.
    #[inline(always)]
    fn map_literal<T, F>(self, f: F) -> Self::Wrapped<Token<T>>
    where
        Self: Sized,
        F: FnOnce(Self::TokenStr) -> T,
    {
        match self.try_into_token() {
            Ok(token) => Self::wrap_ok(token.map(f)),
            Err(err) => Self::wrap_err(err),
        }
    }
}

// 1. Infallible tokens
#[sealed::sealed]
impl<S> TryToken for Token<S> {
    type TokenStr = S;
    type Error = Infallible;

    type Wrapped<T> = T;

    #[inline(always)]
    fn wrap_ok<T>(val: T) -> Self::Wrapped<T> {
        val
    }
    #[inline(always)]
    fn wrap_err<T>(err: Self::Error) -> Self::Wrapped<T> {
        match err {}
    }

    #[inline(always)]
    fn unwrap<T>(wrapped: Self::Wrapped<T>) -> Result<T, Self::Error> {
        Ok(wrapped)
    }

    #[inline(always)]
    fn try_into_token(self) -> Result<Token<S>, Self::Error> {
        Ok(self)
    }
}

// 2. Cover Option
#[sealed::sealed]
impl<S> TryToken for Option<Token<S>> {
    type TokenStr = S;
    type Error = ();

    type Wrapped<T> = Option<T>;

    #[inline(always)]
    fn wrap_ok<T>(val: T) -> Self::Wrapped<T> {
        Some(val)
    }

    #[inline(always)]
    fn wrap_err<T>(_err: Self::Error) -> Self::Wrapped<T> {
        None
    }

    #[inline]
    fn unwrap<T>(wrapped: Self::Wrapped<T>) -> Result<T, Self::Error> {
        wrapped.ok_or(())
    }

    #[inline]
    fn try_into_token(self) -> Result<Token<S>, Self::Error> {
        self.ok_or(())
    }
}

// 3. Fallible tokens
#[sealed::sealed]
impl<S, E> TryToken for Result<Token<S>, E> {
    type TokenStr = S;
    type Error = E;

    type Wrapped<T> = Result<T, E>;

    #[inline(always)]
    fn wrap_ok<T>(val: T) -> Self::Wrapped<T> {
        Ok(val)
    }

    #[inline(always)]
    fn wrap_err<T>(err: Self::Error) -> Self::Wrapped<T> {
        Err(err)
    }

    #[inline(always)]
    fn unwrap<T>(wrapped: Self::Wrapped<T>) -> Result<T, Self::Error> {
        wrapped
    }

    #[inline(always)]
    fn try_into_token(self) -> Result<Token<S>, Self::Error> {
        self
    }
}

/// An extension trait specifically for collecting fallible or infallible tokens
/// into strings and byte vectors.
#[sealed::sealed]
pub trait TryExtendTokens<S, E> {
    /// Extends the collection by consuming an iterator of tokens,
    /// short-circuiting if an error is encountered.
    fn try_extend_tokens<I>(&mut self, iter: I) -> <I::Item as TryToken>::Wrapped<()>
    where
        I: IntoIterator,
        I::Item: TryToken<TokenStr = S, Error = E>;
}

#[sealed::sealed]
impl<S, E, C: Extend<Token<S>>> TryExtendTokens<S, E> for C {
    #[inline]
    fn try_extend_tokens<I>(&mut self, iter: I) -> <I::Item as TryToken>::Wrapped<()>
    where
        I: IntoIterator,
        I::Item: TryToken<TokenStr = S, Error = E>,
    {
        let mut error = None;
        let mut iter = iter.into_iter();
        let ok_iter = core::iter::from_fn(|| match iter.next() {
            Some(item) => match item.try_into_token() {
                Ok(token) => Some(token),
                Err(err) => {
                    error = Some(err);
                    None
                }
            },
            None => None,
        });
        self.extend(ok_iter);

        match error {
            None => I::Item::wrap_ok(()),
            Some(err) => I::Item::wrap_err(err),
        }
    }
}

// =============================================================================
// IO & Iteration Utilities
// =============================================================================

#[sealed::sealed(pub(crate))]
pub trait UnreadBytes {
    /// # Safety
    /// `amount` must not exceed the number of bytes consumed so far.
    unsafe fn unread_bytes_unchecked(&mut self, amount: usize);
}

#[sealed::sealed(pub(crate))]
pub trait RemainingBytes {
    fn remaining_bytes(&self) -> impl AsRef<[u8]> + '_;
}

#[sealed::sealed(pub(crate))]
pub trait Repairable {
    type Error;

    /// Modifies the iterator's internal state to skip past the error.
    fn repair(&mut self, err: Self::Error);
}

pub trait TokensExt
where
    Self: Iterator,
    Self::Item: TryToken,
{
    #[inline]
    fn repair(self) -> TokensRepair<Self>
    where
        Self: Sized,
        Self: Repairable,
    {
        TokensRepair { inner: self }
    }

    #[inline]
    fn repairing(self) -> TokensRepair<Self>
    where
        Self: Sized,
        Self: Repairable,
    {
        self.repair()
    }

    #[inline]
    fn lossy(self) -> TokensLossy<Self>
    where
        Self: Sized,
    {
        self.map(|r| r.map_literal(Utf8Lossy))
    }

    #[inline]
    fn reader(self) -> TokensReader<Self>
    where
        Self: Sized,
    {
        TokensReader {
            unicode_scratch: UnicodeScratch::empty(),
            inner: self,
        }
    }

    #[inline]
    fn display(self) -> TokensDisplay<Self>
    where
        Self: Sized,
    {
        TokensDisplay { inner: self }
    }

    /// Convenience method to collect tokens without the turbofish for result.
    #[inline]
    fn collect_as<Target>(self) -> <Self::Item as TryToken>::Wrapped<Target>
    where
        Self: Sized,
        Self::Item: TryToken,
        Target: FromIterator<Token<<Self::Item as TryToken>::TokenStr>>,
    {
        let collected: Result<Target, <Self::Item as TryToken>::Error> =
            self.map(|item| item.try_into_token()).collect();

        // Repackage the Result back into the implementor's native container
        match collected {
            Ok(target) => <Self::Item as TryToken>::wrap_ok(target),
            Err(err) => <Self::Item as TryToken>::wrap_err(err),
        }
    }

    /// Returns whether the remaining stream ended on a closing quote (`"`).
    #[inline]
    fn ended_on_closing_quote(&self) -> bool
    where
        Self: RemainingBytes,
    {
        self.remaining_bytes().as_ref().first() == Some(&b'"')
    }

    /// Returns `true` if all input bytes have been fully consumed by the iterator.
    #[inline]
    fn is_exhausted(&self) -> bool
    where
        Self: RemainingBytes,
    {
        self.remaining_bytes().as_ref().is_empty()
    }

    #[inline]
    fn unconsumed_bytes(&self) -> usize
    where
        Self: RemainingBytes,
    {
        self.remaining_bytes().as_ref().len()
    }
}

// Blanket implementation for iterators yielding tokens
impl<I: Iterator> TokensExt for I where I::Item: TryToken {}

// =============================================================================
// Tokens Repair
// =============================================================================

/// An iterator adapter that silently repairs errors and continues yielding tokens.
#[derive(Clone, Debug)]
pub struct TokensRepair<I> {
    pub(crate) inner: I,
}

impl<I> Iterator for TokensRepair<I>
where
    I: Iterator,
    I::Item: TryToken,
    I: Repairable<Error = <<I as Iterator>::Item as TryToken>::Error>,
{
    type Item = Token<<<I as Iterator>::Item as TryToken>::TokenStr>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match self.inner.next().map(TryToken::try_into_token) {
                Some(Ok(token)) => return Some(token),
                Some(Err(e)) => {
                    // Advance past the error and loop
                    Repairable::repair(&mut self.inner, e)
                }
                None => return None,
            }
        }
    }
}

#[sealed::sealed]
impl<I: UnreadBytes> UnreadBytes for TokensRepair<I> {
    #[inline]
    unsafe fn unread_bytes_unchecked(&mut self, amount: usize) {
        // SAFETY: Delegating to inner UnreadBytes implementation.
        unsafe {
            self.inner.unread_bytes_unchecked(amount);
        }
    }
}

#[sealed::sealed]
impl<I: RemainingBytes> RemainingBytes for TokensRepair<I> {
    #[inline]
    fn remaining_bytes(&self) -> impl AsRef<[u8]> + '_ {
        self.inner.remaining_bytes()
    }
}

impl_iterator_traits!(infallible TokensRepair <I>);

// =============================================================================
// Tokens Reader
// =============================================================================

/// A streaming reader for tokens.
#[derive(Debug)]
pub struct TokensReader<I> {
    unicode_scratch: UnicodeScratch,
    inner: I,
}

impl<I> TokensReader<I>
where
    I: UnreadBytes + Iterator,
    I::Item: TryToken,
    <I::Item as TryToken>::TokenStr: AsRef<[u8]>,
{
    #[inline]
    pub fn read_tokens(&mut self, buf: &mut [u8]) -> <I::Item as TryToken>::Wrapped<usize> {
        if buf.is_empty() {
            return I::Item::wrap_ok(0);
        }

        let original_len = buf.len();
        let mut dest = buf;

        loop {
            let n = self.unicode_scratch.read_(dest);
            dest = &mut dest[n..];
            if dest.is_empty() {
                break;
            }

            match self.inner.next().map(TryToken::try_into_token) {
                Some(Ok(Token::Literal(literal))) => {
                    let bytes = literal.as_ref();
                    let copy_amt = bytes.len().min(dest.len());
                    dest[..copy_amt].copy_from_slice(&bytes[..copy_amt]);

                    let unread = bytes.len() - copy_amt;
                    if unread > 0 {
                        // SAFETY: We just yielded `literal`, rewinding by unread bytes is safe.
                        unsafe { self.inner.unread_bytes_unchecked(unread) };
                    }
                    dest = &mut dest[copy_amt..];
                    if dest.is_empty() {
                        break;
                    }
                }
                Some(Ok(Token::$transformed_variant(ch))) => {
                    self.unicode_scratch.refill_bytes(ch.as_bytes());
                }
                Some(Err(err)) => {
                    return I::Item::wrap_err(err);
                }
                None => break,
            }
        }

        I::Item::wrap_ok(original_len - dest.len())
    }
}

#[cfg(feature = "std")]
impl<I> std::io::Read for TokensReader<I>
where
    I: UnreadBytes + Iterator,
    I::Item: TryToken,
    <I::Item as TryToken>::TokenStr: AsRef<[u8]>,
    <I::Item as TryToken>::Error: core::error::Error + Send + Sync + 'static,
{
    #[inline]
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let mapped_result = self.read_tokens(buf);
        I::Item::unwrap(mapped_result).map_err(invalid_data_io)
    }
}

// =============================================================================
// Tokens Display
// =============================================================================

#[sealed::sealed(pub(crate))]
pub trait TokenDisplayLiteral {
    fn write_to_fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result;
}

#[sealed::sealed]
impl TokenDisplayLiteral for &str {
    #[inline]
    fn write_to_fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self)
    }
}

#[sealed::sealed]
impl TokenDisplayLiteral for &[u8] {
    #[inline]
    fn write_to_fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = core::str::from_utf8(self).map_err(|_| fmt::Error)?;
        f.write_str(s)
    }
}

#[sealed::sealed]
impl<B: AsRef<[u8]>> TokenDisplayLiteral for Utf8Lossy<B> {
    #[inline]
    fn write_to_fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self)
    }
}

#[derive(Debug)]
pub struct TokensDisplay<I> {
    inner: I,
}

impl<I> fmt::Display for TokensDisplay<I>
where
    I: Iterator + Clone,
    I::Item: TryToken,
    <I::Item as TryToken>::TokenStr: TokenDisplayLiteral,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let iter = self.inner.clone();

        for item in iter {
            match item.try_into_token() {
                Ok(Token::Literal(l)) => l.write_to_fmt(f)?,
                Ok(Token::$transformed_variant(u)) => write!(f, "{}", u.as_str())?,
                Err(_) => return Err(fmt::Error),
            }
        }

        Ok(())
    }
}

// =============================================================================
// Lossy
// =============================================================================

/// A type alias for a map iterator that converts tokens to lossy UTF-8.
pub type TokensLossy<I> = Map<
    I,
    fn(
        <I as Iterator>::Item,
    ) -> <<I as Iterator>::Item as TryToken>::Wrapped<
        Token<Utf8Lossy<<<I as Iterator>::Item as TryToken>::TokenStr>>,
    >,
>;

macro_rules! adapter_deref_inner {
    ($ty:ident) => {
        impl<I> Deref for $ty<I> {
            type Target = I;

            #[inline]
            fn deref(&self) -> &Self::Target {
                &self.inner
            }
        }

        impl<I> $ty<I> {
            /// Consumes the adapter, returning the underlying iterator.
            #[inline]
            pub fn into_inner(self) -> I {
                self.inner
            }

            /// Returns a shared reference to the underlying iterator.
            #[inline]
            pub fn inner(&self) -> &I {
                &self.inner
            }

            /// Returns a mutable reference to the underlying iterator.
            #[inline]
            pub fn inner_mut(&mut self) -> &mut I {
                &mut self.inner
            }
        }
    };
}

adapter_deref_inner!(TokensRepair);
adapter_deref_inner!(TokensReader);
adapter_deref_inner!(TokensDisplay);

    };
}
