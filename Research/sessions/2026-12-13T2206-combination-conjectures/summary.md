# Session summary: 2026-12-13T2206-combination-conjectures

## Examinations

- [01: Combination conjectures from existing ideas](examinations/01-combination-conjectures.md) — records unverified conjectures that combine smallest edges, last digits, palindromes, small values, equal edges, pivot trees, padding zeros, and remainders

## Areas touched

- combinatorics
- factorials
- number-theory
- lean-formalization

## Ideas

- Combination conjectures
- Trailing-smallest last-digit parity
- Palindromic leading-smallest value at most `4`
- Small-value reduction to values at least `10`
- Equal largest-and-smallest edges
- Leading-smallest trailing-largest class
- Odd members and blocks of value `0` or `1`

## Carry forward

- The combination conjectures are unverified. No finiteness claim was added.
- A smallest-edge witness with edge value at least `2` is conjectured to have even last digit.
- A palindromic leading-smallest witness is conjectured to have leading value at most `4`.
- Mixed, trailing-largest, and middle-pivot finiteness are conjectured to reduce to maximal values at least `10` through `SmallValueMembers 9`.
- Equal largest-and-smallest edges are conjectured to force equal block values and leading value at most `4` when the edge value is at least `2`.
- The opposite mixed class, leading-smallest and trailing-largest, is not yet defined.
- An odd member is conjectured to have an odd number of blocks of value `0` or `1` in every witnessing truncation.
