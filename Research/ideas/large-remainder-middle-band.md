# Idea: Large remainder middle band

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`

## Statement

A remainder at least as large as the trailing place value cannot occur for a leading value at least `8` when the witness lies in the middle tail band left by the short-tail and long-tail cutoffs, and the multiplicity satisfies the large-remainder bound.

In Lean this is `LargeRemainderMiddleBand`. If it holds, then `LargeRemainderResidualTight` holds, and so does `LargeRemainderCannotChangeLeadingDigits`.

## Motivation

The short-tail cutoff, the long-tail cutoff, and the multiplicity comparison apply to every leading value in their range. The remaining comparison is the middle band, still quantified over all leading values at least `8`.

## Current status

The cutoffs are proved. The tail length is also at least the digit length of `M!` minus the digit length of `M`. The multiplicity is bounded by the place value, the window, and the digit length. Multiplicity at least `2` requires the place value to exceed twice `(M - 1)!`. A large remainder needs a block of value `M - 1` when the smaller factorials cannot reach the place value.

These comparisons reduce the claim to `LargeRemainderMiddleBandTight`. If that claim holds, then `LargeRemainderMiddleBand` holds.

## Next check

Prove `LargeRemainderMiddleBandTight`, comparing the remaining remainder with the blocks of value `M - 1` and the prefix window.
