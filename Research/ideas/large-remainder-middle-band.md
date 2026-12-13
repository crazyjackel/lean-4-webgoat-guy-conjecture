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

The cutoffs are proved. The middle-band claim is not proved. It implies `LargeRemainderEventuallyImpossible` from leading value `8`.

## Next check

Compare a middle-band remainder with the prefix window for every leading value at least `8`, using the forced multiplicity when the place value is at most twice `(M - 1)!`.
