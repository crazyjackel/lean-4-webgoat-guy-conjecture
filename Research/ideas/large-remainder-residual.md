# Idea: Large remainder residual

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`

## Statement

A remainder at least as large as the trailing place value cannot occur when the leading value is at least `7`, the tail bound is at least the place value, `M!` is smaller than `(M + 1)` times the place value, and the packed remainder bound is at least the place value.

In Lean this is `LargeRemainderResidual`. If it holds, then `LargeRemainderCannotChangeLeadingDigits` holds.

## Motivation

The tail-length bound already excludes leading values `2` through `6`. The packed bound excludes the cases where that bound stays below the place value. The remaining cases still need a comparison that uses the digits of the witness.

## Current status

The tighter packed bound charges smaller factorials only against the leftover tail digits. Leading value `7` is closed. The remaining cases are `LargeRemainderResidualTight`, for leading values at least `8`.

Uniform cutoffs reduce that claim to `LargeRemainderMiddleBand`. The tail-length lower bound, the multiplicity bounds, and the remainder interval reduce the middle band to `LargeRemainderMiddleBandTight`.

## Next check

Prove `LargeRemainderMiddleBandTight`, comparing the remaining remainder with the blocks of value `M - 1` and the prefix window.
