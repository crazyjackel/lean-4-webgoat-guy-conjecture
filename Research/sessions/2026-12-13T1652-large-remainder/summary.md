# Session summary: 2026-12-13T1652-large-remainder

## Examinations

- [01: Tail-length remainder bound](examinations/01-tail-remainder-bound.md) — the remainder is at most the tail length times `(M - 1)!`, and large remainders are impossible for leading values `2` through `6`
- [02: Packed remainder bound and residual comparison](examinations/02-packed-remainder-residual.md) — digit packing bounds the remainder, and the remaining comparison is `LargeRemainderResidual`

## Areas touched

- combinatorics
- factorials
- number-theory
- lean-formalization
- computation
- mathlib

## Ideas

- Large remainder impossible
- Large remainder residual

## Carry forward

- `LargeRemainderCannotChangeLeadingDigits` follows from `LargeRemainderResidual`.
- The residual cases have leading value at least `7`, a tail bound at least as large as the place value, a prefix window that can contain `M!`, and a packed bound at least as large as the place value.
- `LeadingValueBounded` and `LeadingLargestFinite` remain open.
