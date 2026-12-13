# Idea: Large remainder residual

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`

## Statement

A remainder at least as large as the trailing place value cannot occur when the leading value is at least `7`, the tail bound is at least the place value, `M!` is smaller than `(M + 1)` times the place value, and the packed remainder bound is at least the place value.

In Lean this is `LargeRemainderResidual`. If it holds, then `LargeRemainderCannotChangeLeadingDigits` holds.

## Motivation

The tail-length bound already excludes leading values `2` through `6`. The packed bound excludes the cases where that bound stays below the place value. The remaining cases still need a comparison that uses the digits of the witness.

## Next check

Compare the residual remainder with the digits required by the prefix window, starting from the cases where the packed bound is close to the place value.
