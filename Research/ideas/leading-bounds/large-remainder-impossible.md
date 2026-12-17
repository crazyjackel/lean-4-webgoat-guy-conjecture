# Idea: Large remainder impossible

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md`

## Statement

A remainder at least as large as the trailing place value cannot occur once the digit length is at most `2 * M^2 + 2`.

In Lean this is `LargeRemainderCannotChangeLeadingDigits`. The earlier implication `LargeRemainderImpossible` remains as a coarser statement of the same route.

## Motivation

If the remainder is smaller than the place value, the leading value is the leading part of `m * M!` or one more. The current upper bound `R ≤ D * (M - 1)!` can exceed `M! / (M + 1)`, so it does not force the remainder below the place value.

## Current status

The remainder is at most the tail length times `(M - 1)!`. That bound excludes large remainders for leading values `2` through `6`. For leading values at least `3`, the remainder is also at most the packed bound from blocks of value `M - 1`.

The claim is not proved. It follows from `LargeRemainderResidual`, from `LargeRemainderResidualTight`, from `LargeRemainderMiddleBand`, and from `LargeRemainderMiddleBandTight`. Leading value `7` is excluded, and the remaining cases have leading value at least `8` and lie in the middle tail band.

## Next check

The large-remainder obstruction for a leading placement in `S(factorial, +, 10)` reduces to `LargeRemainderMiddleBandTight`.
