# Idea: Large remainder impossible

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md`

## Statement

A remainder at least as large as the trailing place value cannot occur once the digit length is at most `2 * M^2 + 2`.

In Lean this is `LargeRemainderCannotChangeLeadingDigits`. The earlier implication `LargeRemainderImpossible` remains as a coarser statement of the same route.

## Motivation

If the remainder is smaller than the place value, the leading value is the leading part of `m * M!` or one more. The current upper bound `R ≤ D * (M - 1)!` can exceed `M! / (M + 1)`, so it does not force the remainder below the place value.

## Next check

Compare the actual remainder with `10^(D - L)` more carefully than the crude bound `D * (M - 1)!`.
