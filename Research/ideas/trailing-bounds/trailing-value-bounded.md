# Idea: Trailing value bounded

- Status: rejected
- Areas: combinatorics, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`

## Statement

The trailing block value is bounded on trailing-largest witnesses.

In Lean this is `TrailingValueBounded`. If it holds, then `TrailingLargestFinite` holds.

## Motivation

Each fixed trailing-value slice is finite. A bound on the trailing value therefore makes the trailing-largest class finite.

Trailing values at most `9` are bounded by `9`. The surviving sum need not stay below the modulus: `145` has surviving sum `25` at modulus `10`.

`not_trailingValueBounded` proves that the trailing block value is unbounded. The trailing construction produces a trailing-largest witness whose trailing value is any integer above the construction threshold.

## Next check

Trailing values of trailing-largest witnesses in `S(factorial, +, 10)` are unbounded. The next placement question is a bound for trailing-largest members that have no Bushuev witness.
