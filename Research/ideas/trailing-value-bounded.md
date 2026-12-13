# Idea: Trailing value bounded

- Status: active
- Areas: combinatorics, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`

## Statement

The trailing block value is bounded on trailing-largest witnesses.

In Lean this is `TrailingValueBounded`. If it holds, then `TrailingLargestFinite` holds.

## Motivation

Each fixed trailing-value slice is finite. A bound on the trailing value therefore makes the trailing-largest class finite.

Trailing values at most `9` are bounded by `9`. The surviving sum need not stay below the modulus: `145` has surviving sum `25` at modulus `10`. `TrailingValueBounded` follows from a bound on the below-modulus sums for `T ≥ 10` and a bound on the large-sum case for `T ≥ 10`. Both claims remain open.

## Next check

Bound the below-modulus surviving sums for trailing values at least `10`, and bound the trailing value when `T ≥ 10` and the surviving sum is at least the modulus.
