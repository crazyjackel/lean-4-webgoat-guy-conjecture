# Session summary: 2026-12-13T2110-trailing-surviving-sum

## Examinations

- [01: Below-modulus counterexample](examinations/01-below-modulus-counterexample.md) — `145` has surviving sum `25` at modulus `10`, so the below-modulus universality claim is false
- [02: Reduction to trailing values at least 10](examinations/02-reduction-from-ten.md) — the remaining bounds are the below-modulus sums and the large-sum case for `T ≥ 10`
- [03: Below-modulus constraints and the large-sum case](examinations/03-below-modulus-constraints.md) — a below-modulus sum bounds each surviving factorial and the surviving count by the modulus, and the large-sum case remains open for `T ≥ 10`

## Areas touched

- number-theory
- factorials
- combinatorics
- lean-formalization
- mathlib

## Ideas

- Trailing surviving-sum cases
- Trailing modular bound
- Trailing value bounded
- Trailing-largest members are finite
- Non-palindromic trailing-largest finiteness

## Carry forward

- `TrailingSurvivingSumBelowModulus` and `NonPalindromicTrailingSurvivingSumBelowModulus` are false, by the witness `145`.
- Trailing values at most `9` are bounded by `9`.
- `TrailingValueBounded` follows from `TrailingSurvivingSumBelowModulusBoundedFromTen` and `TrailingSurvivingSumLargeFromTen`. Both claims remain open, so the trailing-value bound is not claimed.
- A below-modulus surviving sum is nonzero, excludes the trailing block when `T ≥ 5`, and keeps every surviving factorial and the surviving count below the modulus.
- `TrailingLargestFinite` and `TrailingModularBound` are not claimed.
