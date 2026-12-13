# Idea: Trailing modular bound

- Status: active
- Areas: number-theory, factorials
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`

## Statement

The modular constraints on the trailing digits bound the trailing value of a trailing-largest witness.

In Lean this is `TrailingModularBound`. If it holds, then `TrailingValueBounded` holds, and therefore `TrailingLargestFinite` holds.

## Motivation

The trailing value equals `n % 10^L`. Factorials of values at least `5` vanish modulo `10`, and larger factorials vanish modulo higher powers of `10`. The surviving factorial sum therefore determines the trailing residue.

## Current status

For trailing value at least `5`, the trailing value equals the surviving sum modulo `10^(digitLength T)`. If that sum is smaller than the modulus, the trailing value equals the surviving sum. The reconstruction does not by itself bound the trailing value.

If the surviving sum is below the modulus and that sum is bounded, then `TrailingModularBound` holds. If the below-modulus sum is bounded and the large case has bounded trailing values, then `TrailingModularBound` holds.

`TrailingSurvivingSumBelowModulus` is false, by the witness `145`. Trailing values at most `9` are bounded by `9`. `TrailingModularBound` follows from `TrailingSurvivingSumBelowModulusBoundedFromTen` and `TrailingSurvivingSumLargeFromTen`. Both claims remain open, so `TrailingModularBound` is not claimed.

## Next check

Bound the below-modulus surviving sums for trailing values at least `10`, and bound the trailing value when `T ≥ 10` and the surviving sum is at least the modulus.
