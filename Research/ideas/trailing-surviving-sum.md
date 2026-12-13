# Idea: Trailing surviving-sum cases

- Status: active
- Areas: number-theory, factorials
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md`

## Statement

For a trailing-largest witness with trailing value at least `5`, the surviving factorial sum at modulus `10^(digitLength T)` determines the trailing value. If that sum is smaller than the modulus, the trailing value equals the sum. If that sum is at least the modulus, the trailing value equals the sum modulo `10^(digitLength T)`.

The remaining claims are `TrailingSurvivingSumBelowModulus`, `TrailingSurvivingSumBounded`, and `TrailingSurvivingSumLarge`. If the surviving sum is below the modulus and that sum is bounded, then `TrailingModularBound` holds. If the below-modulus sum is bounded and the large case has bounded trailing values, then `TrailingModularBound` holds.

## Motivation

The modular constraints recover the trailing value. A bound on the recovered value would bound the trailing value and make the trailing-largest class finite.

## Next check

Bound the surviving sum below the modulus, and bound the trailing value when the surviving sum is at least the modulus.
