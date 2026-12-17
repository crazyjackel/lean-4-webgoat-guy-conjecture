# Idea: Trailing surviving-sum cases

- Status: active
- Areas: number-theory, factorials
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md`

## Statement

For a trailing-largest witness with trailing value at least `5`, the surviving factorial sum at modulus `10^(digitLength T)` determines the trailing value. If that sum is smaller than the modulus, the trailing value equals the sum. If that sum is at least the modulus, the trailing value equals the sum modulo `10^(digitLength T)`.

## Motivation

The modular constraints recover the trailing value. A bound on the recovered value would bound the trailing value and make the trailing-largest class finite.

## Current status

`TrailingSurvivingSumBelowModulus` is false. The witness `145` with blocks `[[1], [4], [5]]` has trailing value `5` and surviving sum `25` at modulus `10`. The same witness is not a palindrome, so `NonPalindromicTrailingSurvivingSumBelowModulus` is also false. The large-sum case occurs.

Trailing values at most `9` are bounded by `9`. The remaining claims are `TrailingSurvivingSumBelowModulusBoundedFromTen` and `TrailingSurvivingSumLargeFromTen`. Together they imply `TrailingValueBounded`, `TrailingLargestFinite`, and `TrailingModularBound`. Those consequences stay conditional, and the trailing-value bound is not claimed.

If the surviving sum is below the modulus and `T ≥ 5`, the sum is nonzero, the trailing block does not contribute, every surviving factorial is less than the modulus, and the number of surviving blocks is less than the modulus. If `digitLength T = 1`, every surviving block has value at most `4`, and a below-modulus sum excludes value `4`. These constraints do not bound the surviving count independently of `T`.

## Next check

Bound the surviving sum of a trailing-largest witness in `S(factorial, +, 10)` once the trailing value is at least `10`. The example `145` shows the sum can reach the modulus.
