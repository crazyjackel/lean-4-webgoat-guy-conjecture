# Examination 02: Reduction to trailing values at least 10

- Session: 2026-12-13T2110-trailing-surviving-sum
- Date: 2026-12-13T21:10:00+00:00
- Areas: combinatorics, number-theory, lean-formalization
- Request: Reduce the remaining surviving-sum bounds to trailing values at least `10`.

## Question

Which surviving-sum bounds remain after trailing values at most `9` are set aside?

## Prior notes consulted

- `Research/ideas/trailing-bounds/trailing-value-bounded.md`: a bound on the trailing value implies `TrailingLargestFinite`.
- `Research/ideas/trailing-bounds/trailing-modular-bound.md`: the below-modulus bound and the large-case bound imply `TrailingModularBound`.
- `Research/ideas/membership-classes/nonpalindromic-trailing-largest-finite.md`: the same split applies to the non-palindromic class.

## Evidence

- Sources inspected: `Project/A182478/TrailingSurvivingSum.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/NonPalindromicTrailing.lean`
- Searches: `trailingValueBounded_of_surviving_bounds`, `TrailingSurvivingSumBounded`, `TrailingSurvivingSumLarge`
- Commands: `just check-file Project/A182478/TrailingSurvivingSum.lean` succeeded; `just check` succeeded

## Findings

- A trailing value at most `9` is already at most `9`. Verified by `trailing_value_le_nine_of_le_nine`.
- If the surviving sum is below the modulus and `T ≥ 5`, then `T` equals that sum, so a bound on the sum bounds `T`. This is `trailing_value_le_of_surviving_bounded`.
- `TrailingSurvivingSumBelowModulusBoundedFromTen` names the bound on below-modulus sums for `T ≥ 10`.
- `TrailingSurvivingSumLargeFromTen` names the bound on trailing values at least `10` when the surviving sum reaches the modulus.
- Those two claims imply `TrailingValueBounded`. Verified by `trailingValueBounded_of_belowModulus_and_large_from_ten`.
- The same hypotheses imply `TrailingLargestFinite` and `TrailingModularBound`, still conditionally. Verified by `trailingLargestFinite_of_belowModulus_and_large_from_ten` and `trailingModularBound_of_belowModulus_and_large_from_ten`.
- The corresponding non-palindromic claims imply `NonPalindromicTrailingValueBounded`, `NonPalindromicTrailingLargestFinite`, and `NonPalindromicTrailingModularBound`, still conditionally.
- `TrailingSurvivingSumBounded` implies the restricted below-modulus bound, and `TrailingSurvivingSumLarge` implies the restricted large-case bound.
- `TrailingValueBounded`, `TrailingLargestFinite`, `TrailingModularBound`, `NonPalindromicTrailingValueBounded`, and `NonPalindromicTrailingLargestFinite` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Restricted surviving-sum bounds — `Research/ideas/trailing-bounds/trailing-surviving-sum.md`

## Open points

- Prove `TrailingSurvivingSumBelowModulusBoundedFromTen`.
- Prove `TrailingSurvivingSumLargeFromTen`.
