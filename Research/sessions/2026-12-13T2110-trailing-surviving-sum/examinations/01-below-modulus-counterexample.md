# Examination 01: Below-modulus counterexample

- Session: 2026-12-13T2110-trailing-surviving-sum
- Date: 2026-12-13T21:10:00+00:00
- Areas: number-theory, factorials, lean-formalization
- Request: Advance the trailing surviving-sum cases.

## Question

Does every trailing-largest witness with trailing value at least `5` have surviving sum below `10 ^ digitLength T`?

## Prior notes consulted

- `Research/ideas/trailing-bounds/trailing-surviving-sum.md`: the remaining claims include `TrailingSurvivingSumBelowModulus`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md`: that claim was named and left unproved.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`: for `145`, the last digit matches the small factorial sum.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/TrailingSurvivingSum.lean`, `Project/A182478/NonPalindromicTrailing.lean`
- Searches: `mem_145`, `trailing_largest_145`, `survivingFactorialSum`
- Commands: `just check-file Project/A182478/TrailingSurvivingSum.lean` succeeded; `just check` succeeded

## Findings

- `145` with blocks `[[1], [4], [5]]` is a trailing-largest witness of trailing value `5`. Verified by `mem_trailingLargestWithValue_145`.
- `digitLength 5 = 1`, so the modulus is `10`. Verified by `digitLength_five`.
- The surviving sum is `1! + 4! = 25`, because `5!` is divisible by `10`. Verified by `survivingFactorialSum_145`.
- `25 ≥ 10`, so the sum is not below the modulus. Verified by `trailingSurvivingSum_large_145`.
- `TrailingSurvivingSumBelowModulus` is false. Verified by `not_trailingSurvivingSumBelowModulus`.
- `digitReversal 145 = 541`, so `145` is not a palindrome. Verified by `digitReversal_145_ne`.
- `NonPalindromicTrailingSurvivingSumBelowModulus` is false. Verified by `not_nonPalindromicTrailingSurvivingSumBelowModulus`.
- The large-sum case occurs, so it cannot be dismissed.

## Literature step map

Not applicable.

## Ideas generated

- Trailing surviving-sum cases — `Research/ideas/trailing-bounds/trailing-surviving-sum.md`

## Open points

- Bound the below-modulus surviving sums for trailing values at least `10`.
- Bound the trailing value when the surviving sum is at least the modulus and the trailing value is at least `10`.
