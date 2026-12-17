# Examination 03: Below-modulus constraints and the large-sum case

- Session: 2026-12-13T2110-trailing-surviving-sum
- Date: 2026-12-13T21:10:00+00:00
- Areas: number-theory, factorials, combinatorics
- Request: Record the constraints on a surviving sum that stays below the modulus, and the remaining large-sum case.

## Question

What does a below-modulus surviving sum force, and what remains for the large-sum case?

## Prior notes consulted

- `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/03-nonpalindromic-trailing-bound.md`: the trailing block does not contribute to the surviving sum, that sum is nonzero, and a below-modulus sum bounds the trailing value by the surviving count times `(5 * digitLength T - 1)!`.
- `Research/sessions/2026-12-13T2110-trailing-surviving-sum/examinations/01-below-modulus-counterexample.md`: `145` realizes the large-sum case.

## Evidence

- Sources inspected: `Project/A182478/TrailingSurvivingSum.lean`, `Project/A182478/NonPalindromicTrailing.lean`
- Searches: `survivingFactorialSum_le`, `surviving_value_lt_of_not_dvd`, `trailing_block_dvd_of_five_le`
- Commands: `just check` succeeded

## Findings

- When `T ≥ 5`, the trailing block does not contribute to the surviving sum. Verified by `trailing_block_not_surviving_of_five_le`.
- When `T ≥ 5`, the surviving sum is nonzero, including when it is below the modulus. Verified by `survivingFactorialSum_ne_zero_of_below`.
- Every surviving factorial is at most the surviving sum. If that sum is below the modulus, every surviving factorial is less than `10 ^ digitLength T`. Verified by `surviving_factorial_lt_modulus_of_below`.
- The number of surviving blocks is at most the surviving sum, because every factorial is at least `1`. If the sum is below the modulus, that count is less than the modulus. Verified by `surviving_count_lt_modulus_of_below`.
- If `digitLength T = 1`, every surviving block has value at most `4`. Verified by `surviving_value_le_four_of_digitLength_one`.
- If `digitLength T = 1` and the sum is below the modulus, no surviving block has value `4`, because `4! = 24` is at least `10`. Verified by `surviving_value_ne_four_of_digitLength_one_below`.
- These constraints do not bound the surviving count independently of `T`, so they do not prove `TrailingSurvivingSumBelowModulusBoundedFromTen`.
- The large-sum case remains `TrailingSurvivingSumLargeFromTen`. The witness `145` shows that this case is inhabited, with trailing value `5`, which is already at most `9`.
- The remaining gap is a bound on the below-modulus sums for `T ≥ 10`, together with a bound on the large-sum case for `T ≥ 10`.

## Literature step map

Not applicable.

## Ideas generated

- Remaining large-sum case — `Research/ideas/trailing-bounds/trailing-surviving-sum.md`

## Open points

- Bound the below-modulus surviving sums for trailing values at least `10`.
- Bound the trailing value when `T ≥ 10` and the surviving sum is at least the modulus.
