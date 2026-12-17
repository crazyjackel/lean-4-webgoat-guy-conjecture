# Examination 03: Non-palindromic trailing-largest boundedness

- Session: 2026-12-13T2036-nonpalindromic-leading
- Date: 2026-12-13T20:43:00+00:00
- Areas: combinatorics, number-theory, lean-formalization
- Request: Start work on showing that non-palindromic trailing-largest members are bounded and finite.

## Question

Which partial bounds and finite subclasses of the non-palindromic trailing-largest members can be proved from the current trailing lemmas, and what remains before a uniform bound on the trailing value?

## Prior notes consulted

- `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md`: non-palindromic trailing-largest finiteness follows from `NonPalindromicTrailingValueBounded`. Each fixed trailing-value slice is finite. The remaining gap is a bound on non-palindromic trailing values.
- `Research/ideas/membership-classes/nonpalindromic-trailing-largest-finite.md`: the surviving-sum cases are the route to that bound.
- `Research/ideas/trailing-bounds/trailing-surviving-sum.md`: for trailing value at least `5`, the trailing value equals the surviving sum when that sum is below the modulus.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`: a surviving block for modulus `10^m` has value less than `5 * m`, and the surviving sum is at most the number of surviving blocks times `(5 * m - 1)!`.
- `Research/ideas/trailing-bounds/trailing-largest-finite.md`: a palindromic trailing-value bound does not bound a non-palindromic witness.

## Evidence

- Sources inspected: `Project/A182478/NonPalindromicTrailing.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/Palindromic/Trailing.lean`, Mathlib `Data.Nat.Factorial.Basic`
- Searches: `Nat.factorial_le`, `Nat.factorial_lt_of_lt`, `blockValue_lt_pow_of_length_le`, `boundedBlockLengthMembers_finite`, `survivingFactorialSum_le`, `surviving_value_lt_of_not_dvd`, `ten_pow_digitLength_dvd_factorial`
- Commands: `just check-file Project/A182478/NonPalindromicTrailing.lean` succeeded; `lake build Project` succeeded; `just check` succeeded after `Project.lean` imported `Project.A182478.PivotTree`

## Findings

- Verified: if `T ≥ 2` and `k! ≤ T!`, then `k ≤ T`. This is `le_of_factorial_le_of_two_le`.
- Verified: every block of a trailing-largest witness with trailing value at least `2` has value at most that trailing value.
- Verified: for trailing values `2`, `3`, and `4`, every block value is at most `2`, `3`, and `4` respectively. These slices are finite.
- Verified: a trailing block of length at most `L` has value less than `10 ^ L`.
- Defined: `NonPalindromicTrailingLargestOfTrailingLengthAtMost L`, the non-palindromic trailing-largest members that have a trailing-largest witness whose trailing block has length at most `L`.
- Verified: that subclass is finite, as a subset of the union of the slices with trailing value less than `10 ^ L`.
- Defined: `NonPalindromicTrailingLargestOfOneDigitTrailing`.
- Verified: a one-digit trailing block has value at most `9`, and the one-digit subclass is finite.
- Verified: for `T ≥ 5`, `10 ^ digitLength T` divides `T!`, so the trailing block does not contribute to the surviving factorial sum at modulus `10 ^ digitLength T`.
- Verified: for `T ≥ 5`, that surviving sum is nonzero. If it were zero, it would be below the modulus, and `trailing_eq_surviving_of_lt` would give `T = 0`.
- Verified: for `T ≥ 5`, some block other than the trailing block has value less than `5 * digitLength T`.
- Verified: if the surviving sum is below the modulus and `T ≥ 5`, then `T` equals that sum, so `T` is at most the number of surviving blocks times `(5 * digitLength T - 1)!`.
- Defined: `NonPalindromicTrailingLargestOfBlockLengthAtMost L`.
- Verified: that subclass is finite, as a subset of `BoundedBlockLengthMembers L`.
- A uniform bound on the non-palindromic trailing values was not obtained. The surviving-count estimate still depends on the number of surviving blocks, and that number can grow with the digit length. Non-palindromicity does not bound the trailing value.
- `NonPalindromicTrailingValueBounded` and `NonPalindromicTrailingLargestFinite` remain unproved as unconditional claims.
- The remaining gap is a bound on the trailing value when the trailing block is longer than a fixed length, through the surviving-sum cases.
- `Project/A182478/NonPalindromicTrailing.lean` is 692 lines, under the 2500-line limit. The module uses no `sorry`, no new axioms, and no vacuous placeholders.
- `just check` succeeded: `lake exe mk_all --check` reported "No update necessary", and `lake build Project` completed successfully.

## Literature step map

Not applicable.

## Ideas generated

- Non-palindromic trailing-largest finiteness — updated in `Research/ideas/membership-classes/nonpalindromic-trailing-largest-finite.md`

## Open points

- Bound the trailing value of a non-palindromic trailing-largest witness whose trailing block is longer than a fixed length.
- Bound the number of surviving blocks, or bound the trailing value independently of that number, when the surviving sum is below the modulus.
- Bound the trailing value when the surviving sum is at least the modulus.
- Then apply `nonPalindromicTrailingLargestFinite_of_trailingValueBounded`.
