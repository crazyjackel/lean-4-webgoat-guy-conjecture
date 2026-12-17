# Examination 24: Longer-trailing two-block palindromic witnesses

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Bound the leading value of longer-trailing two-block palindromic witnesses.

## Question

Does a two-block palindromic leading-largest witness whose trailing block is longer than the leading block have a bounded leading value?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md`: short-trailing two-block witnesses have leading value at most `6`. A longer trailing block left the leading value unbounded by the constraints then available.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md`: a trailing block at least as long as `digitLength M` has value congruent to `digitReversal M` modulo `10 ^ digitLength M`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`: a product of distinct positive factors at most `M` divides `M!`, and coprime powers of `2` and `5` combine into a power of `10`.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/EdgeLink.lean`
- Searches: local declarations for `blockValue_le_of_leading_largest`, `blockValue_le_one_of_leading_one`, `suffix_value_eq_digitReversal_of_palindromic_leading`, `trailing_mod_eq_digitReversal_of_length_ge`, `leading_block_eq_decimalDigits`, and `ten_dvd_factorial_of_five_le`
- Mathlib: `Nat.digits_ofDigits`, `Nat.digits_zero_of_eq_zero`, `Nat.ofDigits_lt_base_pow_length`, `Nat.digits_length_le_iff`, `Finset.prod_dvd_prod_of_subset`, `Finset.prod_image`, `Nat.Coprime.pow`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, `Nat.dvd_factorial`, `Nat.digits_def'`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Verified: a two-block truncation has digit length at least `2`.
- Verified: a two-block leading-largest witness cannot have leading value `1`. Every other block value is then `0` or `1`, so `n ≤ 2`, while two nonempty blocks need at least two digits.
- Verified: the trailing value of a two-block palindromic member is nonzero. A trailing block of value `0` ends in `0`, and a palindrome does not end in `0`.
- Verified: if the leading value `M` is at least `2`, the trailing value `T` of a two-block leading-largest witness satisfies `T ≤ M`.
- Verified: a two-block palindromic leading-largest witness has `M ≥ 2`.
- Defined: `PalindromicTwoBlockLongTrailingMembers` is the set of palindromic two-block leading-largest members whose trailing block is longer than the leading block.
- Verified: in that case `digitLength M < c.length`, so `digitLength M ≤ c.length`.
- Verified: if `M ≥ 2`, then `T < 10 ^ digitLength M`, and therefore `T = digitReversal M`.
- Verified: `n = M! + (digitReversal M)!`.
- Verified: a block of nonzero value `T` and length `L` is the decimal digits of `T`, padded on the left with zeros to length `L`.
- Verified: `digitLength M ≤ M / 5` for `M ≥ 100`, using `M ≥ 10 ^ (digitLength M - 1)` and `5 * digitLength M ≤ 10 ^ (digitLength M - 1)` once the digit length is at least `2`.
- Verified: `M!` is divisible by `10 ^ digitLength M` when `M ≥ 100`, using the multiples `5, 10, ..., 5 * digitLength M` and `2, 4, ..., 2 * digitLength M`.
- Verified: if `M ≥ 10`, then `10 ∣ M!`, so the last digit of `n` is `T! % 10`. A last digit of `0` is impossible for a palindrome, so `T ≤ 4`.
- Verified: if `M ≥ 100`, then `n % 10 ^ digitLength M = T!`, and this residue equals `digitReversal M = T`. Hence `T! = T`, so `T = 1` or `T = 2`.
- Verified: `digitReversal M = 1` implies `M = 10 ^ k` for some `k`, and `digitReversal M = 2` implies `M = 2 * 10 ^ k` for some `k`.
- Verified: if `M = 10 ^ k` with the longer trailing block and `M ≥ 100`, the digits are `1`, then zeros, then `1`, so `n = 10 ^ r + 1` for `r = k + (c.length - 1) + 1`. Then `M!` is a power of `10`, which is impossible because `M ≥ 100` makes `M!` divisible by `3`.
- Verified: if `M = 2 * 10 ^ k` with the longer trailing block and `M ≥ 100`, the digits are `2`, then zeros, then `2`, so `M! = 2 * 10 ^ r`. This is impossible because `M ≥ 100` makes `M!` divisible by `3`.
- Verified: a longer-trailing two-block palindromic leading-largest witness cannot have `M ≥ 100`.
- Verified: such a witness has `M ≤ 99`.
- Verified: `PalindromicTwoBlockLongTrailingMembers` is finite, using the finite slices for leading values at most `99`.
- This bound applies to the longer-trailing two-block subclass. It does not bound the leading value of a palindromic witness with at least three blocks.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`

## Open points

- Prove that palindromic two-block leading-largest members are finite.
- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10` and at least three blocks.
- Decide `PalindromicMembersFinite`.
