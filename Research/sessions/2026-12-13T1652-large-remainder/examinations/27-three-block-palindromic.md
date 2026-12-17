# Examination 27: Three-block palindromic leading witnesses

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Develop the three-block palindromic leading-largest case far enough to bound or classify those witnesses.

## Question

Which three-block palindromic leading-largest witnesses have a bounded leading value, and what remains for the whole three-block class?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md`: palindromic two-block leading-largest members are empty.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md`: for `M ≥ 100`, `10 ^ digitLength M` divides `M!`, and the last `digitLength M` digits of a palindromic leading-largest member are the reverse of the digits of `M`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md`: if the trailing block length equals `digitLength M`, then the trailing value equals `digitReversal M`.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`
- Searches: local declarations for `trailing_mod_eq_digitReversal_of_length_ge`, `suffix_value_eq_digitReversal_of_palindromic_leading`, and `ten_pow_dvd_factorial_of_ge_hundred`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Verified: `PalindromicThreeBlockLeadingMembers` is the set of palindromic members with a three-block leading-largest witness.
- Verified: `middleFactorialSum` sums the factorials of a list of blocks, and a singleton middle block contributes `U!`.
- Verified: a three-block witness satisfies `n = M! + U! + T!`.
- Verified: a three-block palindromic leading-largest witness has `M ≥ 2`, trailing value nonzero, and, when `M ≥ 2`, middle value and trailing value at most `M`.
- Verified: such a witness satisfies `n ≤ 3 * M!`.
- Verified: if the trailing block is at least as long as the leading block, then `T = digitReversal M`.
- Verified: if the first and last blocks have equal length, the last block is the reverse of the first, and `T = digitReversal M`.
- Verified: if `M ≥ 10`, then the middle value and the trailing value cannot both be at least `5`, because the last digit would be `0`.
- Verified: if `M ≥ 100`, then `U! + T! ≡ digitReversal M (mod 10 ^ digitLength M)`. The trailing-length hypothesis is not needed for this residue, because the last `digitLength M` digits of a palindromic leading-largest member are already the reverse of the digits of `M`.
- Verified: if `M ≥ 100`, the trailing block has length `digitLength M`, and `T! % 10 ^ digitLength M = T`, then `10 ^ digitLength M` divides `U!`. The factorial congruence is required: `U! + T! ≡ T` gives divisibility of `U!` when `T!` is congruent to `T`.
- Verified: if `M ≥ 100` and both the middle value and the trailing value are at least `5 * digitLength M`, then `digitReversal M = 0`, which is impossible. The trailing-length hypothesis is not needed for this contradiction.
- Verified: if the middle value is at most `4`, the trailing block has length `digitLength M`, `M ≥ 100`, and `10 ^ digitLength M` divides `U!`, then `U! ≤ 24`, which is impossible because a positive multiple of `10 ^ digitLength M` is at least `1000`. Such a witness therefore has `M ≤ 99`, and those members are finite.
- Verified: if the middle block and the trailing block are each at most as long as the leading block, then `digitLength n ≤ 3 * digitLength M`, so `n < 1000 * M ^ 3`. Since `n ≥ M!` and `1000 * M ^ 3 ≤ M!` for `M ≥ 12`, the leading value is at most `11`, and those members are finite. The same bound holds when the middle block does not start with zero, and also without that restriction.
- Verified: if the trailing block is at least as long as the leading block and both the middle value and the trailing value are at most `4`, then `M ≥ 100` is impossible. In that case `T = digitReversal M` and `U! + T! ≤ 48`, which is smaller than `10 ^ digitLength M`, so `U! + T! = T`. That equality contradicts `T ≤ T!` and `1 ≤ U!`. Such a witness therefore has `M ≤ 99`, and those members are finite.
- The remaining three-block cases do not yet give a bound on `M`. Finiteness of `PalindromicThreeBlockLeadingMembers` follows from `PalindromicThreeBlockLeadingValueBounded`. That claim remains unproved, and finiteness of all three-block members is not claimed.
- Witnesses with at least four blocks remain outside the three-block result. The next step is the n-block case.
- These subclass results do not prove finiteness of all palindromic members, and do not prove finiteness of either full edge class.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, `PalindromicMembersFinite`, `LeadingLargestFinite`, and `TrailingLargestFinite` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of the remaining three-block palindromic leading-largest witnesses, or carry the same sum and residue lemmas to the n-block case.
- Decide `PalindromicThreeBlockLeadingValueBounded`.
- Decide `PalindromicMembersFinite`.
