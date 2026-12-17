# Examination 23: Two-block palindromic leading witnesses

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Bound and prove finiteness for short-trailing two-block palindromic witnesses.

## Question

Does a two-block palindromic leading-largest witness have a bounded leading value when the trailing block is no longer than the leading block?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/22-bounded-block-length.md`: members whose blocks have bounded length are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md`: palindromic leading-largest members with leading value at most `9` are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`: equal block lengths on a palindrome make the last block the reverse of the first.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: local declarations for `leading_block_length_eq_digitLength`, `pow_digitLength_le`, `lt_pow_digitLength`, and `last_block_eq_reverse_first_of_palindrome`
- Mathlib: `Nat.pow_succ`, `Nat.pow_mul`, `Nat.mul_pow`, `Nat.pow_le_pow_left`, `Nat.factorial_succ`, `Nat.le_induction`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Defined: `PalindromicTwoBlockLeadingMembers` is the set of palindromic members with a two-block leading-largest witness.
- Verified: a two-block witness satisfies `n = M! + T!`.
- Verified: `M! ≤ n` for such a witness.
- Verified: if the trailing block is at most as long as the leading block, then `digitLength n ≤ 2 * digitLength M`.
- Verified: `10 ^ digitLength M ≤ 10 * M` for `M ≠ 0`.
- Verified: `digitLength n ≤ 2 * digitLength M` implies `n < 100 * M ^ 2`.
- Verified: `100 * M ^ 2 ≤ M!` for every `M ≥ 7`.
- Verified: a two-block palindromic leading-largest witness whose trailing block is at most as long as the leading block has `M ≤ 6`.
- Defined: `PalindromicTwoBlockShortTrailingMembers`.
- Verified: those members are finite.
- Verified: if the two blocks have equal length, the last block is the reverse of the first, and the trailing value equals `digitReversal M`.
- Verified: an equal-length two-block palindromic leading-largest witness has `M ≤ 6`.
- Defined: `PalindromicTwoBlockEqualLengthMembers`.
- Verified: those members are finite.
- Named and proved: `PalindromicTwoBlockLongTrailingConstrained` records that a longer trailing block still satisfies `n = M! + T!` and, when its length is at least `digitLength M`, `digitReversal M ≤ T`.
- If the trailing block is longer than the leading block, the digit-length upper bound grows with the trailing length, so these constraints do not bound `M`.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite` remain unproved.
- Finiteness of these subclasses does not imply finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of a two-block palindromic witness whose trailing block is longer than the leading block.
- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10` and at least three blocks.
- Decide `PalindromicMembersFinite`.
