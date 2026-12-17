# Examination 22: Members with bounded block length

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, lean-formalization, mathlib
- Request: Advance palindromic block-factorion finiteness by proving finiteness for witnesses with bounded block length.

## Question

Are members whose witnessing blocks all have length at most a fixed `L` finite, and does that bound the leading value of such a witness?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md`: one-digit-block members satisfy `n ≤ digitLength n * 9!` and form a finite set.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md`: the uniform bound on palindromic leading values at least `10` remains open.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: local declarations for `blocks_length_le_digits`, `sum_map_le_length_mul`, `digitBound`, and `linear_lt_ten_pow_of_ge`
- Mathlib: `Nat.ofDigits_lt_base_pow_length`, `Nat.pow_le_pow_right`, `Nat.factorial_le`, `Nat.le_pred_of_lt`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Defined: `BlocksOfLengthAtMost L` means that every block has length at most `L`.
- Verified: a block of length at most `L` has value less than `10 ^ L`.
- Verified: such a block has factorial at most `(10 ^ L - 1)!`.
- Verified: a witness whose blocks all have length at most `L` satisfies `n ≤ digitLength n * (10 ^ L - 1)!`.
- Verified: the digit length of such a member is smaller than `digitBound ((10 ^ L - 1)!)`.
- Defined: `BoundedBlockLengthMembers L`.
- Verified: `BoundedBlockLengthMembers L` is finite.
- Defined: `PalindromicBoundedBlockLengthMembers L`.
- Verified: `PalindromicBoundedBlockLengthMembers L` is finite.
- Verified: a leading-largest witness with blocks of length at most `L` has leading value less than `10 ^ L`.
- Named and proved: `BoundedBlockLengthBoundsLeadingValue` records that bounded block length bounds the leading value of that witness.
- This bounds the leading value only when the block length is bounded. It does not bound `M` for an arbitrary palindromic leading-largest witness.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite` remain unproved.
- Finiteness of this subclass does not imply finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10`.
- Bound the leading value of a two-block palindromic witness whose trailing block is longer than the leading block.
