# Examination 19: Palindromic one-digit-block witnesses

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Advance palindromic block-factorion finiteness.

## Question

Are palindromic members with a one-digit-block witness finite, and do those witnesses transfer between the edge classes?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md`: palindromic leading-largest members are finite if and only if the members with leading value at least `10` are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md`: palindromic witnesses whose blocks are digit palindromes transfer between the edge classes.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: local declarations for `digitBound`, `linear_lt_ten_pow_of_ge`, `blocks_length_le_digits`, and `trailing_of_palindromic_leading`
- Mathlib: `Nat.factorial_le`, `Nat.pow_le_pow_right`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Defined: `OneDigitBlocks` means that every block has length `1`.
- Verified: every one-digit block is a digit palindrome.
- Verified: if every block has length `1`, then `n ≤ digitLength n * 9!`.
- Verified: this bound makes the digit length smaller than `digitBound (9!)`.
- Verified: `OneDigitBlockMembers` is finite.
- Verified: palindromic members with a one-digit-block witness form a finite set.
- Verified: a palindromic member with a one-digit-block leading-largest witness also has a trailing-largest witness.
- Verified: a palindromic member with a one-digit-block trailing-largest witness also has a leading-largest witness.
- Verified: palindromic leading-largest members with a one-digit-block witness are finite, and the corresponding trailing-largest members are finite.
- The reversed suffix of `M` and the last-two-digit residue do not give a uniform bound on the leading value of a palindromic leading-largest witness with `M ≥ 10`.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite` remain unproved.
- Finiteness of the palindromic subclass does not imply finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10`.
- Decide `PalindromicMembersFinite`.
