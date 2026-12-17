# Examination 25: Two-block palindromic leading finiteness

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Prove that palindromic two-block leading-largest members are finite.

## Question

Are the palindromic two-block leading-largest members finite?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md`: a longer-trailing two-block palindromic leading-largest witness has leading value at most `99`, and those members are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md`: a short-trailing two-block palindromic leading-largest witness has leading value at most `6`, and those members are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md`: palindromic leading-largest members of bounded leading value are finite.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`
- Searches: local declarations for `palindromicLeading_finite_of_value_le`, `two_block_leading_value_le_six_of_short_trailing`, and `PalindromicTwoBlockLeadingMembers`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Verified: every member of `PalindromicTwoBlockLeadingMembers` has leading value at most `99`. A trailing block at most as long as the leading block gives `M ≤ 6`, and a longer trailing block gives `M ≤ 99`.
- Verified: `PalindromicTwoBlockLeadingMembers` is finite, using the finite slices for leading values at most `99`.
- Verified: `palindromicTwoBlockLeadingFinite` proves `PalindromicTwoBlockLeadingFinite`.
- This finiteness applies to the two-block palindromic leading-largest subclass. Witnesses with at least three blocks remain outside this bound.
- Finiteness of this two-block subclass does not prove finiteness of either full edge class, and does not prove finiteness of all palindromic members.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, `PalindromicMembersFinite`, `LeadingLargestFinite`, and `TrailingLargestFinite` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10` and at least three blocks.
- Decide `PalindromicMembersFinite`.
- Decide `LeadingLargestFinite` and `TrailingLargestFinite`.
