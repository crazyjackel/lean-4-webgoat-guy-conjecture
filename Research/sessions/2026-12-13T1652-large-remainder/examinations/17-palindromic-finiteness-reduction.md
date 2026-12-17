# Examination 17: Palindromic finiteness reduction

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, lean-formalization
- Request: Demonstrate the finiteness of palindromic block factorions.

## Question

Which bounds imply finiteness of the palindromic members and of the palindromic edge classes?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`: fixed digit lengths and fixed edge values give finite palindromic slices. The suffix constraints do not bound the leading or trailing value.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`
- Searches: local declarations for `PalindromicLeadingLargestMembers`, `PalindromicTrailingLargestMembers`, and `PalindromicEdgeTransfer`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Named: `PalindromicLeadingValueBounded` says that leading values of palindromic leading-largest witnesses are bounded.
- Named: `PalindromicTrailingValueBounded` says that trailing values of palindromic trailing-largest witnesses are bounded.
- Named: `PalindromicDigitLengthBounded` says that palindromic members have bounded digit length.
- Verified: `PalindromicLeadingValueBounded` implies that palindromic leading-largest members are finite.
- Verified: `PalindromicTrailingValueBounded` implies that palindromic trailing-largest members are finite.
- Verified: `PalindromicDigitLengthBounded` implies `PalindromicMembersFinite`.
- Verified: if both palindromic edge classes are finite, their union is finite.
- Verified: if `PalindromicEdgeTransfer` holds and one palindromic edge class is finite, the other palindromic edge class is finite.
- Verified: if palindromic leading values are bounded, the palindromic leading-largest members that have a digit-palindromic-block witness are finite, and those members belong to the palindromic trailing-largest class.
- The reversed suffix of `M` and the shared last-digit constraints do not give a uniform bound on the leading value of a palindromic leading-largest witness.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite` remain unproved.
- Finiteness of the palindromic subclass does not imply finiteness of either full edge class. The non-palindromic members remain.
- `LeadingLargestFinite`, `TrailingLargestFinite`, `LeadingValueBounded`, `TrailingValueBounded`, `FiniteSequence`, and `InfiniteSequence` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- Prove `PalindromicLeadingValueBounded` or `PalindromicTrailingValueBounded`.
- Prove `PalindromicDigitLengthBounded`.
- Decide `PalindromicMembersFinite`.
