# Examination 20: Palindromic leading and trailing value-bound link

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, lean-formalization, mathlib
- Request: Link the palindromic leading and trailing value bounds, and use trailing constraints to test a bound on leading values at least `10`.

## Question

On the symmetric palindromic subclass, does a bound on the leading value transfer to a bound on the trailing value, and conversely?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/17-palindromic-finiteness-reduction.md`: palindromic edge finiteness follows from a bound on the leading value or the trailing value.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md`: palindromic leading-largest members are finite if and only if the members with leading value at least `10` are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`: symmetric digit-palindromic blocks make the leading value equal the trailing value of the reversed witness.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/LeadingValue.lean`
- Searches: local declarations for `SymmetricBlockLengths`, `leading_value_eq_trailing_value_of_symmetric`, `PalindromicLeadingValueBounded`, and `PalindromicTrailingValueBounded`
- Mathlib: `List.dropLast_append_getLast`, `List.head_map`, `List.getLast_map`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Defined: `PalindromicSymmetricLeadingMembers` is the set of palindromic leading-largest members that have a witness with symmetric block lengths and digit-palindromic blocks.
- Verified: such a witness is trailing-largest, and its leading value equals the trailing value of the reversed witness.
- Verified: the trailing value of the same witness equals its leading value.
- Verified: `PalindromicTrailingValueBounded` bounds the leading value of every member of `PalindromicSymmetricLeadingMembers`.
- Verified: `PalindromicLeadingValueBounded` bounds the trailing value of the reversed witness of every member of `PalindromicSymmetricLeadingMembers`.
- Verified: on this symmetric subclass, a bound on either value gives a bound on the other.
- Defined: `PalindromicTrailingLargestAtLeastTen`.
- Verified: palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite.
- Named: `PalindromicValueBoundsEquivalent` is the claim that `PalindromicLeadingValueBounded` and `PalindromicTrailingValueBounded` are equivalent.
- Verified: the two directions of that equivalence follow from the named claim, and the claim follows from both directions.
- The general equivalence remains a named `Prop`, because a palindromic edge witness need not preserve the value when the blocks are not symmetric digit palindromes.
- Verified: if the symmetric subclass has bounded leading values, those members are finite.
- Verified: `PalindromicTrailingValueBounded` makes `PalindromicSymmetricLeadingMembers` finite.
- Finiteness of this symmetric subclass does not imply finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`

## Open points

- Decide `PalindromicValueBoundsEquivalent` for palindromic witnesses that are not symmetric digit palindromes.
- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10`.
