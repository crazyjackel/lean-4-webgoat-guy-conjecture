# Examination 01: Non-palindromic leading-largest split

- Session: 2026-12-13T2036-nonpalindromic-leading
- Date: 2026-12-13T20:36:09+00:00
- Areas: combinatorics, number-theory, lean-formalization
- Request: Assuming palindromic leading-largest members are finite, begin the formalization that the non-palindromic leading-largest members are finite.

## Question

Which parts of non-palindromic leading-largest finiteness can be proved from the current definitions, and how does finiteness of the palindromic leading-largest class enter that argument?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-largest-finite.md`: each fixed leading-value slice is finite, and a bound on the leading value implies `LeadingLargestFinite`. A palindromic leading-value bound does not bound a non-palindromic witness.
- `Research/ideas/leading-bounds/leading-value-bounded.md`: the equal-length case has leading value at most `2`, and the remaining case is a witness longer than its leading block.
- `Research/ideas/leading-bounds/leading-part-bounded.md`: if the remainder is below the place value, the leading value equals the leading part of `m * M!` or one more.
- `Research/ideas/membership-classes/palindromic-members-finite.md`: palindromic leading-largest finiteness is a separate open claim.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`: equal-length leading-largest members are finite, and longer witnesses split by remainder size.

## Evidence

- Sources inspected: `Project/A182478/LeadingLargest.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LargeRemainder.lean`, `Project/A182478/PivotClass.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/Palindromic/Basic.lean`, `Project/A182478/NonPalindromicLeading.lean`
- Searches: local declarations for `LeadingLargestMembers`, `PalindromicLeadingLargestMembers`, `LeadingLargestWithValue`, `leading_value_le_two_of_single_block`, and `singleBlock_eq_one_or_two`
- Commands: `just check-file Project/A182478/NonPalindromicLeading.lean` succeeded; `just check` succeeded

## Findings

- Defined: `NonPalindromicLeadingLargestMembers` is the set of leading-largest members with `digitReversal n ≠ n`.
- Defined: `NonPalindromicLeadingLargestWithValue M`, `NonPalindromicLeadingLargestFinite`, and `NonPalindromicLeadingValueBounded`.
- Verified: the palindromic and non-palindromic leading-largest classes are disjoint, and their union is `LeadingLargestMembers`.
- Verified: `LeadingLargestFinite` holds if and only if both parts are finite.
- Verified: if `PalindromicLeadingLargestMembers` is finite, then `LeadingLargestFinite` holds if and only if the non-palindromic class is finite. This is `leadingLargestFinite_iff_nonPalindromic_of_palindromic`.
- Verified: each non-palindromic leading-value slice is finite, as a subset of `LeadingLargestWithValue M`.
- Verified: `NonPalindromicLeadingValueBounded` implies `NonPalindromicLeadingLargestFinite`.
- Verified: `LeadingValueBounded` implies `NonPalindromicLeadingValueBounded`, and therefore implies non-palindromic leading-largest finiteness.
- Verified: an equal-length leading-largest witness forces the member to be `1` or `2`. Both are palindromes, so `EqualLengthNonPalindromicLeadingLargestMembers` is empty.
- Verified: a non-palindromic leading-largest member is not a single-block member, because single-block members equal `1` or `2`.
- Verified: every non-palindromic leading-largest member has a witness longer than its leading block. The non-palindromic class equals `LongerNonPalindromicLeadingLargestMembers`.
- Verified: the longer non-palindromic members split into the small-remainder and large-remainder subclasses.
- Named: `NonPalindromicLeadingPartBounded` bounds non-palindromic leading values when the remainder is below the place value.
- Named: `NonPalindromicPrefixWindowLargeRemainderBounded` bounds non-palindromic leading values when the witness is longer than its leading block and the remainder reaches the place value.
- Verified: `LeadingPartBounded` implies `NonPalindromicLeadingPartBounded`.
- Verified: `LargeRemainderCannotChangeLeadingDigits` implies `NonPalindromicPrefixWindowLargeRemainderBounded`, with bound `1`.
- Verified: the small-remainder bound and the large-remainder bound together imply `NonPalindromicLeadingValueBounded`, and therefore imply non-palindromic leading-largest finiteness.
- Verified: if the palindromic leading-largest class is finite and `NonPalindromicLeadingValueBounded` holds, then `LeadingLargestFinite` holds.
- The assumption that the palindromic leading-largest class is finite does not by itself prove that the non-palindromic class is finite. Palindromicity is a property of `n`, and a palindromic leading-value bound does not bound a non-palindromic witness.
- `NonPalindromicLeadingPartBounded`, `NonPalindromicPrefixWindowLargeRemainderBounded`, `NonPalindromicLeadingValueBounded`, and `NonPalindromicLeadingLargestFinite` remain unproved as unconditional claims.
- Computational evidence only: among the 53 terms listed by OEIS A182478, a search of witnessing truncations found leading-largest witnesses only for `1` and `2`, both palindromes. The Lean proofs do not depend on this check.

## Literature step map

Not applicable.

## Ideas generated

- Non-palindromic leading-largest finiteness — `Research/ideas/membership-classes/nonpalindromic-leading-largest-finite.md`

## Open points

- Prove `NonPalindromicLeadingPartBounded`, or prove `LeadingPartBounded`.
- Prove `NonPalindromicPrefixWindowLargeRemainderBounded`, or prove `LargeRemainderCannotChangeLeadingDigits`.
- Bound the non-palindromic leading value, then apply `nonPalindromicLeadingLargestFinite_of_leadingValueBounded`.
- If the palindromic leading-largest class is finite and the non-palindromic leading values are bounded, apply `leadingLargestFinite_of_palindromic_and_nonPalindromicBound`.
