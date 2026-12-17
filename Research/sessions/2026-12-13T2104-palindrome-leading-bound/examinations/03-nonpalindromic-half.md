# Examination 03: Remaining non-palindromic half

- Session: 2026-12-13T2104-palindrome-leading-bound
- Date: 2026-12-13T21:05:00+00:00
- Areas: combinatorics, number-theory, lean-formalization
- Request: Record the palindrome links and the remaining non-palindromic half.

## Question

What remains after the palindromic links are recorded, and which non-palindromic claims stay open?

## Prior notes consulted

- `Research/ideas/membership-classes/nonpalindromic-leading-largest-finite.md`: non-palindromic finiteness reduces to `NonPalindromicLeadingValueBounded`.
- `Research/ideas/leading-bounds/leading-value-bounded.md`: the global bound remains unproved.
- `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md`: the non-palindromic class splits into the small-remainder case and the large-remainder case.

## Evidence

- Sources inspected: `Project/A182478/LeadingValueBound.lean`, `Project/A182478/NonPalindromicLeading.lean`
- Searches: `NonPalindromicLeadingValueBounded`, `NonPalindromicLeadingPartBounded`, `NonPalindromicPrefixWindowLargeRemainderBounded`
- Commands: `just check` succeeded

## Findings

- The global bound is equivalent to the conjunction of `PalindromicLeadingValueBounded` and `NonPalindromicLeadingValueBounded`. Verified by `leadingValueBounded_iff_palindromic_and_nonPalindromic`.
- The non-palindromic half remains `NonPalindromicLeadingValueBounded`. It follows from the global bound, and it is not proved.
- The non-palindromic small-remainder half remains `NonPalindromicLeadingPartBounded`. Together with `PalindromicLeadingPartBounded`, it implies `LeadingPartBounded`. Neither input is proved.
- The non-palindromic large-remainder half remains `NonPalindromicPrefixWindowLargeRemainderBounded`.
- `PalindromicLeadingValueBounded` alone does not give `LeadingValueBounded`.
- Finiteness of `PalindromicLeadingLargestMembers` does not give `LeadingValueBounded`.
- `PalindromicMembersFinite` does not give `LeadingValueBounded`, because a palindromic member need not be leading-largest, and a leading-largest member need not be a palindrome.
- These links do not prove `LeadingPartBounded` or `LargeRemainderMiddleBandTight`.
- `LeadingValueBounded` and `LeadingLargestFinite` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Remaining non-palindromic half — `Research/ideas/membership-classes/nonpalindromic-leading-largest-finite.md`

## Open points

- Prove `NonPalindromicLeadingValueBounded`, or prove `NonPalindromicLeadingPartBounded` and `NonPalindromicPrefixWindowLargeRemainderBounded`.
- Prove `PalindromicLeadingValueBounded`, including the remaining palindromic tail lengths.
