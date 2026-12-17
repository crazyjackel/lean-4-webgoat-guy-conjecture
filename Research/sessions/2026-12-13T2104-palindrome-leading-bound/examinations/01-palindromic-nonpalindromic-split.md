# Examination 01: Split of the leading-value bound

- Session: 2026-12-13T2104-palindrome-leading-bound
- Date: 2026-12-13T21:05:00+00:00
- Areas: combinatorics, lean-formalization, number-theory
- Request: Prove that palindromic and non-palindromic leading-value bounds together imply `LeadingValueBounded`.

## Question

Can the global leading-value bound be recovered from a palindromic bound and a non-palindromic bound?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-value-bounded.md`: the global bound is assembled from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`, and both inputs remain open.
- `Research/ideas/membership-classes/nonpalindromic-leading-largest-finite.md`: `LeadingValueBounded` implies `NonPalindromicLeadingValueBounded`.
- `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/03-leading-value-downstream.md`: the global bound implies the palindromic leading-value bound.

## Evidence

- Sources inspected: `Project/A182478/LeadingValueBound.lean`, `Project/A182478/NonPalindromicLeading.lean`, `Project/A182478/Palindromic/Suffix.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: definitions of `LeadingValueBounded`, `PalindromicLeadingValueBounded`, and `NonPalindromicLeadingValueBounded`
- Commands: `just check-file Project/A182478/LeadingValueBound.lean` succeeded; `just check` succeeded after the new declarations were added

## Findings

- A member of `LeadingLargestWithValue M` is either a palindrome or not. Verified by the case split on `digitReversal n = n`.
- If the member is a palindrome, `PalindromicLeadingValueBounded` bounds `M`. If it is not, `NonPalindromicLeadingValueBounded` bounds `M`.
- `leadingValueBounded_of_palindromic_and_nonPalindromic` takes both bounds as hypotheses and returns `LeadingValueBounded` with bound `max B C`. Verified by compilation.
- `leadingValueBounded_iff_palindromic_and_nonPalindromic` records the equivalence, using the already proved implications from the global bound. Verified by compilation.
- `LeadingValueBounded` is not claimed, because neither half is proved.
- A palindromic bound alone does not supply the non-palindromic half.

## Literature step map

Not applicable.

## Ideas generated

- Palindrome links to the leading-value bound — `Research/ideas/leading-bounds/palindrome-leading-value-links.md`

## Open points

- `PalindromicLeadingValueBounded` remains open.
- `NonPalindromicLeadingValueBounded` remains open.
