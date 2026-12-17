# Examination 03: Claims that follow from the leading-value bound

- Session: 2026-12-13T2054-leading-value-bound
- Date: 2026-12-13T20:54:00+00:00
- Areas: combinatorics, lean-formalization, number-theory
- Request: Derive the leading-largest consequences of `LeadingValueBounded`.

## Question

Which claims become available once `LeadingValueBounded` is proved, and which remain open?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-largest-finite.md`: a bound on the leading value makes the leading-largest class a finite union of finite slices.
- `Research/ideas/membership-classes/nonpalindromic-leading-largest-finite.md`: `LeadingValueBounded` implies `NonPalindromicLeadingValueBounded`.
- `Research/ideas/membership-classes/remaining-infinite-class.md`: the longer leading-largest members are one remaining infinite candidate.
- `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/02-leading-value-assembly.md`: the bound follows from the two inputs.

## Evidence

- Sources inspected: `Project/A182478/LeadingValueBound.lean`, `Project/A182478/NonPalindromicLeading.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/PivotClass.lean`, `Project/A182478/Palindromic/Suffix.lean`
- Searches: `leadingLargestFinite_of_leadingValueBounded`, `palindromicLeading_finite_of_leading`, `LongerLeadingLargestMembers`
- Commands: `lake build Project.A182478.LeadingValueBound` succeeded; `just check-file` on the new module and `Project.lean` succeeded; `just check` succeeded.

## Findings

- `LeadingValueBounded` implies `LeadingLargestFinite` by `leadingLargestFinite_of_leadingValueBounded`. The conditional form is `leadingLargestFinite_of_leadingPart_and_middleBandTight`.
- The same bound implies `NonPalindromicLeadingValueBounded` and `NonPalindromicLeadingLargestFinite`.
- `LeadingLargestFinite` implies finiteness of `PalindromicLeadingLargestMembers` by `palindromicLeading_finite_of_leading`.
- `LeadingValueBounded` also implies `PalindromicLeadingValueBounded`, because a palindromic leading-largest witness is a leading-largest witness. Verified by `palindromicLeadingValueBounded_of_leadingValueBounded`.
- `LongerLeadingLargestMembers` is a subset of `LeadingLargestMembers`. Verified by `longerLeadingLargestMembers_subset_leading`. A leading-value bound therefore makes the longer leading-largest class finite.
- If the longer leading-largest class is finite, `RemainingInfiniteClass` can hold only through the trailing-largest members outside the leading-largest class, or through the middle-pivot members outside both edge classes. Verified by `remainingInfiniteClass_of_longer_finite`.
- These consequences are proved from `LeadingValueBounded`, or from the two inputs. `LeadingValueBounded` and `LeadingLargestFinite` are not claimed unconditionally.
- `TrailingLargestFinite`, `PalindromicMembersFinite`, `FiniteSequence`, and `InfiniteSequence` are not claimed. Finiteness of the palindromic leading-largest subclass does not prove `PalindromicMembersFinite`, because a palindromic member may have no leading-largest witness.
- `LeadingLargestFinite` does not prove `TrailingLargestFinite`. The edge-finiteness link remains `EdgeFinitenessEquivalent`.

## Literature step map

Not applicable.

## Ideas generated

- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Non-palindromic leading-largest finiteness — `Research/ideas/membership-classes/nonpalindromic-leading-largest-finite.md`
- Remaining infinite class — `Research/ideas/membership-classes/remaining-infinite-class.md`

## Open points

- The downstream claims stay conditional until `LeadingPartBounded` and `LargeRemainderMiddleBandTight` are proved.
- Removing the longer leading-largest class from the infinite candidates leaves the trailing class and the middle-pivot remainder open.
