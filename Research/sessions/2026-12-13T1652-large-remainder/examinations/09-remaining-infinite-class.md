# Examination 09: Remaining classes that could be infinite

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, lean-formalization
- Request: Show how tight the current remainder bounds are, and classify the exact remaining classes that could support an infinite family of A182478 members.

## Question

Which classes of A182478 members could still support an infinite construction?

## Prior notes consulted

- `Research/ideas/membership-classes/middle-pivot-remainder.md`: members outside the edge classes were expected to have a middle pivot.
- `Research/ideas/leading-bounds/leading-largest-finite.md`: each fixed leading-value slice is finite, and the single-block case has leading value at most `2`.
- `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`: the remaining large-remainder comparison starts at leading value `8`.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/PivotClass.lean`
- Searches: local declarations for `LeadingIsLargest`, `TrailingIsLargest`, `HasMiddlePivot`, `RemainingAreMiddlePivot`, and `LeadingLargestWithValue`
- Commands: `just check-file Project/A182478/PivotClass.lean` succeeded; `just check` succeeded

## Findings

- Verified: a nonempty list of blocks has an index of maximal block factorial.
- Verified: `remainingAreMiddlePivot` proves `RemainingAreMiddlePivot`. If the maximal index is first, the witness is leading-largest. If it is last, the witness is trailing-largest. Otherwise the maximal block is interior, so the member is a middle-pivot member.
- Verified: if `seq` is infinite, then `LeadingLargestMembers` is infinite, or `TrailingLargestMembers` is infinite, or the members outside both classes are infinite. In the last case, those members are middle-pivot members.
- Verified: `EqualLengthLeadingLargestMembers` is finite, because equal digit length forces the leading value to be `1` or `2`, and each fixed-value slice is finite. Leading value `0` cannot occur.
- Verified: every leading-largest member is equal-length or longer than its leading block. If the leading-largest class is infinite, then `LongerLeadingLargestMembers` is infinite.
- Verified: the longer leading-largest members split into `SmallRemainderLeadingLargestMembers` and `LargeRemainderLeadingLargestMembers`. The large-remainder members with leading value at least `8` are `LargeRemainderMiddleBandMembers`.
- Verified: if `seq` is infinite, then `RemainingInfiniteClass` holds. That claim says that `LongerLeadingLargestMembers` is infinite, or the trailing-largest members that are not leading-largest are infinite, or the middle-pivot members outside both edge classes are infinite.
- Named, not proved finite or infinite: `LongerLeadingLargestMembers`, `TrailingLargestMembers \ LeadingLargestMembers`, and `MiddlePivotMembers \ (LeadingLargestMembers ∪ TrailingLargestMembers)`. Their union is `InfiniteConstructionCandidates`.
- `FiniteSequence`, `InfiniteSequence`, `LeadingValueBounded`, and `LeadingLargestFinite` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Remaining infinite class — `Research/ideas/membership-classes/remaining-infinite-class.md`
- Middle-pivot remainder — updated in `Research/ideas/membership-classes/middle-pivot-remainder.md`

## Open points

- Whether the longer leading-largest members are finite.
- Whether the trailing-largest members that are not leading-largest are finite.
- Whether the middle-pivot members outside both edge classes are finite.
