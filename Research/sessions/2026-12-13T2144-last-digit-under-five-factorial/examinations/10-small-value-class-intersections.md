# Examination 10: Small-value intersections with the named categories

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T22:08:00+00:00
- Areas: combinatorics, number-theory, lean-formalization
- Request: Apply the finite small-value bound to the named categories and to each last-digit class.

## Question

Which intersections with `SmallValueMembers 9` are finite because they are subsets of that finite set?

## Prior notes consulted

- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md`: finiteness of every last-digit class implies finiteness of the category. Those classes are not claimed finite.
- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`: `SmallValueMembers 9` is finite.

## Evidence

- Sources inspected: `Project/A182478/SmallValueMembers.lean`, `Project/A182478/LastDigitClasses.lean`, `Project/A182478/EdgeSmallest.lean`
- Searches: named category definitions and last-digit class intersections
- Commands: `just check-file Project/A182478/SmallValueMembers.lean` succeeded.

## Findings

- The intersection of any set with `SmallValueMembers 9` is finite, because it is a subset of a finite set. Proved as `smallValue_inter_finite`.
- The intersections of `SmallValueMembers 9` with the following categories are finite:
  - `PalindromicMembers`
  - `LeadingLargestMembers`
  - `TrailingLargestMembers`
  - `MiddlePivotMembers`
  - `LeadingSmallestMembers`
  - `TrailingSmallestMembers`
  - `LeadingLargestTrailingSmallestMembers`
  - `NonPalindromicLeadingLargestMembers`
  - `NonPalindromicTrailingLargestMembers`
- Each last-digit class `lastDigitClass seq L` has a finite intersection with `SmallValueMembers 9`. The same holds for the last-digit class of any set.
- These intersections do not prove finiteness of the categories themselves. A category can contain members outside `SmallValueMembers 9`.
- `FiniteSequence`, `InfiniteSequence`, `LeadingLargestFinite`, `TrailingLargestFinite`, `TrailingValueBounded`, `TrailingModularBound`, `PalindromicMembersFinite`, and finiteness of the smallest classes are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Small-value finite members — `Research/ideas/local-constraints/small-value-finite-members.md`

## Open points

- Members of a named category that lie outside `SmallValueMembers 9` remain the unbounded part of that category.
- Last-digit classes of a category are finite on the small-value slice. Finiteness of a last-digit class still depends on the members whose witnessing truncations contain a block of value at least `10`.
