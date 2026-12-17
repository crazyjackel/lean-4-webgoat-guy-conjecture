# Idea: Remaining infinite class

- Status: active
- Areas: combinatorics, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`

## Statement

If A182478 is infinite, then one of these classes is infinite: leading-largest witnesses longer than the leading block, trailing-largest members that are not leading-largest, and middle-pivot members outside both edge classes.

In Lean this is `RemainingInfiniteClass`, and `remainingInfiniteClass_of_infinite_seq` proves it from infiniteness of `seq`. The equal-length leading-largest members are finite.

## Motivation

This names the classes that could still support an infinite construction. The longer leading-largest members split into the small-remainder case and the large-remainder case. The large-remainder case for leading values at least `8` is `LargeRemainderMiddleBandMembers`.

## Current status

`LongerLeadingLargestMembers` is a subset of `LeadingLargestMembers`. If `LeadingValueBounded` holds, the longer leading-largest class is finite. In that case, `RemainingInfiniteClass` can hold only through the trailing-largest members outside the leading-largest class, or through the middle-pivot members outside both edge classes. `LeadingValueBounded` is not proved, so the longer candidate is not removed unconditionally.

## Next check

If the leading value is bounded, the longer leading-largest placement in `S(factorial, +, 10)` is finite. The trailing placement and the middle-pivot remainder are the classes still able to be infinite.
