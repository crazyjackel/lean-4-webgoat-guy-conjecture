# Idea: Large remainder middle-band tight

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`

## Statement

A remainder at least as large as the trailing place value cannot occur for a leading value at least `8` when the witness lies in the middle tail band and satisfies the tail-length lower bound, the multiplicity bounds, and the remainder interval.

In Lean this is `LargeRemainderMiddleBandTight`. If it holds, then `LargeRemainderMiddleBand` holds, and so does `LargeRemainderCannotChangeLeadingDigits`.

## Motivation

The tail-length lower bound, the multiplicity bounds, and the remainder interval apply to every leading value in their range. The remaining comparison is the middle band after those bounds.

## Current status

The new bounds are proved. The tighter middle-band claim is not proved.

The tighter packed bound is attained by `t / d` blocks of value `M - 1` together with leftover blocks of value `M - 2`, where `d = digitLength (M - 1)`. If a remainder equals that bound, it equals this configuration sum, is at least the leading packed term, and differs from that term by the leftover term.

## Next check

Compare a remaining middle-band remainder with the blocks of value `M - 1` and the prefix window, for every leading value at least `8`. The leftover term is the remaining slack above the leading packed term.
