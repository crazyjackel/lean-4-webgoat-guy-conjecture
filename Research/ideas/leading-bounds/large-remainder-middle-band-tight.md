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

Written exclusions rule out every large remainder for leading values `8` through `12` and for `14`. A leading-value `13` exclusion is written and still unverified. Leading value `15` and every larger leading value remain open. No certified counterexample was found. The middle-band modules are currently left out of the project build because their numeric proofs recurse deeply.

## Next check

`LargeRemainderMiddleBandTight` remains open from leading value `15` for witnesses in `S(factorial, +, 10)`. The written exclusions cover leading values `8` through `12` and `14`.
