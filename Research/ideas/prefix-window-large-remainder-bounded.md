# Idea: Prefix-window large remainder bound

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md`

## Statement

When a leading-largest witness is longer than its leading block and the remainder is at least the trailing place value, the leading value is bounded.

In Lean this is `PrefixWindowLargeRemainderBounded`. Together with `LeadingPartBounded`, it implies `PrefixWindowBoundsLeadingValue`.

## Motivation

The small-remainder case is `LeadingPartBounded`. The longer-than-block bound then reduces to the witnesses whose remainder reaches the place value.

## Current status

If `LargeRemainderCannotChangeLeadingDigits` holds, then `PrefixWindowLargeRemainderBounded` holds. If `LargeRemainderEventuallyImpossible` holds, then `PrefixWindowLargeRemainderBounded` holds, because leading values below the threshold are bounded by that threshold.

The large-remainder claim itself is not proved. It follows from `LargeRemainderResidualTight`, and from `LargeRemainderMiddleBand`.

## Next check

Prove `LargeRemainderMiddleBand`, or bound the leading value directly on the longer witnesses whose remainder reaches the place value.
