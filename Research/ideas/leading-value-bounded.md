# Idea: Leading value bounded

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`

## Statement

Some bound `B` is at least as large as the leading block value of every leading-largest witness of an A182478 member.

## Motivation

Each fixed leading-value slice is finite. A bound on the leading value would make `LeadingLargestMembers` a finite union of finite slices.

## Current status

The leading block of a positive member is the canonical decimal representation of its value, and the prefix window gives `n / 10^(D - L) = M`. Leading value `0` cannot occur. If the whole digit string is the leading block, the leading value is `1` or `2`. A leading-largest witness with leading value `M ≥ 1` has digit length at most `2 * M^2 + 2`.

The bound itself is not proved. The remaining case is a witness longer than its leading block.

## Next check

Prove `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded`, or prove both `LargeRemainderMiddleBand` and `LeadingPartBounded`. `LargeRemainderMiddleBand` implies `LargeRemainderCannotChangeLeadingDigits`, which together with `LeadingPartBounded` implies `PrefixWindowBoundsLeadingValue`.
