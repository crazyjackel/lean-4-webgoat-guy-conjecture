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

`Project/A182478/LeadingValueBound.lean` assembles `LeadingValueBounded` from `LeadingPartBounded` and `LargeRemainderMiddleBandTight` through the prefix-window implications. Those two inputs remain open, so the bound is not claimed.

`LeadingValueBounded` is equivalent to the conjunction of `PalindromicLeadingValueBounded` and `NonPalindromicLeadingValueBounded`. A palindromic bound alone does not give the global bound. Both halves remain open.

Digit cost, padding, leftover sums, and the leading-block split constrain a leading-largest witness of a fixed leading value. The canonical leading block has padding `0`, later copies consume tail digits, and a dominated remainder equals `n % M!`. These constraints do not bound `M`. `LeadingValueBounded` remains open.

## Next check

Prove `PalindromicLeadingValueBounded` and `NonPalindromicLeadingValueBounded`, then apply `leadingValueBounded_of_palindromic_and_nonPalindromic`. The earlier route is to prove `LeadingPartBounded` and `LargeRemainderMiddleBandTight`, then apply `leadingValueBounded_of_leadingPart_and_middleBandTight`.
