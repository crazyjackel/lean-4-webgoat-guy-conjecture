# Idea: Prefix window bound

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`

## Statement

When a leading-largest witness is longer than its leading block, the prefix window bounds the leading value.

In Lean this is `PrefixWindowBoundsLeadingValue`. It implies `LeadingValueBounded`, because the equal-length case has leading value at most `2`.

## Motivation

The prefix identity `n / 10^(D - L) = M` is the remaining constraint after the single-block case is settled.

## Current status

The current proved facts do not establish the bound. The identity identifies the leading digits, and it does not by itself bound `M`.

`RemainderBelowPlace` and `LeadingPartBounded` imply the bound. `LargeRemainderCannotChangeLeadingDigits` and `LeadingPartBounded` also imply it. `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded` imply it as well. `LargeRemainderEventuallyImpossible` and `LeadingPartBounded` imply it.

`prefixWindowBoundsLeadingValue_of_leadingPart_and_middleBandTight` obtains `PrefixWindowBoundsLeadingValue` from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`. Both inputs remain open, so the longer-than-block bound is not claimed.

## Next check

The longer-than-block leading-value bound for `S(factorial, +, 10)` follows from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`.
