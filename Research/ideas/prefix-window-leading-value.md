# Idea: Prefix window bound

- Status: inbox
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`

## Statement

When a leading-largest witness is longer than its leading block, the prefix window bounds the leading value.

In Lean this is `PrefixWindowBoundsLeadingValue`. It implies `LeadingValueBounded`, because the equal-length case has leading value at most `2`.

## Motivation

The prefix identity `n / 10^(D - L) = M` is the remaining constraint after the single-block case is settled.

## Next check

Use `n = m * M! + R` together with `n / 10^(D - L) = M` and `D ≤ 2 * M^2 + 2`.
