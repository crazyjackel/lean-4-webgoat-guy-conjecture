# Idea: Leading part bounded

- Status: inbox
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`

## Statement

If the remainder is smaller than the trailing place value, the leading value is bounded.

In Lean this is `LeadingPartBounded`. In that case the leading value equals the leading part of `m * M!` or one more.

## Motivation

Together with a proof that large remainders cannot occur, this would bound the leading value.

## Next check

Determine whether the leading part of `m * M!` can equal a large leading value, or one less than it, for some multiplicity at most the digit length.
