# Idea: Leading part bounded

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`

## Statement

If the remainder is smaller than the trailing place value, the leading value is bounded.

In Lean this is `LeadingPartBounded`. In that case the leading value equals the leading part of `m * M!` or one more.

## Motivation

Together with a proof that large remainders cannot occur, or that they cannot occur from some leading value onward, this would bound the leading value.

## Current status

If the leading part of `m * M!` is bounded whenever the remainder is below the place value, then `LeadingPartBounded` holds. Verified by `leadingPartBounded_of_quotient_bound`. The bound itself is not proved.

## Next check

Determine whether the leading part of `m * M!` can equal a large leading value, or one less than it, for some multiplicity at most the digit length.
