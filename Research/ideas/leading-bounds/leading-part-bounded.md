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

`LeadingPartBounded` also follows from `PalindromicLeadingPartBounded` and `NonPalindromicLeadingPartBounded`. A palindromic small-remainder witness whose tail length equals `digitLength M` has leading value at most `7`. The remaining palindromic tails are `PalindromicLeadingPartOtherTailBounded`. The non-palindromic small-remainder bound remains open.

Remainder zero forces every block to have the leading value, and that case has leading value at most `4`. Verified by `remainder_zero_leading_value_le_four`. A small remainder with leading value at least `5` and tail length at most `M / 5` is impossible. Verified by `small_remainder_impossible_of_short_tail`.

The remaining case is a positive remainder below the place value. A bound in that case implies `LeadingPartBounded`. Verified by `leadingPartBounded_of_positiveRemainder`. The positive-remainder bound is named `LeadingPartPositiveRemainderBounded` and remains open.

An exhaustive search for leading values `1` through `10` found small-remainder leading-largest witnesses only for `1` and `2`. This is computational evidence only.

## Next check

Decide the positive-remainder case of the leading-part bound for witnesses in `S(factorial, +, 10)`. The zero-remainder case already forces leading value at most `4`.
