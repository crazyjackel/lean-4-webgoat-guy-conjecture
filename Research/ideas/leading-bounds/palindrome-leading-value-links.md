# Idea: Palindrome links to the leading-value bound

- Status: active
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2104-palindrome-leading-bound/examinations/01-palindromic-nonpalindromic-split.md`

## Statement

`LeadingValueBounded` holds if both `PalindromicLeadingValueBounded` and `NonPalindromicLeadingValueBounded` hold. The palindromic suffix can bound the palindromic leading value in part of the small-remainder case. The non-palindromic half remains separate.

## Motivation

Palindrome work can supply one half of the global leading-value bound. The other half is the non-palindromic bound.

## Current status

`leadingValueBounded_of_palindromic_and_nonPalindromic` proves the split, and `leadingValueBounded_iff_palindromic_and_nonPalindromic` records the equivalence. Neither half is proved, so `LeadingValueBounded` is not claimed.

A palindromic small-remainder witness has last digit equal to the first digit of `M`. When the tail length equals `digitLength M`, the leading value is at most `7`. When that place value also divides `M!`, the remainder equals `digitReversal M`. An equal-length witness has leading value at most `2`.

`PalindromicLeadingPartBounded` follows from `PalindromicLeadingPartOtherTailBounded`. The other-tail bound remains open. `LeadingPartBounded` follows from `PalindromicLeadingPartBounded` and `NonPalindromicLeadingPartBounded`. Both inputs remain open.

A palindromic bound alone does not give `LeadingValueBounded`. Finiteness of the palindromic leading-largest class does not give that bound either.

## Next check

The leading-value bound for `S(factorial, +, 10)` splits into palindromic and non-palindromic placements. The equal-tail palindromic small-remainder case has leading value at most `7`.
