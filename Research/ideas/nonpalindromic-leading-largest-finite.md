# Idea: Non-palindromic leading-largest finiteness

- Status: active
- Areas: combinatorics, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md`

## Statement

Only finitely many leading-largest A182478 members have decimal digits that are not a palindrome. In Lean this is `NonPalindromicLeadingLargestFinite`.

## Motivation

If the palindromic leading-largest class is finite, leading-largest finiteness is equivalent to finiteness of the non-palindromic class. A bound on the non-palindromic leading value would make that class finite.

## Current reduction

The palindromic and non-palindromic leading-largest classes are disjoint, and their union is `LeadingLargestMembers`. Each fixed non-palindromic leading-value slice is finite. If `NonPalindromicLeadingValueBounded` holds, the non-palindromic class is finite.

Equal-length non-palindromic leading-largest members are empty, because an equal-length leading-largest witness forces the member to be `1` or `2`. Every non-palindromic leading-largest member therefore has a witness longer than its leading block. Those longer witnesses split into the small-remainder case and the large-remainder case.

The small-remainder bound is `NonPalindromicLeadingPartBounded`. The large-remainder bound is `NonPalindromicPrefixWindowLargeRemainderBounded`. Together they imply `NonPalindromicLeadingValueBounded`. `LeadingPartBounded` implies the small-remainder bound, and `LargeRemainderCannotChangeLeadingDigits` implies the large-remainder bound.

Finiteness of the palindromic leading-largest class does not by itself prove finiteness of the non-palindromic class. If the palindromic class is finite and the non-palindromic leading values are bounded, then `LeadingLargestFinite` holds.

## Next check

Prove `NonPalindromicLeadingPartBounded` and `NonPalindromicPrefixWindowLargeRemainderBounded`, then apply `nonPalindromicLeadingLargestFinite_of_leadingPart_and_largeRemainder`.
