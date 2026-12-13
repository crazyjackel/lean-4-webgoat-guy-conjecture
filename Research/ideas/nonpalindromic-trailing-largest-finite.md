# Idea: Non-palindromic trailing-largest finiteness

- Status: active
- Areas: combinatorics, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md`

## Statement

Only finitely many trailing-largest A182478 members have decimal digits that are not a palindrome. In Lean this is `NonPalindromicTrailingLargestFinite`.

## Motivation

If the palindromic trailing-largest class is finite, trailing-largest finiteness is equivalent to finiteness of the non-palindromic class. A bound on the non-palindromic trailing value would make that class finite.

## Current reduction

The palindromic and non-palindromic trailing-largest classes are disjoint, and their union is `TrailingLargestMembers`. Each fixed non-palindromic trailing-value slice is finite. If `NonPalindromicTrailingValueBounded` holds, the non-palindromic class is finite.

A single-block trailing-largest witness forces the member to be `1` or `2`. Both are palindromes, so a non-palindromic trailing-largest member is not a single-block member, and every such member has a trailing-largest witness whose trailing block is shorter than the whole digit string.

Trailing values `0` and `1` force `n ≤ 1`. The only positive such member is `1`, which is a palindrome, so the non-palindromic slices of trailing value at most `1` are empty.

The modular bound `NonPalindromicTrailingModularBound` implies `NonPalindromicTrailingValueBounded`, because the modular hypotheses are already proved for every trailing-largest witness. If the surviving sum is below the modulus and that sum is bounded, then `NonPalindromicTrailingValueBounded` holds. The same bound follows if the below-modulus sum is bounded and the large surviving-sum case has bounded trailing values.

Finiteness of the palindromic trailing-largest class does not by itself prove finiteness of the non-palindromic class. If the palindromic class is finite and the non-palindromic trailing values are bounded, then `TrailingLargestFinite` holds.

## Next check

Bound the non-palindromic trailing values through the surviving-sum cases, then apply `nonPalindromicTrailingLargestFinite_of_below_and_bounded` or `nonPalindromicTrailingLargestFinite_of_surviving_bounds`.
