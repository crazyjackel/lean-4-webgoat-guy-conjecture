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

## Partial bounds

If `T ≥ 2` and `k! ≤ T!`, then `k ≤ T`. Every block of a trailing-largest witness with trailing value at least `2` therefore has value at most that trailing value. For trailing values `2`, `3`, and `4`, every block value is at most `2`, `3`, and `4` respectively, and those slices are finite.

A trailing block of length at most `L` has value less than `10 ^ L`. The non-palindromic trailing-largest members that have a witness whose trailing block has length at most `L` are finite. A one-digit trailing block has value at most `9`, and those members are finite.

For trailing value at least `5`, the trailing block does not contribute to the surviving sum at modulus `10 ^ digitLength T`, that surviving sum is nonzero, and some earlier block has value less than `5 * digitLength T`. If the surviving sum is below the modulus, the trailing value is at most the number of surviving blocks times `(5 * digitLength T - 1)!`.

The non-palindromic trailing-largest members that have a witness whose blocks all have length at most `L` are finite.

These results do not give a uniform bound on the trailing value. The surviving-count estimate still depends on the number of surviving blocks.

`NonPalindromicTrailingSurvivingSumBelowModulus` is false, by the witness `145`. Trailing values at most `9` are bounded by `9`. The non-palindromic trailing-value bound follows from a bound on the below-modulus sums for `T ≥ 10` and a bound on the large-sum case for `T ≥ 10`. Both claims remain open.

## Next check

Bound the non-palindromic below-modulus surviving sums for trailing values at least `10`, and bound the trailing value when `T ≥ 10` and the surviving sum is at least the modulus. Then apply `nonPalindromicTrailingLargestFinite_of_belowModulus_and_large_from_ten`.
