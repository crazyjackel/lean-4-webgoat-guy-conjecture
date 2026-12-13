# Idea: Trailing-largest members are finite

- Status: active
- Areas: combinatorics, number-theory
- Origin: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`

## Statement

Only finitely many A182478 members have a witnessing truncation whose trailing block is largest. `145` is a recorded example of this class.

## Motivation

Together with leading-largest finiteness, this isolates middle-pivot members.

## Current reduction

Each fixed trailing-value slice is finite. If the trailing block value is bounded, the class is a finite union of those slices. Trailing values `0` and `1` give finite slices. The remaining gap is `TrailingValueBounded`.

Single-block members belong to both edge classes and equal `1` or `2`. A palindromic trailing-largest witness whose blocks are digit palindromes transfers to a leading-largest witness. The claim that trailing-largest finiteness is equivalent to leading-largest finiteness is `EdgeFinitenessEquivalent`.

Palindromic trailing-largest members of each fixed trailing value are finite. They are finite as a class if `PalindromicTrailingValueBounded` holds. That palindromic bound does not bound the trailing value of a non-palindromic witness.

Palindromic trailing-largest members with trailing value at most `9` are finite. Palindromic trailing-largest members with a one-digit-block witness are finite.

Palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite. On the symmetric palindromic subclass, a leading value bound bounds the trailing value of the reversed witness. If the trailing block length is at least `digitLength M`, the trailing value is at least `digitReversal M`. That relation does not bound the trailing value of a non-palindromic witness.

Members with a witness of bounded block length are finite. Two-block palindromic leading-largest members are empty. A three-block palindromic leading-largest witness whose trailing block is at least as long as the leading block has trailing value `digitReversal M`. If the first and last blocks have equal length, the last block is the reverse of the first, and the trailing value equals `digitReversal M`. That relation does not bound the trailing value of a non-palindromic witness, and it does not prove finiteness of the trailing-largest class.

An n-block palindromic leading-largest witness whose trailing block is at least as long as the leading block has trailing value `digitReversal M` when the leading value is at least `2`. That relation does not bound the trailing value of a non-palindromic witness, and it does not prove finiteness of the trailing-largest class.

A one-block palindromic member equals `1` or `2`, so its trailing value is at most `2`. Block-count finiteness of palindromic members does not bound the trailing value of a non-palindromic witness, and it does not prove finiteness of the trailing-largest class.

A two-block palindromic witness that is not leading-largest has a strictly larger trailing factorial, so the witness is trailing-largest. Palindromic members with a two-block witness are empty. That emptiness does not bound the trailing value of a non-palindromic witness, and it does not prove finiteness of the trailing-largest class.

The trailing value equals `n % 10^L`. Factorials of values at least `5` vanish modulo `10`, and the surviving factorial sum determines the trailing residue. If those modular constraints bound the trailing value, then `TrailingValueBounded` holds.

Trailing-largest members split into palindromic and non-palindromic classes. If the palindromic trailing-largest class is finite, `TrailingLargestFinite` holds exactly when the non-palindromic class is finite. Non-palindromic trailing-largest finiteness follows from `NonPalindromicTrailingValueBounded`. A palindromic trailing-value bound does not bound a non-palindromic witness, and palindromic trailing-largest finiteness does not by itself prove non-palindromic trailing-largest finiteness.

The surviving sum need not stay below the modulus: `145` has surviving sum `25` at modulus `10`. Trailing values at most `9` are bounded by `9`. `TrailingLargestFinite` follows from a bound on the below-modulus sums for `T ≥ 10` and a bound on the large-sum case for `T ≥ 10`. Both claims remain open, so `TrailingLargestFinite` is not claimed.

## Next check

Bound the below-modulus surviving sums for trailing values at least `10`, and bound the trailing value when `T ≥ 10` and the surviving sum is at least the modulus. Then apply `trailingLargestFinite_of_trailingValueBounded`.
