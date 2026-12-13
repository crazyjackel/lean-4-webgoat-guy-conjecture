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

The trailing value equals `n % 10^L`. Factorials of values at least `5` vanish modulo `10`, and the surviving factorial sum determines the trailing residue. If those modular constraints bound the trailing value, then `TrailingValueBounded` holds.

## Next check

Bound the surviving factorial sum below the modulus, and bound the trailing value when that sum is at least the modulus. Then apply `trailingLargestFinite_of_trailingValueBounded`.
