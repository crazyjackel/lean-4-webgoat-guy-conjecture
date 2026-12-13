# Idea: Leading-largest members are finite

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`

## Statement

Only finitely many A182478 members have a witnessing truncation whose leading block is largest.

## Motivation

If this class is finite, an infinite family would have to come from later pivots.

## Current reduction

Each fixed leading value gives a finite slice. If the leading block value is bounded, the class is a finite union of those slices.

The single-block case has leading value at most `2`. The equal-length leading-largest members form a finite set. The remaining leading-largest candidates are witnesses longer than the leading block, split into the small-remainder case and the large-remainder case. The large-remainder case for leading values at least `8` is the middle-band class recorded by `LargeRemainderMiddleBandTight`.

Single-block members belong to both edge classes and equal `1` or `2`. A palindromic leading-largest witness whose blocks are digit palindromes transfers to a trailing-largest witness. The claim that leading-largest finiteness is equivalent to trailing-largest finiteness is `EdgeFinitenessEquivalent`.

## Next check

Bound the leading value in the longer-than-block case, then apply `leadingLargestFinite_of_leadingValueBounded`.
