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

The single-block case has leading value at most `2`. The remaining gap is a bound on leading values when the number is longer than its leading block.

## Next check

Bound the leading value in the longer-than-block case, then apply `leadingLargestFinite_of_leadingValueBounded`.
