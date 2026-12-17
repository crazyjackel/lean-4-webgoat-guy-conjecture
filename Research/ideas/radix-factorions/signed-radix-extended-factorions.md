# Idea: Signed-radix extended factorions

- Status: formalized
- Areas: number-theory, combinatorics, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

For every integer radix `s` with `|s| ≥ 2`, every residue class modulo every positive integer contains infinitely many radix-`s` extended factorions. Other blocks have length at most two for positive radices and at most three for negative radices.

## Motivation

The decimal construction is the base-10 case. Signed radices extend the same residue-class conclusion.

## Current status

`signed_residue_classes_infinite` proves the residue-class statement. Positive bases at least `3` use pair comparisons, base `2` uses a non-tied pair inside a triple, and negative bases use groups of four digits.

Digits are stored least significant first. Negative groups switch a pair ending in zero when one is available, and otherwise switch a triple. This encodes the paper's pair and triple comparison.

## Next check

For every integer radix with absolute value at least `2`, the membership set of factorial addition is infinite in every residue class. The next membership question is which other unary operations inherit that residue coverage.
