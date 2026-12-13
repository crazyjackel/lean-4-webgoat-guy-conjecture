# Idea: Leading-smallest members

- Status: active
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`

## Statement

`LeadingSmallestMembers` is the set of A182478 members with a witness whose leading block has minimal factorial. The question is whether that class is finite, and whether a smallest leading block is more forcing than a largest leading block.

## Motivation

A smallest edge of value at least `2` forces every block value to be at least the edge value. That lower bound excludes blocks of value `0` or `1`, and it forces divisibility of the member when the edge value is at least `5`.

## Current reduction

If the leading value is at least `2` and the leading block is smallest, every block value is at least the leading value. A leading block of value `0` or `1` is leading-smallest whenever it occurs. A smallest leading value `S` gives `block count * S! ≤ n`.

If the leading value is at least `5`, then `10 ^ (S / 5)` divides the member. The leading block is the prefix, so this constraint falls on the trailing digits and does not yet bound the leading-smallest value.

Fixed smallest-value slices are not finite by the largest-slice argument. That argument uses the upper bound `n ≤ digitLength n * M!` from a maximal edge value. A minimal edge value gives a lower bound, and the other blocks may be larger.

On a two-block witness, leading-smallest holds exactly when the witness is trailing-largest.

Finiteness of `LeadingSmallestMembers` is not claimed.

## Next check

Decide whether the trailing-zero divisibility of a leading-smallest witness with leading value at least `5` bounds that leading value, and whether a fixed leading-smallest value slice is finite by another argument.
