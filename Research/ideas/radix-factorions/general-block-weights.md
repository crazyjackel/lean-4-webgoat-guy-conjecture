# Idea: General block weights for the radix correction argument

- Status: formalized
- Areas: combinatorics, factorials, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

Theorem 1 of *Extended Factorions in Positive, Negative, and Complex Bases* corrects a large weight value when the weight satisfies `f(0) = 1`, every string of a fixed width `h` has two admissible partitions with different weight sums, and the digit count and trailing-zero growth conditions hold. The correction is congruent to the parameter modulo a fixed positive modulus.

## Motivation

The decimal Bushuev construction is the factorial case of this correction. A general weight lets the same interval argument apply to other block costs.

## Current status

`Project/Workspace/Radix/GeneralWeight.lean` records the local alternatives, the zero-pair reservoir, the reserved suffix, and the congruence lemmas. The factorial constructions realize the correction for positive, binary, and negative integer radices.

## Next check

Ask whether a new unary weight, still combined by addition, has infinite membership in `S(f, +, b)`. The next case is a fixed factorial power or the superfactorial, once its local alternatives are proved.
