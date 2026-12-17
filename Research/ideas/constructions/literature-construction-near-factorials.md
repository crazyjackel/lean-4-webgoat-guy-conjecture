# Idea: Literature construction near factorials

- Status: formalized
- Areas: literature, lean-formalization, combinatorics, number-theory
- Origin: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`

## Statement

The paper *Extended Factorions Near Every Sufficiently Large Factorial* constructs, for every sufficiently large `M`, a number `M! + r` whose final block is `M` and whose other blocks have length at most two. The accompanying Lean file uses the bound `r ≤ 9! * D + 20 * M`.

An external witness stores digits and blocks least significant first. Reversing each external block and reversing the block list translates that witness into an `IsMember` witness of this project. The constructed first block is `Nat.digits 10 M`, so the trailing block of the project encoding has value `M`.

## Motivation

The construction starts from a maximal value and places that value at the trailing end. Members for unbounded maximal values prove that A182478 is infinite.

## Current status

The construction is formalized in `Project/A182478/FactorialIntervalCover.lean`, `Project/A182478/FactorialSuffixConstruction.lean`, and `Project/A182478/InfiniteFromFactorials.lean`. The translation is `isMember_of_leastSignificant` in `Project/A182478/LeastSignificantWitness.lean`.

`infiniteSequence` proves `InfiniteSequence`. For values above the construction threshold, the translated witness is trailing-largest. `not_trailingValueBounded` and `not_trailingLargestFinite` follow.

Compilation of the external file remains unchecked, because it targets Lean `v4.35.0`. The checked proof is the one in this project.

## Next check

The literature construction shows that `S(factorial, +, 10)` is infinite by a trailing placement near `M!`. Ask the same membership question for another weight only after its digit-count and divisibility conditions are proved.
