# Idea: Factorial hierarchy positions

- Status: active
- Areas: combinatorics, factorials, lean-formalization
- Origin: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/05-hierarchy-step.md`

## Statement

The factorial hierarchy recovers the multiplicity of a dominated maximal value, and then the multiplicity of the next maximal value among the remaining blocks. A finiteness argument would also need a restriction on where those blocks sit in the decimal string.

## Motivation

Multiplicity recovery explains how often a large factorial can occur. Digit cost, padding, leftover sums, and side placement constrain how those recovered copies consume digits and how they distribute across a middle pivot. They do not say which digit positions those blocks occupy, so they do not yet bound the number of witnesses.

## Current status

`Project/A182478/FactorialPositions.lean` proves the minimum digit cost of recovered values, the leftover digit budget, the padding decomposition, the leftover identity `remainderSum bs M = n % M!` when the remainder is dominated, and the multiplicity split across a middle pivot and its sides.

On `145`, the multiplicity of `5` is `1`, and the leftover is `1! + 4!`. On `40585`, the multiplicity of `8` is `1`, the pivot is index `3`, and the sides split the remaining values. On `6402374184741226`, the multiplicity of `18` is `1`, `[0, 2]` has padding `1`, and the sides share `6`, `4`, `7`, and `2`.

These statements constrain existing witnesses. They do not claim that block positions are fully determined, and they do not claim finiteness. `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain unproved.

The same constraints apply to leading-largest witnesses. The leading multiplicity splits into the leading block and the later copies. The canonical leading block has padding `0`. Later copies occupy tail digits, and a dominated leading remainder equals `n % M!`. On `1` and `2`, the leading value occurs once and the leftover is `0`. These constraints do not bound the leading value.

## Next check

Use the leading interval, the trailing congruence, and the pivot equation recorded in `Research/ideas/bidirectional-pivot-construction.md`. Digit cost, padding, leftover sums, and side placement still leave digit positions free.
