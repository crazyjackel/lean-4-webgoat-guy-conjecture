# Idea: Explicit threshold for signed integer radices

- Status: formalized
- Areas: number-theory, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

Proposition 5 gives constants `F`, `K`, `C`, `A`, and `E` such that the signed-radix construction applies for `M ≥ b^E`.

## Motivation

An explicit threshold makes the residue-class construction effective.

## Current status

`explicitThreshold`, `thresholdE`, and `proposition5_threshold` record the paper's constants and the consequences `b^4 ≤ M` and `E ≤ log_b M` when `M ≥ b^E`. The formalized constructions use their own explicit thresholds, including `positiveConstructionThreshold`, `binaryConstructionThreshold`, `negativeResidueThreshold`, and `residueConstructionThreshold`.

## Next check

The threshold is an effective bound for membership in the factorial-addition sets. Use it when a first witness in one of those membership sets is needed.
