# Idea: Prove A182478 finite or infinite

- Status: formalized
- Areas: number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md`

## Statement

Prove `A182478.FiniteSequence` or `A182478.InfiniteSequence`. The dichotomy `finite_or_infinite` is already proved.

## Motivation

This is the main question for OEIS A182478.

## Current status

`infiniteSequence` proves `InfiniteSequence`. The proof constructs a member near `m!` for every `m` above `factorialConstructionThreshold`, translates the witness into `IsMember`, and uses that the constructed numbers are unbounded.

## Next check

The finite-or-infinite question is settled. The next goal is a characterization of the constructions that generate block factorions, recorded in `Research/ideas/characterize-block-factorion-constructions.md`.
