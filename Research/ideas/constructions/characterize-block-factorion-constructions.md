# Idea: Characterize block-factorion constructions

- Status: active
- Areas: combinatorics, lean-formalization, project-infrastructure
- Origin: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/07-blockfactorion-questions.md`

## Statement

Characterize the constructions that generate block factorions. Every member should belong to at least one named construction, and each construction should be classified as finite or infinite.

Infinitude of A182478 is already proved by `infiniteSequence`. The next question is which constructions generate members, and which infinite constructions remain after the Bushuev construction is excluded.

## Motivation

A complete list of constructions explains how members arise, including members that the trailing construction does not produce.

## Current status

`Project/BlockFactorion` names the constructions and states the central questions. The factorion, single-block, and small-value constructions are finite. The Bushuev construction is infinite. Coverage of every member by the named constructions is not proved.

## Next check

Decide whether every member of `S(factorial, +, 10)` belongs to at least one named placement, and classify each placement as finite or infinite. Coverage is the concatenation-theory question for this instance.
