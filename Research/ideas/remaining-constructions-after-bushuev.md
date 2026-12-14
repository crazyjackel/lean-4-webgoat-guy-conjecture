# Idea: Remaining constructions after Bushuev

- Status: active
- Areas: combinatorics, lean-formalization, factorials
- Origin: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/09-named-constructions-remainder.md`

## Statement

After the Bushuev members are excluded, the candidates that can still be infinite are:

- leading-largest members that are not Bushuev members
- trailing-largest members that are not Bushuev members
- middle-pivot members outside both edge classes
- palindromic members outside the Bushuev construction
- centered-pivot members, as a subclass of the middle-pivot construction

A member may have more than one witness, so exclusion is by the absence of a Bushuev witness. A remaining member may still belong to more than one other construction.

## Motivation

The Bushuev construction already proves infinitude. The characterization goal asks which other infinite constructions remain.

## Current status

`NonBushuevMembers` and `RemainingInfiniteCandidates` are defined in `Project/BlockFactorion/Remainder.lean`. The factorion, single-block, and small-value constructions are finite. No remaining candidate is claimed finite or infinite.

## Next check

Decide which of the remaining candidates are infinite, without claiming a status that an existing theorem does not already prove.
