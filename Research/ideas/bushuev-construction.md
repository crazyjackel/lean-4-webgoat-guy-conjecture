# Idea: Bushuev construction

- Status: formalized
- Areas: combinatorics, factorials, lean-formalization, literature
- Origin: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/08-bushuev-construction.md`

## Statement

The Bushuev construction places a large value `m` as the trailing block of a member near `m!`. For some `m` at least `factorialConstructionThreshold`, the member is `m! + r`, the trailing block has value `m`, and the other blocks have length at most two.

## Motivation

This is the existing infinite construction. Naming it lets the remaining constructions be studied after its members are excluded.

## Current status

`BushuevMembers` is defined in `Project/BlockFactorion/Bushuev.lean`. `bushuevMembers_infinite` proves that the set is infinite. `bushuevMembers_subset_trailing` proves that every Bushuev member is trailing-largest.

## Next check

Exclude Bushuev members and decide which remaining constructions are infinite.
