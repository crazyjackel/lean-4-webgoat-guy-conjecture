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

A palindromic Bushuev witness has parameter not ending in `0`, by `palindromic_bushuevWitness_parameter_mod_ne_zero`. Whether any Bushuev member is a palindrome remains open.

The decimal residue-class construction produces witnesses in `BushuevMembers`. `residueClass_seq_infinite` proves that every residue class of `seq` is infinite, and `residue_witness_trailing` places those witnesses in the Bushuev family. See `Research/ideas/radix-factorions/residue-class-infinitude-a182478.md`.

## Next check

The Bushuev family is an infinite subset of `S(factorial, +, 10)`, and its witnesses are trailing placements. The next placement question is which members of that set have no Bushuev witness.
