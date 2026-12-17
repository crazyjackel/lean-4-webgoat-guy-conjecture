# Idea: Residue-class infinitude of A182478

- Status: formalized
- Areas: number-theory, combinatorics, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/04-open-question-comparison.md`

## Statement

Every residue class modulo every positive integer contains infinitely many members of `A182478.seq`. Every last-digit class of `seq` is infinite.

## Motivation

A finiteness argument cannot succeed by showing that one last-digit class of the whole sequence is empty or finite.

## Current status

`residueClass_seq_infinite` and `lastDigitClass_seq_infinite` prove these statements. The witnesses lie in `BushuevMembers` and `TrailingLargestMembers`, by `residue_witness_trailing`.

The result does not prove finiteness of any named category. Palindromic finiteness still depends on the last-digit classes `1` through `9` of the palindromic members.

## Next check

Every residue class of the membership set `S(factorial, +, 10)` is infinite, and every last-digit class of that set is infinite. A placement class, such as the palindromic members, still has to be decided on its own.
