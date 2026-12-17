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

A palindromic Bushuev witness has parameter not ending in `0`. The Bushuev construction does not directly produce palindromic members. Palindromic members outside the Bushuev construction remain a candidate. Emptiness of the Bushuev-palindromic intersection is not claimed.

## Next check

Decide which placement classes inside `S(factorial, +, 10)` stay infinite after the Bushuev witnesses are removed: leading-largest, trailing-largest, middle-pivot, palindromic, and centered-pivot members outside that family.
