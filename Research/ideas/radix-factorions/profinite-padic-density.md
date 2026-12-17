# Idea: Profinite and `p`-adic density from residue coverage

- Status: formalized
- Areas: number-theory, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

Residue coverage implies that every residue fiber is nonempty. For A182478, every modulus and every residue therefore meets the sequence, including moduli `p^k`.

## Motivation

Meeting every basic residue neighborhood is the density statement for the profinite integers and for each `Z_p`.

## Current status

`profinite_density_from_residue_coverage` and `padic_fiber_nonempty` prove that every decimal residue fiber of `seq` is nonempty. `signed_residue_fiber_nonempty` records the same conclusion for signed integer radices.

## Next check

Residue coverage says every basic neighborhood meets the membership set `S(factorial, +, 10)`. Use that fact for a placement class only when the class inherits the same residue coverage.
