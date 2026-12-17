# Idea: Algebraic obstruction for non-integer radices

- Status: formalized
- Areas: number-theory, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

A transcendental radix forces a finite integer-valued digit string to have vanishing higher coefficients. A pointed cone condition likewise forces the nonconstant digits to vanish. For the factorial weight, a positive single digit solves `a! = a` precisely when it is `1` or `2`.

## Motivation

The obstruction separates radices with only single-digit factorial solutions from the integer radices, which have infinitely many solutions.

## Current status

`transcendental_aeval_eq_zero` and `transcendental_forces_constant` prove that an integer polynomial vanishing at a transcendental is zero. `factorial_eq_self_iff` classifies the single-digit factorial solutions. `pointed_combination_zero` and `cone_leading_zero` record the pointed-cone cancellation. The named examples include the golden-ratio alphabet, which contains the solution `1`.

## Next check

For a transcendental or pointed-cone radix, the membership set of integer-valued strings contains only single-digit solutions. Specialize that membership restriction to the golden ratio, the positive root of `X^3 - X - 1`, and `1 + √2` if those alphabets need a separate statement.
