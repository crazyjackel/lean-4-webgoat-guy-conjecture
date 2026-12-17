# Idea: Equal largest-and-smallest edges

- Status: inbox
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`

## Statement

A witness that is both leading-largest and leading-smallest has every block factorial equal to the leading factorial. If the leading value is at least `2`, every block has that value, the remainder is zero, and the leading value is at most `4`.

The same conclusion holds for a witness that is both trailing-largest and trailing-smallest with trailing value at least `2`: every block has the trailing value, and that value is at most `4`.

A witness that is both leading-smallest and trailing-smallest has equal leading and trailing factorials. For edge values at least `2`, the edge values agree, and every block value is at least that common value.

This claim is unverified. Equal block values of at least `2` would put the remainder at zero when the common value is the leading value, which is the route to the bound `4`.

## Motivation

An edge that is both maximal and minimal forces every block factorial to agree. For values at least `2`, that agreement becomes equality of block values.

## Next check

Test the conjecture that a block which is both largest and smallest in a witness from `S(factorial, +, 10)` forces every block value to be equal.
