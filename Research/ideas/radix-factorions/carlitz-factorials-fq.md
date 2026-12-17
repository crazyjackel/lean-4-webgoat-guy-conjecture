# Idea: Carlitz factorials over `F_q[T]`

- Status: formalized
- Areas: number-theory, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

Over `F_q[T]`, the Carlitz factorial of a coefficient string is the product of the Carlitz basis polynomials. For a positive multiple `k` of `2p`, the coefficient string of `D_k` is a solution. Over `F_2[T]`, `D_2 = T^8 + T^6 + T^5 + T^3`.

## Motivation

The polynomial construction gives solutions defined directly in a ring, rather than by mapping integer identities.

## Current status

`carlitzD2_eq` proves the product identity. `carlitzD2Partition_flatten` records the example partition `1 | 0 | 1 | 1 | 0 | 100 | 0`. The written block values are `[1, 0, 1, 1, 0, 4, 0]`. `carlitz_parameters_unbounded` records that the candidate parameters are unbounded.

## Next check

The `F_2[T]` example is one membership witness in a polynomial concatenation problem. Define the Carlitz factorial on a general coefficient string and decide whether the example partition lies in that membership set.
