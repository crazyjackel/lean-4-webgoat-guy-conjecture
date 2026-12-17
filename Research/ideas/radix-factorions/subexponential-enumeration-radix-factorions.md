# Idea: Subexponential enumeration of radix factorions

- Status: formalized
- Areas: computation, combinatorics, literature
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

Proposition 6 recognizes and enumerates radix factorions up to `X` in time `exp(O(D log log D / log D))`, using multiplicity vectors bounded by a binomial coefficient.

## Motivation

A multiplicity vector counts how often each admissible block value occurs, which bounds the recognition states.

## Current status

`multiplicityBound` and `recognitionStateBound` record the counting bound. The binary example `724` is recorded by block values `[1, 6, 1, 1, 0]`, whose factorials sum to `724`. A bounded enumeration illustrates solutions and does not prove an unbounded claim.

## Next check

Enumeration counts witnesses inside a membership set up to a bound. Keep a bounded count separate from a proof that the membership set is infinite.
