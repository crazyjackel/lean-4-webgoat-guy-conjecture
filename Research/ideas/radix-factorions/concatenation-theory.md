# Idea: Concatenation theory

- Status: formalized
- Areas: combinatorics, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-15T2120-concatenation-theory-layout/examinations/01-concatenation-layout.md`

## Statement

For a base `b`, a unary operation `$`, and a commutative associative binary operation `∗`, a block-string solves

```text
a_k$ ∗ … ∗ a_0$  =  a_k || … || a_0
```

Membership is the set `S($, ∗, b)` of numbers that admit at least one ordered witness. Placement asks what that ordered witness forces. The left side depends only on the multiset of block values.

## Motivation

A182478 is one instance. The same equation organizes other unary and binary operations, and it separates a large membership set from the ordered constructions inside it.

## Current status

`Concatenation.Problem` defines the equation. `factorialAddition_membership` proves that `S(factorial, +, 10)` equals `A182478.seq`. `Concatenation.NamedConstruction` is the general construction interface, and `BlockFactorion.NamedConstruction` specializes it to that membership set. The five placement decisions live in `Project/Generalization/Concatenation/Placement.lean` and agree with the A182478 predicates for factorial addition. Specific proofs stay in `Project/Workspace`.

## Next check

Decide which of these placement sets are finite or infinite inside `S(factorial, +, 10)`: palindromic members, single-largest and many-largest witnesses, leading, trailing, and middle largest, leading, trailing, and middle smallest, and single-digit-block members. A new unary or binary operation still needs its membership question answered before those placement questions are asked for that operation.
