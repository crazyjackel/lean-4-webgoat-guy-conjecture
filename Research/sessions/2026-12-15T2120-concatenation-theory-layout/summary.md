# Session summary: 2026-12-15T2120-concatenation-theory-layout

## Examinations

- [01: Concatenation theory layout](examinations/01-concatenation-layout.md) — the equation, the factorial-addition membership equality, and the Workspace / Generalization split are in the library
- [02: Placement decision axes](examinations/02-placement-decisions.md) — five placement decisions by unary image, agreeing with the A182478 predicates
- [03: Remove the A182478 re-export folder](examinations/03-remove-a182478-reexports.md) — imports point at Workspace, and `lake build Project` succeeds

## Areas touched

- literature
- combinatorics
- lean-formalization
- project-infrastructure

## Ideas

- [Concatenation theory](../../ideas/radix-factorions/concatenation-theory.md) — formalized as `Concatenation.Problem`, with A182478 as `S(factorial, +, 10)`
- Existing idea next checks now ask a membership question or a placement question

## Carry forward

- Decide which placement sets are finite or infinite inside `S(factorial, +, 10)`.
- Decide coverage and the remainders after the Bushuev family inside `S(factorial, +, 10)`.
- Start a new membership set in `Project/Generalization` only when the unary and binary operations are fixed.
