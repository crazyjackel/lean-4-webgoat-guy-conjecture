# Idea: Middle-band build isolation

- Status: active
- Areas: lean-formalization, project-infrastructure, computation
- Origin: `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/02-build-cost-and-pause.md`

## Statement

The middle-band exclusions should be elaborated only after the recursion-heavy numeric proofs are rewritten, and only one small module at a time. Until then, `Project.lean` should not import `Project.A182478.MiddleBandTight`.

## Motivation

Kernel evaluation of large factorials, powers, and decimal digit lists can recurse deeply. The current modules raise `maxRecDepth` to `100000`, and elaborating them together can exhaust the container.

## Next check

Rewrite the recursion-heavy middle-band proofs before elaborating them, one small module at a time. They are specific placement bounds for `S(factorial, +, 10)` and stay in Workspace.
