# Session summary: 2026-12-14T0137-factorial-ranking-side-sum

## Examinations

- [01: Side-sum subtraction identities](examinations/01-side-sum-identities.md) — common block values cancel, and the centered example subtracts to the same remainder
- [02: Packed factorial ranking](examinations/02-packed-ranking.md) — the packed bound, including leftover digits, gives the ranking comparison
- [03: Multiplicity recovery](examinations/03-multiplicity-recovery.md) — a remainder below `M!` recovers the multiplicity as `n / M!`
- [04: Large maximal values](examinations/04-large-m-comparison.md) — every maximal value at least `4096` satisfies the ranking digit condition
- [05: Factorial hierarchy](examinations/05-hierarchy-step.md) — one extraction step and the iterated extraction while the remainder stays dominated
- [06: Ranking on pivot-tree sides](examinations/06-pivot-tree-link.md) — ranking applies to leading, trailing, and middle-pivot sides, and the second level matches a next-highest pivot when the maximum occurs once

## Areas touched

- combinatorics
- factorials
- lean-formalization
- mathlib
- computation
- number-theory
- project-infrastructure

## Ideas

- Side-sum subtraction and factorial ranking
- Pivot tree of second pivots
- Factorial hierarchy positions

## Carry forward

- The hierarchy recovers multiplicities of dominated large values. It does not locate those blocks.
- `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain open.
- No finiteness claim is made for A182478 or for the middle-pivot class.
- The middle-band modules remain commented out of `Project.lean`. `just check` currently fails `mk_all --check` for that reason, while `lake build Project` succeeds.
