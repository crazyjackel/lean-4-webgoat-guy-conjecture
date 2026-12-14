# Session summary: 2026-12-14T0224-bidirectional-pivot-construction

## Examinations

- [01: Ranking as block-cost analysis](examinations/01-ranking-block-cost.md) — ranking recovers multiplicities and digit cost, and it does not locate blocks.
- [02: Leading intervals and trailing congruences](examinations/02-leading-intervals-trailing-congruences.md) — largest values constrain a magnitude interval of `n`, and smallest values constrain a trailing congruence of `n`.
- [03: Pivot equation and maximal-value classes](examinations/03-pivot-equation-maximal-classes.md) — a chosen block is feasible only when the concatenation equals the factorial sum, and each fixed maximal-value class is finite by the small-value bound.
- [04: Literature construction and definition check](examinations/04-literature-construction-definition-check.md) — the external witness translates to `IsMember` by reversing blocks and the block list, and the construction is a trailing placement of `M`.
- [05: Construction and infinitude](examinations/05-construction-and-infinitude.md) — the trailing construction works as a mathematical argument, and infinitude follows after a proof for `IsMember`.
- [06: Formalization of the trailing construction](examinations/06-formalize-trailing-construction.md) — the construction is formalized, `infiniteSequence` proves `InfiniteSequence`, and the trailing-value bound fails.
- [07: Central questions for block factorions](examinations/07-blockfactorion-questions.md) — `Project/BlockFactorion` states the characterization questions and the named-construction interface.
- [08: Bushuev construction](examinations/08-bushuev-construction.md) — the trailing construction is named the Bushuev construction, and `bushuevMembers_infinite` proves that its members are infinite.
- [09: Named constructions and the remainder](examinations/09-named-constructions-remainder.md) — the other constructions are named, and the remaining candidates after Bushuev exclusion are recorded.
- [10: Workspace layout for class facts](examinations/10-workspace-folder-layout.md) — the A182478 facts are grouped by construction under `Project/Workspace`, and the old paths re-export them.

## Areas touched

- combinatorics
- factorials
- number-theory
- lean-formalization
- mathlib
- literature
- computation
- project-infrastructure

## Ideas

- Bidirectional pivot construction
- Literature construction near factorials
- Factorial hierarchy positions
- Prove A182478 finite or infinite
- Characterize block-factorion constructions
- Bushuev construction
- Remaining constructions after Bushuev
- Workspace layout for class facts

## Carry forward

- Ranking is a block-cost analysis. Digit positions remain free.
- The leading interval constrains the decimal representation of `n`. The trailing congruence constrains the trailing digits of `n`. Neither statement places the corresponding blocks.
- A placement is feasible only when the concatenation value equals the factorial sum. A general distribution rule for later pivots remains open.
- Each fixed maximal-value class is finite by the existing digit-length bound. That general statement is not yet a named theorem.
- `infiniteSequence` proves `InfiniteSequence`. The proof uses the trailing construction near large factorials, translated into `IsMember`.
- `not_trailingValueBounded` and `not_trailingLargestFinite` follow from the same witnesses.
- Compilation of the external file remains unchecked. The checked proof is the one in this project, on Lean `v4.33.1`.
- The general rule for distributing later pivots remains open.
- The repository goal is a characterization of the constructions that generate block factorions.
- `bushuevMembers_infinite` proves that the Bushuev construction is infinite. Those members are trailing-largest.
- The factorion, single-block, and small-value constructions are finite.
- After Bushuev members are excluded, the remaining candidates are leading-largest members outside that family, trailing-largest members outside that family, middle-pivot members outside both edge classes, palindromic members outside that family, and centered-pivot members.
- No remaining candidate is claimed finite or infinite.
- The class facts live under `Project/Workspace/`. Old `Project.A182478` paths re-export those modules.
