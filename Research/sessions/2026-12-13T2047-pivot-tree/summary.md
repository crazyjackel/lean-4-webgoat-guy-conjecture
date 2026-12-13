# Session summary: 2026-12-13T2047-pivot-tree

## Examinations

- [01: Pivot-tree definitions](examinations/01-pivot-tree-definitions.md) — local pivots, children, and depth are defined, and the depth is at most the list length
- [02: Existence of a pivot-tree step](examinations/02-pivot-tree-step.md) — every middle-pivot witness has a tree step, and a next-highest pivot exists when the list has at least two blocks
- [03: Pivot trees of the known middle-largest examples](examinations/03-known-example-branching.md) — `40585` does not branch at the root, and `6402374184741226` branches

## Areas touched

- combinatorics
- lean-formalization
- mathlib
- computation
- factorials

## Ideas

- Pivot tree of second pivots
- Middle-pivot remainder
- Centered pivot construction

## Carry forward

- Side-set size bounds remain the earlier route. The tree does not replace `SideSetBound` or `SideSetLengthBound`.
- `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain named claims.
- Finiteness of middle-pivot members outside both edge classes remains open.
- These results do not prove finiteness of either edge class.
