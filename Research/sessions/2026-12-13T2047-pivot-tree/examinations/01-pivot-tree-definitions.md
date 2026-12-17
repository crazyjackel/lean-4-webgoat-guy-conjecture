# Examination 01: Pivot-tree definitions

- Session: 2026-12-13T2047-pivot-tree
- Date: 2026-12-13T20:47:25+00:00
- Areas: combinatorics, lean-formalization, mathlib
- Request: Begin the pivot-tree formalization for middle-largest block factorions.

## Question

How should a pivot tree be attached to a middle-largest witness, and which local definitions make the decomposition terminate?

## Prior notes consulted

- `Research/ideas/hierarchy/pivot-tree.md`: the tree was proposed as a search for a second pivot in each side set.
- `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`: `HasSecondPivot`, `NextHighestPivot`, and `PivotTreeStep` were named before this development.
- `Research/ideas/membership-classes/middle-pivot-remainder.md`: middle-pivot members outside both edge classes remain the open remainder.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/PivotClass.lean`, `Project/A182478/PivotTree.lean`
- Searches: `exists_max_blockFactorial`, `Finset.exists_max_image`, `List.getD_eq_getElem`
- Commands: `lake build Project.A182478.PivotTree` succeeded; `just check-file` on `Project/A182478/PivotTree.lean` and `Project.lean` succeeded; `just check` succeeded.

## Findings

- The tree belongs to a witness. One member can have more than one truncation, so the decomposition is a property of a block list.
- A middle-pivot witness has at least three blocks. Both side sets of a middle pivot are nonempty. Verified by `middlePivot_length_ge_three`, `middlePivot_left_ne_nil`, and `middlePivot_right_ne_nil`.
- A nonempty block list is leading-largest, trailing-largest, or middle-pivot. The proof uses a maximal-factorial index: the first index gives leading-largest, the last index gives trailing-largest, and an interior maximum gives a middle pivot. Verified by `nonempty_leading_or_trailing_or_middle`.
- The local pivot of a nonempty side set is a maximal-factorial index, chosen by `localPivotIndex`. The children of that side are `leftChild` and `rightChild`, the side sets of the local pivot.
- Each child is strictly shorter than the parent list. Verified by `leftChild_length_lt` and `rightChild_length_lt`. The left child has length equal to the local index, which is strictly less than the parent length. The right child is a suffix of a nonempty list after dropping at least one block.
- `pivotTreeDepth` is defined by well-founded recursion on list length. A list with no interior maximum has depth `0`. A middle-pivot list has depth one more than the larger depth of its two sides, using the chosen middle-pivot index.
- The depth is at most the list length. Verified by `pivotTreeDepth_le_length`. Each side of a middle pivot is at most two blocks shorter than the parent, so the recursive bound stays within the length.
- `pivotTreeBranchCount` counts nodes at which both sides are middle-pivot, plus the branch counts of the sides.
- A uniform bound on depth is named `PivotTreeDepthBounded`. A uniform bound on the number of branching nodes is named `PivotTreeBranchingBounded`. Neither bound is proved. The depth of one witness is at most its block count, and the block count is not bounded here.
- A finite tree for one witness does not prove finiteness of `MiddlePivotMembers`. `FiniteSequence`, `InfiniteSequence`, `LeadingLargestFinite`, and `TrailingLargestFinite` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Pivot tree of second pivots — `Research/ideas/hierarchy/pivot-tree.md`

## Open points

- Side-set size bounds remain the earlier route. The tree does not replace `SideSetBound` or `SideSetLengthBound`.
- A bound on pivot-tree depth, or on the number of branches, remains open.
- Finiteness of middle-pivot members outside both edge classes remains open.
