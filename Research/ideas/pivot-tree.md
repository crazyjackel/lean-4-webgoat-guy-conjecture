# Idea: Pivot tree of second pivots

- Status: active
- Areas: combinatorics, lean-formalization, computation
- Origin: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`

## Statement

If side-set size bounds do not settle finiteness, search for a second pivot of equal or smaller size in each side set and build a tree of pivots.
The tree is attached to a witness. A nonempty side set has a local maximal-factorial index, and the side sets of that local pivot are the children.

## Motivation

A finite tree would support finiteness. An infinite family of trees would support infiniteness.
A finite tree for one witness does not by itself prove finiteness of the middle-pivot class, because the depth can grow with the number of blocks.

## Current status

`Project/A182478/PivotTree.lean` defines the local pivot, the children, the pivot-tree depth, and the branching count.
A middle-pivot witness has at least three blocks, and both side sets are nonempty.
A nonempty side set is leading-largest, trailing-largest, or middle-pivot.
Every middle-pivot witness has a pivot-tree step.
Each child is strictly shorter than the parent list, and the depth is at most the list length.
A next-highest pivot exists when the list has at least two blocks, and a next-highest pivot is a second pivot.
`40585` does not branch at the root. `6402374184741226` is centered, both sides are middle-pivot, and the branches end at leading-largest, trailing-largest, or singleton sides.
`145` is trailing-largest, so it is not a middle-largest example.
`PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain named claims.

## Next check

Bound the pivot-tree depth or the number of branches, or bound the side sets by `SideSetBound` or `SideSetLengthBound`. Decide whether the middle-pivot members outside both edge classes are finite.
