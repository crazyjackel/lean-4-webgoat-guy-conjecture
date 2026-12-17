# Examination 03: Pivot trees of the known middle-largest examples

- Session: 2026-12-13T2047-pivot-tree
- Date: 2026-12-13T20:47:25+00:00
- Areas: combinatorics, computation, factorials
- Request: Record the pivot trees of `40585` and `6402374184741226`, including whether the tree branches.

## Question

How do the known middle-largest witnesses decompose, and which of them branch at the root?

## Prior notes consulted

- `Research/sessions/2026-12-13T1102-a182478/examinations/03-known-examples.md`: membership of `145`, `40585`, and `6402374184741226`.
- `Research/ideas/hierarchy/centered-pivot-construction.md`: `6402374184741226` has the largest block in the center, with repeated values on both sides.
- `Research/ideas/hierarchy/pivot-tree.md`: the next check was to compute second pivots for known middle-pivot members and record whether the tree branches.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/PivotTree.lean`
- Searches: `exampleBlocksA5`, `mem_40585`, `trailing_largest_145`
- Commands: `lake build Project.A182478.PivotTree` succeeded. Fixed examples use `decide`.

## Findings

- `40585` with blocks `4|0|5|8|5` is middle-pivot. Verified by `hasMiddlePivot_40585`. The maximum is at `8!`, index `3`. The maximum index is unique, by `unique_max_index_40585`.
- The left side of that pivot is `4|0|5`, which is trailing-largest. Verified by `trailingIsLargest_left_40585`. The right side is the single block `5`, which is leading-largest. Verified by `leadingIsLargest_right_40585`.
- Neither side of `40585` is middle-pivot. Verified by `not_middlePivot_left_40585` and `not_middlePivot_right_40585`. The tree does not branch at the root. Verified by `not_pivotTreeBranches_40585`.
- `6402374184741226` with blocks `6|4|02|3|7|4|18|4|7|4|12|2|6` is middle-pivot and centered. Verified by `hasMiddlePivot_A5` and `centeredPivot_A5`. The maximum is at `18!`, index `6`, and `13 / 2 = 6`.
- Both sides of that pivot are middle-pivot, so the tree branches. Verified by `pivotTreeBranches_A5`. The left side has maximum `7!`. The right side has maximum `12!`.
- The same witness has repeated block values across the pivot. Verified by `repeatedFactorials_A5`, using the value `4` on both sides.
- The left branch of `6402374184741226` splits into `6|4|02|3`, which is leading-largest, and the singleton `4`. Verified by `leadingIsLargest_left_of_left_A5` and `singleton_right_of_left_A5`.
- The right branch splits into `4|7|4`, which is middle-pivot, and `2|6`, which is trailing-largest. Verified by `hasMiddlePivot_left_of_right_A5` and `trailingIsLargest_right_of_right_A5`.
- The remaining middle-pivot side `4|7|4` splits into the singletons `4` and `4`, both leading-largest. Verified by `singleton_left_of_left_of_right_A5` and `singleton_right_of_left_of_right_A5`.
- `145` with blocks `1|4|5` is trailing-largest and not middle-pivot. Verified by `not_middleLargest_145`. It is not a middle-largest example.
- Both middle-largest examples have a pivot-tree step and a second pivot, by the general theorems applied to these witnesses.

## Literature step map

Not applicable.

## Ideas generated

- Centered pivot construction — `Research/ideas/hierarchy/centered-pivot-construction.md`
- Pivot tree of second pivots — `Research/ideas/hierarchy/pivot-tree.md`

## Open points

- The known examples show both a non-branching tree and a branching tree. They do not bound the depth or the number of branches of an arbitrary middle-pivot witness.
- These computations do not prove finiteness of either edge class, and they do not prove finiteness of middle-pivot members outside both edge classes.
