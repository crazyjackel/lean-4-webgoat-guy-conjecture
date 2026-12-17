# Examination 02: Existence of a pivot-tree step

- Session: 2026-12-13T2047-pivot-tree
- Date: 2026-12-13T20:47:25+00:00
- Areas: combinatorics, lean-formalization, factorials
- Request: Prove that a middle-pivot witness has a tree step, and relate a next-highest pivot to `HasSecondPivot`.

## Question

Does every middle-pivot witness admit a pivot-tree step, and does a next-highest pivot exist when the list has at least two blocks?

## Prior notes consulted

- `Research/sessions/2026-12-13T2047-pivot-tree/examinations/01-pivot-tree-definitions.md`: nonempty side sets are leading-largest, trailing-largest, or middle-pivot.
- `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`: `PivotTreeStep` asks for a middle pivot whose left or right side is leading-largest, trailing-largest, or middle-pivot.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/PivotTree.lean`
- Searches: `HasMiddlePivot`, `PivotTreeStep`, `NextHighestPivot`, `HasSecondPivot`, `IsPivotIndex`
- Commands: `lake build Project.A182478.PivotTree` succeeded.

## Findings

- Every middle-pivot witness has a pivot-tree step. Verified by `pivotTreeStep_of_middlePivot`. The left side of a middle pivot is nonempty, so it is leading-largest, trailing-largest, or middle-pivot.
- Both side sets of a middle pivot are classified. Verified by `middlePivot_sides_classified`. The tree can branch when both sides are themselves middle-pivot. `PivotTreeBranches` records that situation.
- An empty side set fails all three predicates, which is why the middle-pivot hypotheses that make both sides nonempty are used.
- `largestFactorial` equals the factorial at a maximal index. Verified by `isPivotIndex_of_max`, using that every block factorial is at most `largestFactorial` and that the fold of maxima is at most a common upper bound.
- A next-highest factorial index exists among the blocks other than a chosen maximal index, whenever the list has at least two blocks. Verified by `exists_nextHighestPivot`. The remaining indices form a nonempty finite set, and `Finset.exists_max_image` selects a maximal factorial among them.
- A next-highest pivot is a second pivot. Verified by `hasSecondPivot_of_nextHighestPivot` and `nextHighestPivot_imp_hasSecondPivot`.
- A list with at least two blocks has a second pivot. Verified by `hasSecondPivot_of_two_le_length`. A middle-pivot witness has at least three blocks, so it has a second pivot. Verified by `hasSecondPivot_of_middlePivot`.
- The second pivot is maximal among the blocks other than one maximal index. Its factorial may equal the largest factorial when several blocks share the maximum.

## Literature step map

Not applicable.

## Ideas generated

- Pivot tree of second pivots — `Research/ideas/hierarchy/pivot-tree.md`
- Middle-pivot remainder — `Research/ideas/membership-classes/middle-pivot-remainder.md`

## Open points

- Existence of a second pivot does not bound the side sets.
- The next-highest index is not required to lie in a side set of the chosen maximal index.
