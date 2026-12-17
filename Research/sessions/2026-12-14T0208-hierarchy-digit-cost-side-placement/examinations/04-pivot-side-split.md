# Examination 04: Multiplicity split across a middle pivot

- Session: 2026-12-14T0208-hierarchy-digit-cost-side-placement
- Date: 2026-12-14T02:08:10+00:00
- Areas: combinatorics, factorials, lean-formalization, computation
- Request: Split recovered multiplicities across a middle pivot and its two sides.

## Question

How does a recovered multiplicity distribute across a middle pivot block and the two side collections?

## Prior notes consulted

- `Research/ideas/hierarchy/side-sum-subtraction.md`: shared side values cancel, and the side sums differ by the unmatched factorials.
- `Research/ideas/hierarchy/pivot-tree.md`: ranking applies to pivot-tree sides, and depth and branching bounds remain open.
- `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/06-pivot-tree-link.md`: ranking on leading-largest tails, trailing-largest prefixes, and middle-pivot sides.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478/FactorialRankingPivot.lean`, `Project/A182478/FactorialRanking.lean`, `Project/A182478/PivotTree.lean`
- Searches: `leftBlocks`, `rightBlocks`, `AgreeOutside`, `middlePivot_sideSum_sub_eq_unmatched`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- At an index `i`, `maxBlockCount bs v` equals the left count, plus `1` if the block at `i` has value `v`, plus the right count. Verified in `maxBlockCount_split_at`.
- If the maximal value `M` occurs once and the pivot block has value `M`, neither side contains value `M`. Verified in `sides_miss_unique_max`.
- For a value other than the pivot value, the recovered multiplicity splits between the two sides. Verified in `maxBlockCount_sides_of_ne_pivot`.
- When a side's remainder at its local maximum is dominated, that local multiplicity is the side sum divided by the local factorial. Verified in `side_multiplicity_eq_div_of_remainder_lt`.
- The split sits beside side-sum subtraction: shared side values cancel, and the side sums differ by the unmatched factorials. Verified in `side_split_and_subtraction`.
- On `40585`, the multiplicity of `8` is `1`, the pivot is index `3`, neither side contains `8`, and value `5` occurs once on each side. Verified in `multiplicity_40585`, `unique_max_sides_40585`, and `side_split_40585_counts`.
- On `6402374184741226`, the multiplicity of `18` is `1`, neither side contains `18`, and the sides share `6` once, `4` twice, `7` once, and `2` once. Verified in `multiplicity_A5`, `unique_max_sides_A5`, and `side_split_A5_shared`.
- `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain unproved. The side split constrains how recovered copies are distributed. It does not bound depth or branching, and it does not determine digit positions.

## Literature step map

Not applicable.

## Ideas generated

- Pivot tree of second pivots — `Research/ideas/hierarchy/pivot-tree.md`
- Side-sum subtraction and factorial ranking — `Research/ideas/hierarchy/side-sum-subtraction.md`
- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- A bound on pivot-tree depth or branching still needs a position argument beyond the side split.
- The distribution of copies across the two sides does not fix the digit positions of those copies.
