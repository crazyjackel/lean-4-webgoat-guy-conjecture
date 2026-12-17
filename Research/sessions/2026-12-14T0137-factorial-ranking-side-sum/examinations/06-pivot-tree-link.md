# Examination 06: Ranking on pivot-tree sides

- Session: 2026-12-14T0137-factorial-ranking-side-sum
- Date: 2026-12-14T01:37:35+00:00
- Areas: combinatorics, factorials, lean-formalization, computation
- Request: Formalize side-sum subtraction and factorial ranking, recover maximal-block multiplicity when the remainder is dominated, and connect that hierarchy to pivot trees.

## Question

How do side-sum subtraction and factorial ranking apply to leading-largest, trailing-largest, and middle-pivot witnesses, and how does the second hierarchy level relate to a next-highest pivot?

## Prior notes consulted

- `Research/ideas/hierarchy/pivot-tree.md`: a middle-pivot witness has a tree of local pivots. `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain open.
- `Research/ideas/hierarchy/centered-pivot-construction.md`: `6402374184741226` is centered, and its sides differ by `12! − 3!`.

## Evidence

- Sources inspected: `Project/A182478/PivotTree.lean`, `Project/A182478/FactorialRanking.lean`, `Project/A182478/FactorialHierarchy.lean`
- Searches: `localPivotIndex`, `NextHighestPivot`, `leftBlocks`, `rightBlocks`
- Commands: `just check-file Project/A182478/FactorialRankingPivot.lean` succeeded. `lake build Project` succeeded. `just check` stopped at `mk_all --check`, because the middle-band imports remain commented out.

## Findings

- For a leading-largest witness, the tail is the opposing collection. If the leading value is at least `2`, every tail factorial is strictly smaller, and the tail digit budget is below the ranking threshold, then the tail sum is strictly less than the leading factorial. Verified by `leading_largest_ranking`. Under the digit-length ranking condition, the leading multiplicity is the quotient. Verified by `leading_largest_multiplicity`.
- For a trailing-largest witness, the prefix is the opposing collection. The corresponding statements are `trailing_largest_ranking` and `trailing_largest_multiplicity`.
- On `145`, the prefix sum of `1|4` is strictly less than `5!`. Verified by `trailing_ranking_145`.
- For a middle-pivot witness, the two sides together carry the factorial sum after the pivot block is removed. Verified by `middlePivot_sides_sum`.
- After shared side values cancel, the side sums differ by the unmatched factorials. Verified by `middlePivot_sideSum_sub_eq_unmatched`. On `exampleBlocksA5`, the right sum minus the left sum equals `12! - 3!`. Verified by `middlePivot_sideSum_sub_A5`.
- Each nonempty side has a local maximum from `localPivotIndex`. When that side's digit budget satisfies ranking at its local maximum, and the other side values are strictly smaller, the local maximum dominates the side sum. Verified by `middlePivot_side_local_max_dominates`.
- If the maximal value occurs once, a next-highest pivot has the largest factorial among the blocks of every other value. When remaining blocks exist, that factorial is the factorial of the next maximal value, which is the second hierarchy level. Verified by `nextHighest_factorial_eq_second_level`.
- If several blocks share the maximal value, a next-highest pivot has the same factorial as the largest factorial. Verified by `nextHighest_factorial_eq_largest_of_repeated`.
- On `40585`, the next maximal value after `8` is `5`, and the largest remaining factorial is `5!`. On `exampleBlocksA5`, the next maximal value after `18` is `12`, and the largest remaining factorial is `12!`.
- `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain unproved. Ranking supplies magnitude and multiplicity information. A depth or branching bound still needs a position argument.
- No finiteness claim is made for A182478 or for the middle-pivot class.

## Literature step map

Not applicable.

## Ideas generated

- Pivot tree of second pivots — `Research/ideas/hierarchy/pivot-tree.md`
- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- Ranking does not yet constrain block positions enough to bound pivot-tree depth or branching.
- The middle-band modules remain outside the project build.
