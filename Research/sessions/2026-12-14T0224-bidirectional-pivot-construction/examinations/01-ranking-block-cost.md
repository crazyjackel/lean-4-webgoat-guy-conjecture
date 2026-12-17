# Examination 01: Ranking as block-cost analysis

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:24:33+00:00
- Areas: combinatorics, factorials, lean-formalization
- Request: Examine bidirectional pivot construction, treating factorial ranking as a block-cost analysis rather than a positional analysis.

## Question

Does factorial ranking decide which blocks a member can afford, and does it decide where those blocks must occur?

## Prior notes consulted

- `Research/ideas/hierarchy/factorial-hierarchy-positions.md`: multiplicity recovery does not locate recovered blocks. Digit cost, padding, leftover sums, and side placement leave digit positions free.
- `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/05-hierarchy-step.md`: the hierarchy recovers dominated multiplicities and does not locate those blocks.
- `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/01-digit-cost.md`: recovered copies consume a minimum number of digits.
- `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/04-pivot-side-split.md`: a middle pivot splits each recovered multiplicity across the pivot block and its two sides.
- `Research/sessions/2026-12-14T0218-leading-largest-hierarchy-constraints/examinations/01-leading-block-split.md`: the leading multiplicity splits into the leading block and later copies, and later positions remain free.
- `Research/sessions/2026-12-14T0218-leading-largest-hierarchy-constraints/summary.md`: the hierarchy constraints bound repetition, tail digit cost, padding, and the leftover sum, and they do not bound the leading value.

## Evidence

- Sources inspected: `Project/A182478/FactorialRanking.lean`, `Project/A182478/FactorialHierarchy.lean`, `Project/A182478/FactorialPositions.lean`, `Project/A182478/FactorialRankingPivot.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: `maxBlockCount`, `remainderSum`, `hierarchyExtract`, `minDigitCost`, `blockPadding`, `maxBlockCount_split_at`, `maxBlockCount_leading_split`, `packedFactorialBound`
- Commands: none. This examination reads existing declarations and does not add Lean statements.

## Findings

- Factorial ranking is a block-cost analysis. It decides which block values a factorial sum can afford, and how often a dominated value can occur. It does not decide the digit positions of those blocks.
- `truncationSum_eq_count_add_remainder` writes a witness as `maxBlockCount bs M * M! + remainderSum bs M`. The identity depends on the multiset of block values. It does not depend on the order of the blocks.
- `value_contribution_mul` records that a repeated value `v` contributes `maxBlockCount bs v * v!`. The contribution is a cost charged to the factorial sum.
- `maxBlockCount_eq_div_of_remainder_lt` recovers the multiplicity of `M` as `n / M!` when `remainderSum bs M < M!`. The recovered quantity is a count.
- `hierarchyExtract` and `hierarchyExtractByRanking` repeat that recovery while the current remainder stays dominated. The output is a list of value-multiplicity pairs.
- `packedFactorialBound K L` bounds the factorial sum of blocks with values at most `K` and digit budget at most `L`. The bound charges digit consumption. It does not assign positions.
- `minDigitCost v` is the minimum number of digits occupied by a block of value `v`. `value_digit_cost_le_budget` says that blocks of value `v` occupy at least their multiplicity times that minimum. `totalMinDigitCost_le_digitLength` says that the sum of those costs is at most `digitLength n`.
- `blockPadding` accounts for digits beyond the minimum length. Padding changes the written length and preserves the block value, as `padding_preserves_value` and `padding_02` record for `[0, 2]`.
- `remainderSum_eq_mod_of_lt` identifies a dominated remainder with `n % M!`. The leftover is a remaining cost. It is not a placement.
- `maxBlockCount_split_at` splits a multiplicity across an index and its two sides. `sides_miss_unique_max` says that a unique maximal value carried by the pivot is absent from both sides. The split distributes copies. It does not name their digit positions.
- The leading-largest specializations constrain the same costs more tightly. `maxBlockCount_leading_value` writes the leading multiplicity as one plus the later copies. `leading_block_padding_zero` says that the canonical leading block has padding `0`. `tail_copies_digit_cost` places later copies inside the tail budget. `leading_remainder_le_pred_budget` bounds a leading remainder by the remaining budget times `(M - 1)!`. These statements still leave the digit positions of later copies free.
- The same multiset can be arranged in different orders, and different orders produce different concatenations. Cost therefore constrains feasibility of a multiset without determining the number written by that multiset.
- On `145`, the multiplicity of `5` is `1`, and the leftover is `1! + 4!`. On `40585`, the multiplicity of `8` is `1`, and the sides split the remaining values around index `3`. On `6402374184741226`, the multiplicity of `18` is `1`, `[0, 2]` has padding `1`, and the sides share `6`, `4`, `7`, and `2`. These checks illustrate cost and side distribution. They do not locate the blocks beyond the recorded witnesses.
- No finiteness or infiniteness claim follows from the cost analysis alone. `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`
- Bidirectional pivot construction — `Research/ideas/constructions/bidirectional-pivot-construction.md`

## Open points

- A positional theory has to use magnitude, modular arithmetic, and placement, because ranking supplies cost and multiplicity.
- Digit cost, padding, leftover sums, and side placement still leave digit positions free.
