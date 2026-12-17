# Examination 03: Pivot equation and maximal-value classes

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:24:33+00:00
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Examine the constructive pivot equation, the combined construction state, and the maximal-value classes.

## Question

What positional equation relates a maximal block to the concatenation of its sides, and how do fixed maximal-value classes bear on finiteness or infiniteness?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/02-leading-intervals-trailing-congruences.md`: largest values constrain a magnitude interval, and smallest values constrain a trailing congruence.
- `Research/ideas/hierarchy/pivot-tree.md`: a middle-pivot witness has a tree of local pivots, and depth and branching bounds remain open.
- `Research/ideas/hierarchy/centered-pivot-construction.md`: `6402374184741226` is a centered pivot whose sides share several values.
- `Research/ideas/local-constraints/small-value-finite-members.md`: members with a witness of block values at most `9` are finite.
- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`: the bound `n ≤ digitLength n * 9!` makes that class finite.
- `Research/ideas/membership-classes/remaining-infinite-class.md`: an infinite sequence would leave a longer leading-largest class, a trailing-largest class, or a middle-pivot class.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/FactorialRankingPivot.lean`, `Project/A182478/FactorialPositions.lean`, `Project/A182478/PivotTree.lean`, `Project/A182478/SmallValueMembers.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/FactorialHierarchy.lean`, `Project/A182478/LeadingValue.lean`
- Searches: `truncationSum_split_at`, `leftBlocks`, `rightBlocks`, `HasMiddlePivot`, `blockValue`, `blockPadding`, `padding_02`, `SmallValueMembers`, `AllBlockValuesAtMost`, `digitLength_lt_digitBound_of_max_value`, `maximalBlockValue`, `digitLength_le_two_mul_factorial_digits`
- Mathlib: `Nat.ofDigits_append` in `Mathlib/Data/Nat/Digits/Defs.lean`, `Nat.ofDigits_digits`
- Commands: none. No Lean declaration was added.

## Findings

### Construction state

- A construction state can carry the selected block multiset, the remaining digit budget, an interval of possible factorial sums, a modular constraint on those sums, and the admissible positions of the selected blocks.
- Selecting a large value tightens the interval, by the remainder bound recorded in examination 02.
- Fixing the blocks below the next threshold strengthens the trailing congruence, once those multiplicities are chosen.
- Placing a block consumes digit positions and fixes a segment of the concatenation.
- These three operations constrain one another. The state is a description of the construction space. It is not yet a placement theorem.
- A general strategy for distributing the largest value and then the second-largest value, or the largest value and then the smallest value, remains open.

### Pivot equation

- Write a witness with a chosen block of value `M` as the concatenation `A | M | B`, where `A` is the digit string before that block and `B` is the digit string after it.
- Let `ℓ` be the written length of the block representing `M`, and let `b` be the number of digits in `B`. The decimal value of the concatenation is

  `value(A) * 10 ^ (ℓ + b) + M * 10 ^ b + value(B)`,

  where `value` of a most-significant-first digit string is `Nat.ofDigits 10` of the reversed string, the same convention as `blockValue`.
- This expansion follows from `Nat.ofDigits_append`: the value of a concatenation is the value of the low part, plus the value of the high part times `10` raised to the length of the low part. Applying the identity twice separates `A`, the pivot block, and `B`.
- If `A` is empty, its value is `0`. If `B` is empty, then `b = 0` and the low term is `0`.
- The same witness satisfies the factorial identity

  `n = truncationSum left + M! + truncationSum right`,

  which is `truncationSum_split_at` when the chosen block has value `M` and the factorial sum equals `n`.
- `ℓ` is the written block length, including padding zeros, so it need not equal `digitLength M`. The block `[0, 2]` has value `2` and padding `1`, and it occurs in the witness of `6402374184741226`. A leading block of a positive member is canonical, so its length is `digitLength M` and its padding is `0`, by `leading_block_length_eq_digitLength` and `leading_block_padding_zero`. An interior or trailing block may be padded.
- The factorial sum of a side depends on the partition of that side's digits. The same side integer can have more than one partition, and different partitions can have different factorial sums.
- A placement is feasible only when the concatenation value equals the factorial sum. The two equations are the placement condition for one chosen block.
- A later pivot on the left side or the right side subdivides the same two equations. The side factorial sums are themselves truncation sums of shorter witnesses only when the side is read as a block list. The side digits still have to concatenate to the side value.
- For `40585` with blocks `4|0|5|8|5`, the maximal value `8` sits at index `3`. The concatenation equation and the factorial identity both hold for that witness. For `6402374184741226`, the maximal value `18` sits at index `6`, and the padded block `[0, 2]` shows that the written length can exceed the digit length of the value.
- No general rule is established for choosing the position of the largest block, then distributing the second-largest block, while preserving both equations.

### Maximal-value classes

- Let `Construct(M)` be the set of members that have a witnessing truncation whose largest block value is `M`. A witness with largest block value `M` has every block value at most `M`.
- Such a witness satisfies `n ≤ digitLength n * M!`, by the same comparison used in `smallValue_sum_le_nine` and in `truncationSum_le_digitLength_mul`. The digit length is then bounded by the argument of `digitLength_lt_digitBound_of_max_value`, which already treats an arbitrary maximal value `M`. A bounded digit length bounds `n`, so each fixed class is finite.
- `SmallValueMembers B` is the set of members that have a witness whose block values are all at most `B`. It is the union of the classes whose largest block value is at most `B`, allowing a member to enter through any such witness. The proved finiteness of `SmallValueMembers 9` is the case `B = 9` of that bound.
- Values `0` and `1` both have factorial `1`. A largest block value of `0` means every block has value `0`, and the member equals the number of blocks. A largest factorial of `1` allows values `0` and `1`. Both cases remain inside a fixed bound on block values, so the same digit-length argument applies. Factorial comparison with value comparison is unnecessary for the finiteness bound, because the bound uses `blockValue b ≤ M` directly.
- The general finiteness statement for an arbitrary bound `B`, and the named class `Construct(M)`, are not yet formalized. The argument is the existing small-value argument with `9!` replaced by `M!`.
- If `Construct(M)` is nonempty for unbounded `M`, each such member has a block of value `M`, so the member is at least `M!`. The members are unbounded, and `seq` is infinite.
- If `seq` is infinite, the maximal values of chosen witnesses are unbounded. For each `M`, the members that have a witness of largest block value at most `M` form a finite set, by the same bound. An infinite set cannot sit inside that finite set, so some member has largest block value greater than `M` in every witnessing truncation. A member may have witnesses with different maxima. That does not change the equivalence.
- Therefore `seq` is infinite if and only if `Construct(M)` is nonempty for unbounded `M`. This equivalence is a mathematical consequence of the fixed-class bound. It is not yet a named theorem, and neither `FiniteSequence` nor `InfiniteSequence` is claimed here.
- A successful construction that produces a member of `Construct(M)` for unbounded `M` would prove infinitude. A proof that every attempted construction meets a positional contradiction would prove finiteness. Neither outcome is established inside this project by the present examination.
- The literature check in examination 04 studies one construction that starts from a maximal value `M` and places that value as the trailing block.

## Literature step map

Not applicable.

## Ideas generated

- Bidirectional pivot construction — `Research/ideas/constructions/bidirectional-pivot-construction.md`
- Pivot tree of second pivots — `Research/ideas/hierarchy/pivot-tree.md`
- Small-value finite members — `Research/ideas/local-constraints/small-value-finite-members.md`

## Open points

- The pivot equation is the placement condition. A strategy that preserves both equations for unbounded maximal values is still open.
- Fixed maximal-value finiteness and the infinitude equivalence are ready for formalization, and they are not formalized in this session.
- `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain unproved.
