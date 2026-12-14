# Idea: Bidirectional pivot construction

- Status: active
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/01-ranking-block-cost.md`

## Statement

Factorial ranking is a block-cost analysis. It decides which block values a factorial sum can afford, and it does not decide where those blocks sit.

A positional construction works inward from both extremes of the factorial hierarchy. For multiplicity `m` of a maximal value `M`, the identity `n = m * M! + R` with `0 ≤ R ≤ R_max` places `n` in the interval `[m * M!, m * M! + R_max]`. Shared leading digits of the endpoints constrain the leading digits of `n`. If `S` is the factorial sum of the blocks with value less than `K`, and every other block has value at least `K`, then `n ≡ S (mod K!)`, and therefore `n ≡ S (mod 10 ^ trailingZeroCount K)`.

A construction state can carry the selected multiset, the remaining digit budget, an interval of possible sums, a modular constraint, and the admissible positions of selected blocks. Selecting a large value tightens the interval. Fixing the blocks below the next threshold strengthens the trailing congruence. Placing a block consumes digit positions.

For a witness written `A | M | B`, with written pivot length `ℓ` and with `B` occupying `b` digits, the concatenation is `value(A) * 10 ^ (ℓ + b) + M * 10 ^ b + value(B)`, and the factorial identity is `n = truncationSum left + M! + truncationSum right`. Feasibility of both equations is the placement condition. Later pivots subdivide the same two equations.

Let `Construct(M)` be the members that have a witness whose largest block value is `M`. Each fixed class is finite, by the comparison used for `SmallValueMembers 9`. If `Construct(M)` is nonempty for unbounded `M`, the corresponding members are at least `M!`, hence unbounded. If the sequence is infinite, the maximal values of chosen witnesses are unbounded.

## Motivation

Ranking already recovers multiplicities, digit cost, padding, leftover sums, and side distribution. A construction or an obstruction needs positional constraints as well. A successful construction for unbounded `M` would prove infinitude. A positional contradiction for every construction would prove finiteness. Neither outcome is established by the examination notes.

## Current status

The interval constrains the decimal representation of `n`. It does not constrain the positions of the blocks of value `M`. For a leading-largest witness, the prefix window already identifies the leading block with `M` when the remainder is below the place value. For a middle pivot, the leading digits belong to the left side, so they need not be the digits of `M`. Endpoint digits agree only when the interval stays inside one digit length and does not cross a decimal boundary that changes the shared prefix. The same multiset can still produce different numbers, because placement changes the concatenation.

The trailing congruence constrains the trailing digits of `n`. It does not require the small blocks to occupy the trailing positions. For `K < 5`, `trailingZeroCount K = 0`, so the power of ten gives no trailing-digit information. The existing last-digit lemmas still apply through the factorials of values less than `5`. The stronger modulus is `K!` itself. The modulus strengthens only after the blocks of value less than `K` are fixed, including their multiplicities.

The written pivot length includes padding zeros, so it need not equal `digitLength M`. The padded block `[0, 2]` in `6402374184741226` is the existing example. The factorial sum depends on the partition of the side digits. A general rule for distributing the second-largest value, or the largest and then the smallest, remains open.

Values `0` and `1` both have factorial `1`. The finiteness bound uses `blockValue b ≤ M` directly, so that comparison stays separate from factorial comparison. A member may have witnesses with different maxima. That does not change the class comparison.

The December 2026 construction places a large value `M` as the trailing block. That construction is formalized, and `infiniteSequence` proves `InfiniteSequence`. It is one trailing placement. It does not settle the general pivot distribution rule.

## Next check

The placement method is named in `Project/BlockFactorion/Classes/BidirectionalPivot.lean`. Every member has a pivot-equation split, so this strategy currently names the whole sequence. A general distribution rule remains open.
