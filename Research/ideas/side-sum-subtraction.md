# Idea: Side-sum subtraction and factorial ranking

- Status: formalized
- Areas: combinatorics, factorials, computation
- Origin: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/03-side-sum-subtraction.md`

## Statement

If two collections of block values agree as multisets except for specified unmatched values, their factorial sums differ by the difference of those unmatched factorials. A repeated value `v` contributes a multiple of `v!`, so its multiplicity is limited by the size of the member relative to `v!`.

On the centered witness `6|4|02|3|7|4|18|4|7|4|12|2|6` of `6402374184741226`, the two sides share `6` once, `4` twice, `7` once, and `2` once. The unmatched values are `3` on the left and `12` on the right. The left sum minus `3!` equals the right sum minus `12!`, and both remainders are `5810`. The side sums therefore differ by `12! − 3!`. The match is a multiset match, not a digit palindrome.

The number `4320` is `3! × 6!`. The product `3! × 12!` is `2874009600`. Both products divide `18!`, because a larger factorial is divisible by every smaller factorial.

## Motivation

Subtracting the unmatched factorials isolates the part of a centered witness whose side values agree. Equal remainders explain why one side matches the other except for those values. Multiples of a repeated factorial rank how often that factorial can occur.

## Current status

`Project/A182478/FactorialRanking.lean` proves the value-cancellation identities and the packed ranking comparison. On `6402374184741226`, the left sum minus `3!` equals the right sum minus `12!`. On `40585`, removing `4!` and `0!` from the left side leaves the right-side sum.

`Project/A182478/FactorialHierarchy.lean` proves that a remainder below `M!` recovers `maxBlockCount` as `n / M!`, and that ranking supplies that remainder bound. Every maximal value at least `4096` satisfies the ranking digit condition. The hierarchy extracts those multiplicities while the remainder stays dominated.

`Project/A182478/FactorialRankingPivot.lean` applies the same ranking to leading-largest tails, trailing-largest prefixes, and middle-pivot sides. When the maximal value occurs once, a next-highest pivot matches the second hierarchy level. Repeated maximal values are kept separate.

The hierarchy does not locate the recovered blocks. No finiteness claim is made.

`Project/A182478/FactorialPositions.lean` relates the multiplicity split to side-sum subtraction: shared side values cancel, and the side sums differ by the unmatched factorials. On `40585` and `6402374184741226`, the recovered multiplicities split across the pivot block and the two sides. On the centered witness, the sides share `6`, `4`, `7`, and `2`.

## Next check

Check whether other centered witnesses have side multisets that agree after a small set of unmatched values is removed, or look for a constraint on the digit positions of the recovered blocks.
