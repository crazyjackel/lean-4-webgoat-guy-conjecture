# Idea: Side-sum subtraction and factorial ranking

- Status: inbox
- Areas: combinatorics, factorials, computation
- Origin: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/03-side-sum-subtraction.md`

## Statement

If two collections of block values agree as multisets except for specified unmatched values, their factorial sums differ by the difference of those unmatched factorials. A repeated value `v` contributes a multiple of `v!`, so its multiplicity is limited by the size of the member relative to `v!`.

On the centered witness `6|4|02|3|7|4|18|4|7|4|12|2|6` of `6402374184741226`, the two sides share `6` once, `4` twice, `7` once, and `2` once. The unmatched values are `3` on the left and `12` on the right. The left sum minus `3!` equals the right sum minus `12!`, and both remainders are `5810`. The side sums therefore differ by `12! − 3!`. The match is a multiset match, not a digit palindrome.

The number `4320` is `3! × 6!`. The product `3! × 12!` is `2874009600`. Both products divide `18!`, because a larger factorial is divisible by every smaller factorial.

## Motivation

Subtracting the unmatched factorials isolates the part of a centered witness whose side values agree. Equal remainders explain why one side matches the other except for those values. Multiples of a repeated factorial rank how often that factorial can occur.

## Next check

Check whether other centered witnesses have side multisets that agree after a small set of unmatched values is removed.
