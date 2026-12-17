# Examination 03: Side-sum subtraction on the centered example

- Session: 2026-12-13T2126-zero-prime-factorial-ranking
- Date: 2026-12-13T21:26:00+00:00
- Areas: combinatorics, factorials, computation
- Request: Add the most useful formulation of the factorial-ranking idea to the idea inbox.

## Question

Why do the two sides of the centered witness of `6402374184741226` differ by `3!` and `12!`?

## Prior notes consulted

- `Research/ideas/hierarchy/centered-pivot-construction.md`: the witness is centered, and the value `4` occurs on both sides.
- `Research/sessions/2026-12-13T2047-pivot-tree/examinations/03-known-example-branching.md`: the left maximum is `7!`, and the right maximum is `12!`.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/PivotTree.lean`, `Project/A182478/TrailingLargest.lean`
- Searches: `exampleBlocksA5`, `factorial_dvd_factorial_of_le`
- Commands: factorial sums of the two sides were compared by direct evaluation. This is computational evidence for the example.

## Findings

- The number `4320` is `3! × 6!`. The product `3! × 12!` is `2874009600`. Both products divide `18!`, because a larger factorial is divisible by every smaller factorial.
- The left values are `6, 4, 2, 3, 7, 4`. The right values are `4, 7, 4, 12, 2, 6`.
- As multisets, the two sides share `6` once, `4` twice, `7` once, and `2` once. The unmatched values are `3` on the left and `12` on the right.
- The left factorial sum is `5816`, and the right factorial sum is `479007410`.
- The left sum minus `3!` is `5810`. The right sum minus `12!` is `5810`. The side sums therefore differ by `12! − 3!`.
- The match is a multiset match. The reverse of the left values is `4, 7, 3, 2, 4, 6`, which is not the right sequence. The member reverses to `6221474814732046`, so it is not a palindrome.
- The useful formulation is that if two collections of block values agree as multisets except for specified unmatched values, their factorial sums differ by the difference of those unmatched factorials. A repeated value `v` contributes a multiple of `v!`.

## Literature step map

Not applicable.

## Ideas generated

- Side-sum subtraction and factorial ranking — `Research/ideas/hierarchy/side-sum-subtraction.md`

## Open points

- Check whether other centered witnesses have side multisets that agree after a small set of unmatched values is removed.
