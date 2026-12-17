# Examination 01: Side-sum subtraction identities

- Session: 2026-12-14T0137-factorial-ranking-side-sum
- Date: 2026-12-14T01:37:35+00:00
- Areas: combinatorics, factorials, lean-formalization, computation
- Request: Formalize side-sum subtraction and factorial ranking, recover maximal-block multiplicity when the remainder is dominated, and connect that hierarchy to pivot trees.

## Question

Can the difference of two factorial sums be written as a signed count difference weighted by factorials, so that common block values cancel?

## Prior notes consulted

- `Research/ideas/hierarchy/side-sum-subtraction.md`: the centered witness `6402374184741226` has side sums that agree after `3!` is removed from the left and `12!` is removed from the right.
- `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/03-side-sum-subtraction.md`: the earlier computational observation of that subtraction.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/PivotTree.lean`, `Project/A182478/CombinationResults.lean`
- Searches: `valueCount` already names the number of blocks of a given value in `CombinationResults.lean`, with the same filter length as `maxBlockCount`.
- Commands: `just check-file Project/A182478/FactorialRanking.lean` succeeded.

## Findings

- `Project/A182478/FactorialRanking.lean` expresses the factorial sum as the sum of `maxBlockCount bs v * v!` over the values that occur. Verified by `truncationSum_eq_sum_occurring`.
- The difference of two factorial sums is the sum of `(count_A(v) - count_B(v)) * v!` over the union of occurring values. Verified by `truncationSum_sub_eq_count_diff`.
- If the two lists agree on every value outside a set `U`, the difference is determined by the counts on `U`. Verified by `sideSum_sub_eq_unmatched`.
- A repeated value contributes a multiple of its factorial. Verified by `factorial_dvd_value_contribution`.
- Cancellation is by block value. Padding zeros preserve the value, and `0! = 1! = 1`.
- On `exampleBlocksA5`, the left values are `6, 4, 2, 3, 7, 4` and the right values are `4, 7, 4, 12, 2, 6`. The left sum is `5816` and the right sum is `479007410`. The left sum minus `3!` equals the right sum minus `12!`. Verified by `sideSum_subtraction_A5` and `sideSum_diff_A5`.
- On `40585`, removing `4!` and `0!` from the left side leaves the right-side sum. Verified by `sideSum_subtraction_40585`.
- On `145`, the trailing factorial minus the prefix sum equals `5! - (1! + 4!)`. Verified by `sideSum_subtraction_145`.

## Literature step map

Not applicable.

## Ideas generated

- Side-sum subtraction and factorial ranking — `Research/ideas/hierarchy/side-sum-subtraction.md`

## Open points

- The subtraction identities do not locate the unmatched blocks in the decimal string.
- Other centered witnesses have not been classified by their unmatched side values.
