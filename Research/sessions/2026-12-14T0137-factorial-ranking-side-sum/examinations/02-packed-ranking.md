# Examination 02: Packed factorial ranking

- Session: 2026-12-14T0137-factorial-ranking-side-sum
- Date: 2026-12-14T01:37:35+00:00
- Areas: factorials, combinatorics, lean-formalization
- Request: Formalize side-sum subtraction and factorial ranking, recover maximal-block multiplicity when the remainder is dominated, and connect that hierarchy to pivot trees.

## Question

When does a largest remaining block value dominate the factorial sum of an opposing collection whose values are at most one less?

## Prior notes consulted

- `Research/ideas/hierarchy/side-sum-subtraction.md`: the informal bound uses real division, and leftover digits still contribute.
- `Project/A182478/LargeRemainder.lean`: `packedRemainderBound` and the tighter packed remainder bound already charge leftover digits.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/LeadingValue.lean`
- Searches: `block_length_ge_digitLength` applies to a nonzero block value. A block of value `0` occupies at least one digit and contributes `1`.
- Commands: `just check-file Project/A182478/FactorialRanking.lean` succeeded.

## Findings

- Integer division alone is too small, because leftover digits still contribute. The packed bound used here is `packedFactorialBound`.
- For `K = 0`, the bound is the digit budget `L`. For `K ≥ 1`, it is `(L / digitLength K) * K! + (L % digitLength K) * (K - 1)!`.
- A collection of valid blocks with values at most `K` and digit budget at most `L` has factorial sum at most that packed bound. Verified by `truncationSum_le_packedFactorialBound`.
- For `K ≥ 1` and `L < (K + 1) * digitLength K`, the packed bound is strictly less than `(K + 1)!`. The leftover estimate is uniform in `K`. Verified by `packedFactorialBound_lt_succ_factorial`.
- If `A` contains a block of value `j ≥ 2`, every value of `B` is at most `j - 1`, the digit budget of `B` is at most `L`, and `L < j * digitLength (j - 1)`, then `truncationSum B < truncationSum A`. Verified by `factorial_ranking_gt`.
- The same comparison applies after common values have been cancelled. Verified by `factorial_ranking_after_cancel`.
- The threshold `j ≥ 2` is part of the comparison, because factorial comparison is value comparison from that point, and the opposing maximum is then at most `j - 1`.

## Literature step map

Not applicable.

## Ideas generated

- Side-sum subtraction and factorial ranking — `Research/ideas/hierarchy/side-sum-subtraction.md`

## Open points

- The ranking comparison bounds magnitude. It does not constrain where the dominant block sits in the decimal string.
