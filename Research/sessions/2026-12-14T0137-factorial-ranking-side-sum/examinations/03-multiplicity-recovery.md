# Examination 03: Multiplicity recovery

- Session: 2026-12-14T0137-factorial-ranking-side-sum
- Date: 2026-12-14T01:37:35+00:00
- Areas: factorials, number-theory, lean-formalization, computation
- Request: Formalize side-sum subtraction and factorial ranking, recover maximal-block multiplicity when the remainder is dominated, and connect that hierarchy to pivot trees.

## Question

When does a remainder below `M!` recover the multiplicity of `M` as the quotient of the member by `M!`?

## Prior notes consulted

- `Project/A182478/LeadingLargest.lean`: `truncationSum_eq_count_add_remainder` splits a witness as `maxBlockCount bs M * M! + remainderSum bs M`.
- The existing `weakDominance` window is `m ≤ n / M! ≤ m + (k - m) / M`.

## Evidence

- Sources inspected: `Project/A182478/LeadingLargest.lean`, `Project/A182478/FactorialRanking.lean`
- Searches: `maxBlockCount`, `remainderSum`, `digitBudget`
- Commands: `just check-file Project/A182478/FactorialHierarchy.lean` succeeded.

## Findings

- If `remainderSum bs M < M!` and the factorial sum equals `n`, then `maxBlockCount bs M = n / M!`. Verified by `maxBlockCount_eq_div_of_remainder_lt`.
- This recovery is exact under remainder domination, which is stronger than the weak-dominance window.
- If `M ≥ 2`, every block value is at most `M`, and the digit budget of the blocks whose value is not `M` is at most `L < M * digitLength (M - 1)`, then the remainder is below `M!`. Verified by `remainderSum_lt_factorial_of_ranking`.
- Under the same ranking condition, the multiplicity is the quotient. Verified by `maxBlockCount_eq_div_of_ranking`.
- The digit budget of the non-`M` blocks is at most `digitLength n`. If `digitLength n < M * digitLength (M - 1)`, the multiplicity is the quotient. Verified by `maxBlockCount_eq_div_of_digitLength`.
- For `145` with blocks `1|4|5`, the multiplicity of `5` equals `145 / 5!`. Verified by `recovery_145`.
- For `40585` with blocks `4|0|5|8|5`, the multiplicity of `8` equals `40585 / 8!`. Verified by `recovery_40585`.
- For `6402374184741226` with `exampleBlocksA5`, the multiplicity of `18` equals `6402374184741226 / 18!`. Verified by `recovery_A5`.

## Literature step map

Not applicable.

## Ideas generated

- Side-sum subtraction and factorial ranking — `Research/ideas/hierarchy/side-sum-subtraction.md`

## Open points

- Recovery gives the multiplicity of a dominated maximal value. It does not give the positions of those blocks.
