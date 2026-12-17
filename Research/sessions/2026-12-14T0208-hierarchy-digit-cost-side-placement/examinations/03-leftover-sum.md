# Examination 03: Leftover sum after extraction

- Session: 2026-12-14T0208-hierarchy-digit-cost-side-placement
- Date: 2026-12-14T02:08:10+00:00
- Areas: combinatorics, factorials, lean-formalization, computation
- Request: Identify the leftover sum after a dominated value is extracted.

## Question

What remains of the member after the recovered copies of a dominated value are removed, and how large can that leftover be?

## Prior notes consulted

- `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/05-hierarchy-step.md`: `hierarchy_step` recovers the multiplicity and exposes the remaining factorial sum.
- `Research/ideas/hierarchy/factorial-hierarchy-positions.md`: the hierarchy recovers multiplicities of dominated values.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478/FactorialHierarchy.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: `remainderSum`, `remainingBlocks`, `nextMaximalValue`, `truncationSum_eq_count_add_remainder`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- If `remainderSum bs M < M!` and `truncationSum bs = n`, then `remainderSum bs M = n % M!`. Verified in `remainderSum_eq_mod_of_lt`.
- The leftover equals the factorial sum of `remainingBlocks bs M`, and it equals `n - (n / M!) * M!`. Verified in `remainderSum_eq_remaining_sum` and `remainderSum_eq_sub_div_mul`.
- If every remaining value is at most `B`, the leftover is at most the remaining block count times `B!`. The remaining block count is at most the leftover digit budget, because every block occupies at least one digit. Verified in `remainderSum_le_remaining_count_mul`, `remainingBlocks_length_le_digitBudget`, and `remainderSum_le_digitBudget_mul`.
- When the next remainder is dominated, the same identity applies at the next hierarchy level: the next remainder equals `remainderSum bs M % (nextMaximalValue bs M)!`. Verified in `next_remainderSum_eq_mod`.
- On `145`, the multiplicity of `5` is `1`, and the leftover is `1! + 4!`. That leftover equals `145 % 5!`. Verified in `multiplicity_145` and `leftover_145`.
- On `40585`, the leftover at value `8` equals `40585 % 8!`. On `6402374184741226`, the leftover at value `18` equals `6402374184741226 % 18!`. Verified in `leftover_40585` and `leftover_A5`.

## Literature step map

Not applicable.

## Ideas generated

- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- The leftover identity determines the remaining factorial sum. It does not determine which remaining blocks occupy which digit positions.
