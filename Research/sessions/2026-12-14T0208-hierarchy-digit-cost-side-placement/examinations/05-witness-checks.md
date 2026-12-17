# Examination 05: Witness checks for digit cost, padding, leftover, and side split

- Session: 2026-12-14T0208-hierarchy-digit-cost-side-placement
- Date: 2026-12-14T02:08:10+00:00
- Areas: computation, lean-formalization, combinatorics
- Request: Check the new constraints on `145`, `40585`, and `6402374184741226`.

## Question

Do the digit-cost, padding, leftover, and side-split statements hold on the recorded witnesses?

## Prior notes consulted

- `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/03-multiplicity-recovery.md`: multiplicity recovery is checked on the same three witnesses.
- `Research/areas/computation/index.md`: membership of `145`, `40585`, and `6402374184741226` is proved by explicit truncations.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`
- Searches: `exampleBlocksA5`, `exampleBlocks40585`, `recovery_145`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- On `145` with blocks `1|4|5`, the multiplicity of `5` is `1`, the recovered digit cost holds, and the leftover is `1! + 4!`. Verified in `multiplicity_145`, `digit_cost_145`, `recovered_cost_145`, `leftover_145`, and `leftover_bound_145`.
- On `40585` with blocks `4|0|5|8|5`, the multiplicity of `8` is `1`, the recovered digit cost holds, the leftover equals `40585 % 8!`, the pivot is index `3`, and the sides split the remaining values. Verified in `multiplicity_40585`, `recovered_cost_40585`, `leftover_40585`, `unique_max_sides_40585`, `side_split_40585_value_5`, and `side_split_40585_counts`.
- On `6402374184741226`, the multiplicity of `18` is `1`, the recovered digit cost holds, the leftover equals `6402374184741226 % 18!`, `[0, 2]` has padding `1`, and the sides share `6`, `4`, `7`, and `2`. Verified in `multiplicity_A5`, `recovered_cost_A5`, `leftover_A5`, `padding_02`, `padding_A5_block`, `padding_budget_A5`, `unique_max_sides_A5`, `side_split_A5_value_4`, and `side_split_A5_shared`.
- These checks illustrate the uniform statements. They do not replace those statements, and they do not claim finiteness.

## Literature step map

Not applicable.

## Ideas generated

- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- The witness checks confirm the constraints on three known members. They do not show that recovered blocks occupy determined digit positions.
