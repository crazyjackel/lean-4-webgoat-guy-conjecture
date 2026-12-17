# Examination 01: Digit cost of recovered values

- Session: 2026-12-14T0208-hierarchy-digit-cost-side-placement
- Date: 2026-12-14T02:08:10+00:00
- Areas: combinatorics, factorials, lean-formalization
- Request: Advance factorial ranking from multiplicity recovery to digit-cost constraints.

## Question

How many digits must the recovered copies of a block value occupy, and how much of the digit budget remains for the other blocks?

## Prior notes consulted

- `Research/ideas/hierarchy/factorial-hierarchy-positions.md`: multiplicity recovery does not locate the recovered blocks.
- `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/03-multiplicity-recovery.md`: a remainder below `M!` recovers `maxBlockCount` as `n / M!`.
- `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/05-hierarchy-step.md`: the hierarchy extracts dominated multiplicities.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478/FactorialRanking.lean`, `Project/A182478/LargeRemainder.lean`, `Project/A182478/FactorialHierarchy.lean`
- Searches: `block_length_ge_digitLength`, `count_mul_digitLength_le_budget`, `digitBudget`, `digitLength`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- `minDigitCost v` is `1` when `v = 0`, and `digitLength v` otherwise. A block occupies at least the minimum cost of its value. Verified in `minDigitCost_le_length`.
- Blocks of value `v` occupy at least `maxBlockCount bs v * minDigitCost v` digits. Verified in `value_digit_cost_le_budget`.
- The sum of those minimum costs over the occurring values is at most `digitBudget bs`. For a truncation, that budget equals `digitLength n`. Verified in `totalMinDigitCost_le_digitBudget` and `totalMinDigitCost_le_digitLength`.
- If `remainderSum bs M < M!` and `M ≥ 1`, the recovered multiplicity is `n / M!`, so the blocks of value `M` occupy at least `(n / M!) * digitLength M` digits. Verified in `recovered_value_digit_cost`.
- The remaining blocks then occupy at most `digitLength n` minus that cost. Verified in `remaining_digitBudget_le_sub_cost`.
- These bounds constrain digit consumption. They do not determine the digit positions of the recovered blocks, and they do not claim finiteness.

## Literature step map

Not applicable.

## Ideas generated

- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- Digit cost leaves the placement of those digits free.
- A stronger position argument would need to constrain where the recovered blocks sit, not only how many digits they consume.
