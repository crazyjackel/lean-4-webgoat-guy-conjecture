# Examination 02: Padding of the canonical leading block

- Session: 2026-12-14T0218-leading-largest-hierarchy-constraints
- Date: 2026-12-14T02:18:00+00:00
- Areas: combinatorics, lean-formalization
- Request: Apply padding constraints to leading-largest witnesses.

## Question

Does the canonical leading block carry padding, and how does that affect the padding of the leading-value blocks?

## Prior notes consulted

- `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/02-padding-digits.md`: block length equals minimum length plus padding.
- `Research/ideas/leading-bounds/leading-value-bounded.md`: the leading block of a positive member is the canonical decimal representation of its value.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478/LeadingValue.lean`
- Searches: `leading_block_length_eq_digitLength`, `blockPadding`, `valuePadding`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- For a positive member with leading value at least `1`, the leading block has length `digitLength M`, so its padding is `0`. Verified in `leading_block_padding_zero`.
- The padding of the blocks of value `M` equals the padding of the later copies, because the leading block contributes `0`. Verified in `leading_valuePadding_eq_tail`.
- The digit budget of the blocks of value `M` equals their minimum cost plus the tail padding of those blocks. Verified in `leading_value_budget_eq_cost_add_padding`.
- Padding can still occur on later blocks, including later copies of `M`. Those extra digits consume budget and do not change the factorial contribution.
- On `1` and `2`, the single block has padding `0`, and the padding decomposition holds. Verified in `leading_witness_one`, `leading_witness_two`, `leading_padding_one`, and `leading_padding_two`.

## Literature step map

Not applicable.

## Ideas generated

- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`
- Zeros and nearby factorials — `Research/ideas/hierarchy/zero-counting-nearby-factorials.md`

## Open points

- Leading-block padding `0` does not bound padding on later blocks.
- Padding does not bound the leading value.
