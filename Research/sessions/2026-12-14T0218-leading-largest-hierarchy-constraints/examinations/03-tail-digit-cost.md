# Examination 03: Tail digit cost of later leading-value copies

- Session: 2026-12-14T0218-leading-largest-hierarchy-constraints
- Date: 2026-12-14T02:18:00+00:00
- Areas: combinatorics, factorials, lean-formalization
- Request: Apply digit-cost constraints to leading-largest witnesses.

## Question

How many tail digits must later copies of the leading value occupy, and what multiplicity bound follows from the quadratic digit-length bound?

## Prior notes consulted

- `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/01-digit-cost.md`: recovered copies consume a minimum number of digits.
- `Research/ideas/leading-bounds/leading-value-bounded.md`: a leading-largest witness with leading value `M ≥ 1` has digit length at most `2 * M^2 + 2`.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LargeRemainder.lean`
- Searches: `digitLength_le_two_mul_sq`, `trailing_flatten_length`, `value_digit_cost_le_budget`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- Each later copy of the leading value occupies at least `digitLength M` digits, and those digits lie in the tail of length `digitLength n - digitLength M`. Verified in `tail_copies_digit_cost`.
- For a leading-largest witness with `M ≥ 1`, the multiplicity of `M` times `digitLength M` is at most `digitLength n`, and `digitLength n` is at most `2 * M^2 + 2`. Verified in `leading_multiplicity_digit_cost`.
- When the remainder at `M` is below `M!` and `M ≥ 1`, the recovered copies occupy at least `(n / M!) * digitLength M` digits, and the remaining blocks occupy at most `digitLength n` minus that cost. Verified in `leading_recovered_digit_cost`.
- These bounds constrain the multiplicity of a fixed leading value. Each fixed leading-value slice is already finite, and the bounds do not bound `M`.
- On `1` and `2`, the multiplicity cost is at most the digit length, and the tail cost of later copies holds for the empty tail. Verified in `leading_witness_one`, `leading_witness_two`, `leading_tail_cost_one`, `leading_tail_cost_two`, `leading_recovered_one`, and `leading_recovered_two`.

## Literature step map

Not applicable.

## Ideas generated

- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`

## Open points

- Digit cost bounds multiplicity for a fixed leading value. It does not bound the leading value.
- `LeadingValueBounded` and `LeadingLargestFinite` remain unproved.
