# Examination 04: Leftover sum of a leading-largest witness

- Session: 2026-12-14T0218-leading-largest-hierarchy-constraints
- Date: 2026-12-14T02:18:00+00:00
- Areas: combinatorics, factorials, lean-formalization, computation
- Request: Apply the leftover identity to leading-largest witnesses.

## Question

What remains after the leading value is extracted from a leading-largest witness, and how large can that leftover be?

## Prior notes consulted

- `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/03-leftover-sum.md`: a dominated remainder equals `n % M!`.
- `Research/ideas/leading-bounds/leading-part-bounded.md`: the small-remainder case compares the remainder with the place value.
- `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`: the large-remainder middle band remains open from leading value `15`.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/FactorialHierarchy.lean`
- Searches: `remainderSum_eq_mod_of_lt`, `blockValue_le_of_leading_largest`, `nextMaximalValue`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- When the remainder at `M` is below `M!`, the leading-largest remainder equals `n % M!`, equals the factorial sum of the blocks whose value is not `M`, and equals `n - (n / M!) * M!`. Verified in `leading_remainderSum_eq_mod`.
- For leading value at least `2`, every remaining value is at most `M - 1`, so the leftover is at most the remaining digit budget times `(M - 1)!`. Verified in `leading_remainder_le_pred_budget`.
- For leading value at least `2`, the next maximal value of the remaining blocks is at most `M - 1`. Verified in `leading_nextMaximalValue_le_pred`.
- When that next remainder is dominated, the next leftover equals the current remainder modulo the next factorial. Verified in `leading_next_remainderSum_eq_mod`.
- The identity applies when the remainder is below `M!`. It does not apply when a large remainder is at least `M!`.
- On `1` and `2`, the leading value occurs once and the leftover is `0`. Verified in `leading_witness_one`, `leading_witness_two`, `leading_leftover_bound_one`, `leading_leftover_bound_two`, `leading_next_leftover_one`, and `leading_next_leftover_two`.
- The leftover identifies the remaining factorial sum. It does not bound the leading value, and it does not prove `LeadingPartBounded`, `LargeRemainderMiddleBandTight`, or `LeadingLargestFinite`.

## Literature step map

Not applicable.

## Ideas generated

- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`
- Leading part bounded — `Research/ideas/leading-bounds/leading-part-bounded.md`
- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- The small-remainder comparison with the place value remains the route toward `LeadingPartBounded`.
- The large-remainder middle band remains open for the leading-value bound.
- The leftover identity does not determine digit positions of the remaining blocks.
