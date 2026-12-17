# Examination 01: Multiplicity split at the leading block

- Session: 2026-12-14T0218-leading-largest-hierarchy-constraints
- Date: 2026-12-14T02:18:00+00:00
- Areas: combinatorics, lean-formalization
- Request: Apply the hierarchy digit-cost, padding, leftover, and side-split results to leading-largest witnesses.

## Question

How does a recovered multiplicity split at the leading block of a leading-largest witness?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-largest-finite.md`: leading-largest finiteness reduces to a bound on the leading value.
- `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/04-pivot-side-split.md`: a middle pivot splits each multiplicity across the pivot block and its two sides.
- `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/06-pivot-tree-link.md`: the tail of a leading-largest witness is the opposing collection.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478.lean`, `Project/A182478/FactorialRankingPivot.lean`
- Searches: `LeadingIsLargest`, `maxBlockCount_split_at`, `leading_largest_multiplicity`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded.

## Findings

- At the leading block, `maxBlockCount (b :: rest) v` equals `1` if the leading block has value `v`, plus the tail count of `v`. Verified in `maxBlockCount_leading_split`.
- For the leading value `M`, the multiplicity is one plus the number of later copies in the tail. Verified in `maxBlockCount_leading_value`.
- If that multiplicity is `1`, the tail count of `M` is `0`, and no tail block has value `M`. Verified in `tail_misses_unique_leading_value`.
- A leading-largest witness has no left side, so the middle-pivot form of side-sum subtraction does not apply. The tail remains the opposing collection used by `leading_largest_ranking`.
- On `1` and `2`, the leading value occurs once and the empty tail contains no later copy. Verified in `leading_unique_one` and `leading_unique_two`.
- The split constrains how the leading value is repeated. It does not bound the leading value, and it does not claim `LeadingLargestFinite`.

## Literature step map

Not applicable.

## Ideas generated

- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- The split does not determine the digit positions of later copies of the leading value.
- A leading-value bound remains open.
