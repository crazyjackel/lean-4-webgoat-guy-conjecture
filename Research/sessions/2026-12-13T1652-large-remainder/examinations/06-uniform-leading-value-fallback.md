# Examination 06: Uniform fallback for the leading-value bound

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: If the uniform comparisons do not close the residual, keep a bound that still quantifies over all large leading values.

## Question

If the middle tail band remains open, which uniform implications still bound the leading value without checking leading value `8` alone?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`: the middle-band claim.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md`: the prefix-window reductions.
- `Research/ideas/leading-bounds/leading-part-bounded.md`: the small-remainder bound.
- `Research/ideas/leading-bounds/prefix-window-large-remainder-bounded.md`: the large-remainder bound.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingValue.lean`.
- Commands: `just check-file Project/A182478/LargeRemainder.lean` and `just check` succeeded.

## Findings

- The uniform cutoffs do not close `LargeRemainderResidualTight`. The remaining gap is `LargeRemainderMiddleBand`, which still quantifies over every leading value at least `8`.
- `LargeRemainderEventuallyImpossible` says that large remainders cannot occur once the leading value is large enough.
- If `LargeRemainderMiddleBand` holds, then `LargeRemainderEventuallyImpossible` holds from leading value `8`. Verified by `largeRemainderEventuallyImpossible_of_middleBand`.
- If large remainders cannot occur from some leading value onward, then `PrefixWindowLargeRemainderBounded` holds. Values below that threshold are bounded by the threshold itself. Verified by `prefixWindowLargeRemainderBounded_of_eventually`.
- `LargeRemainderEventuallyImpossible` and `LeadingPartBounded` imply `PrefixWindowBoundsLeadingValue`. Verified by `prefixWindowBoundsLeadingValue_of_eventually_and_leadingPart`.
- If the leading part of `m * M!` is bounded whenever the remainder is below the place value, then `LeadingPartBounded` holds. Verified by `leadingPartBounded_of_quotient_bound`.
- Neither `LeadingPartBounded` nor `PrefixWindowLargeRemainderBounded` follows from the proved facts alone. The remaining uniform gaps are `LargeRemainderMiddleBand`, `LargeRemainderEventuallyImpossible`, `LeadingPartBounded`, and `PrefixWindowLargeRemainderBounded`.
- `PrefixWindowBoundsLeadingValue`, `LeadingValueBounded`, and `LeadingLargestFinite` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Large remainder middle band — `Research/ideas/leading-bounds/large-remainder-middle-band.md`
- Prefix-window large remainder bound — `Research/ideas/leading-bounds/prefix-window-large-remainder-bounded.md`
- Leading part bounded — `Research/ideas/leading-bounds/leading-part-bounded.md`

## Open points

- Prove `LargeRemainderMiddleBand`, or prove `LargeRemainderEventuallyImpossible` directly.
- Prove `LeadingPartBounded`, or bound the leading part of `m * M!` when the remainder is below the place value.
- Bound the leading value on longer witnesses whose remainder reaches the place value.
