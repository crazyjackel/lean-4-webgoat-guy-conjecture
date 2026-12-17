# Examination 04: Prefix-window bound on the leading value

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Examine whether the current facts establish `PrefixWindowBoundsLeadingValue`, and prove the available reductions.

## Question

Do the proved facts bound the leading value when a leading-largest witness is longer than its leading block?

## Prior notes consulted

- `Research/ideas/leading-bounds/prefix-window-leading-value.md`: the longer-than-block bound.
- `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`: the prefix window and the single-block bound.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`: the remaining large-remainder comparison.

## Evidence

- Sources inspected: `Project/A182478/LeadingValue.lean`, `Project/A182478/LargeRemainder.lean`.
- Commands: `just check-file Project/A182478/LargeRemainder.lean` and `just check` succeeded.

## Findings

- The equal-length case is already bounded by `leading_value_le_two_of_single_block`. `leadingValueBounded_of_prefixWindow` turns a bound on the longer case into `LeadingValueBounded`.
- Leading value `0` is already excluded by `leading_value_ne_zero`.
- Leading value `1` is at most `1`, so it is bounded.
- If the remainder is below the place value, a bound on the leading value is `LeadingPartBounded`.
- `RemainderBelowPlace` and `LeadingPartBounded` imply `PrefixWindowBoundsLeadingValue`. Verified by `prefixWindowBoundsLeadingValue_of_remainder_and_leadingPart`.
- `LargeRemainderCannotChangeLeadingDigits` and `LeadingPartBounded` imply `PrefixWindowBoundsLeadingValue`. Verified by `prefixWindowBoundsLeadingValue_of_largeRemainder_and_leadingPart`.
- If large remainders cannot change the leading digits, the longer witnesses whose remainder reaches the place value have leading value at most `1`. Verified by `prefixWindowLargeRemainderBounded_of_largeRemainder`.
- `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded` imply `PrefixWindowBoundsLeadingValue`. Verified by `prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound`.
- The prefix window identity `n / 10^(D - L) = M` identifies the leading digits. It does not by itself bound `M`, because `n ≤ D * M!` and `D ≤ 2 * M^2 + 2` still allow the leading value to grow with the digit length.
- The current proved facts do not establish `PrefixWindowBoundsLeadingValue`. The remaining longer-than-block gap is recorded as `PrefixWindowLargeRemainderBounded`, together with the open claim `LeadingPartBounded`.
- `PrefixWindowBoundsLeadingValue`, `LeadingValueBounded`, and `LeadingLargestFinite` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Prefix window bound — `Research/ideas/leading-bounds/prefix-window-leading-value.md`
- Prefix-window large remainder bound — `Research/ideas/leading-bounds/prefix-window-large-remainder-bounded.md`

## Open points

- Prove `LeadingPartBounded`, or bound the leading value when the remainder is below the place value by another argument.
- Prove `PrefixWindowLargeRemainderBounded`, or prove `LargeRemainderResidualTight`, which would make the large-remainder side of the longer-than-block bound vacuous for leading values at least `2`.
- The prefix identity alone does not close the leading-value bound.
