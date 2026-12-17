# Examination 02: Assembly of the leading-value bound

- Session: 2026-12-13T2054-leading-value-bound
- Date: 2026-12-13T20:54:00+00:00
- Areas: combinatorics, lean-formalization, number-theory
- Request: Assemble `LeadingValueBounded` through the prefix-window implications, as hypotheses until both inputs are proved.

## Question

How do `LeadingPartBounded` and `LargeRemainderMiddleBandTight` produce `LeadingValueBounded` through the existing implications?

## Prior notes consulted

- `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md`: the two required inputs.
- `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`: the prefix comparison identifies the leading digits and does not by itself bound the leading value.

## Evidence

- Sources inspected: `Project/A182478/LeadingLargest.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingValueBound.lean`
- Searches: `leadingValueBounded_of_prefixWindow`, `prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound`, `prefixWindowLargeRemainderBounded_of_largeRemainder`, `largeRemainderCannotChangeLeadingDigits_of_middleBandTight`
- Commands: `lake build Project.A182478.LeadingValueBound` succeeded.

## Findings

- The assembly lives in `Project/A182478/LeadingValueBound.lean`. `Project/A182478/LargeRemainder.lean` is unchanged.
- From `LargeRemainderMiddleBandTight`, `largeRemainderCannotChangeLeadingDigits_of_middleBandTight` gives `LargeRemainderCannotChangeLeadingDigits`.
- From that, `prefixWindowLargeRemainderBounded_of_largeRemainder` gives `PrefixWindowLargeRemainderBounded`. Verified by `prefixWindowLargeRemainderBounded_of_middleBandTightInput`.
- From `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded`, `prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound` gives `PrefixWindowBoundsLeadingValue`. Verified by `prefixWindowBoundsLeadingValue_of_leadingPart_and_middleBandTight`.
- From `PrefixWindowBoundsLeadingValue`, `leadingValueBounded_of_prefixWindow` gives `LeadingValueBounded`. The assembled bound is the maximum of the longer-than-block bound and `2`, because an equal-length witness has leading value at most `2`.
- `leadingValueBounded_of_leadingPart_and_middleBandTight` records this chain. It takes both inputs as hypotheses, so `LeadingValueBounded` is not claimed unconditionally.
- Each fixed leading-value slice is already finite. The equal-length case is already bounded. The remaining case is a witness longer than its leading block.

## Literature step map

Not applicable.

## Ideas generated

- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`
- Prefix window bound — `Research/ideas/leading-bounds/prefix-window-leading-value.md`

## Open points

- The assembly becomes an unconditional proof of `LeadingValueBounded` only after both inputs are proved.
- The prefix identity `n / 10^(D - L) = M` identifies the leading digits. It does not by itself bound `M`.
