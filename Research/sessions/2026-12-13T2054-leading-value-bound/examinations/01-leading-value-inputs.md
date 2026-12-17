# Examination 01: Inputs required for the leading-value bound

- Session: 2026-12-13T2054-leading-value-bound
- Date: 2026-12-13T20:54:00+00:00
- Areas: combinatorics, lean-formalization, factorials
- Request: Assemble the route to `LeadingValueBounded` from the existing prefix-window implications.

## Question

Which hypotheses must the leading-part development and the middle-band development supply before `LeadingValueBounded` can be claimed?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-value-bounded.md`: the remaining case is a witness longer than its leading block.
- `Research/ideas/leading-bounds/leading-part-bounded.md`: `LeadingPartBounded` is the small-remainder bound.
- `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`: `LargeRemainderMiddleBandTight` is the remaining large-remainder comparison.
- `Research/ideas/leading-bounds/prefix-window-leading-value.md`: the longer-than-block bound reduces to `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded`.

## Evidence

- Sources inspected: `Project/A182478/LeadingValue.lean`, `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingValueBound.lean`
- Searches: `LeadingPartBounded`, `LargeRemainderMiddleBandTight`, `LeadingPartBoundInput`
- Commands: `lake build Project.A182478.LeadingValueBound` succeeded.

## Findings

- `LeadingPartBoundInput` is `LeadingPartBounded`. There must exist `B` such that every leading-largest witness whose remainder is below `leadingPlace n M` has leading value at most `B`.
- That input must cover every leading-largest witness, including non-palindromic witnesses. A palindromic bound, or `NonPalindromicLeadingPartBounded` alone, does not supply it.
- The small-remainder hypothesis is part of the claim. A bound that assumes the remainder reaches the place value does not supply `LeadingPartBounded`.
- `LargeRemainderMiddleBandTightInput` is `LargeRemainderMiddleBandTight`. For every leading-largest witness with leading value at least `8`, a large remainder is impossible once the middle-band hypotheses hold.
- That input must cover every such witness, not only palindromic or fixed-block-count witnesses.
- If the middle-band development instead proves `LargeRemainderMiddleBand` or `LargeRemainderCannotChangeLeadingDigits`, the same assembly still works through the existing implications.
- Neither input alone gives `LeadingValueBounded`. The small-remainder case needs `LeadingPartBounded`. The large-remainder case needs `LargeRemainderMiddleBandTight`.
- Both inputs remain unproved. `LeadingValueBounded` is not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`
- Leading part bounded — `Research/ideas/leading-bounds/leading-part-bounded.md`
- Large remainder middle-band tight — `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`

## Open points

- `LeadingPartBounded` remains open.
- `LargeRemainderMiddleBandTight` remains open.
