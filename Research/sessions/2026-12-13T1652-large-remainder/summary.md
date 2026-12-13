# Session summary: 2026-12-13T1652-large-remainder

## Examinations

- [01: Tail-length remainder bound](examinations/01-tail-remainder-bound.md) — the remainder is at most the tail length times `(M - 1)!`, and large remainders are impossible for leading values `2` through `6`
- [02: Packed remainder bound and residual comparison](examinations/02-packed-remainder-residual.md) — digit packing bounds the remainder, and the remaining comparison is `LargeRemainderResidual`
- [03: Tighter packed bound and residual comparison](examinations/03-tight-packed-residual.md) — leftover-digit packing and the forced remainder comparison close leading value `7`, and the remaining cases are `LargeRemainderResidualTight`
- [04: Prefix-window bound on the leading value](examinations/04-prefix-window-bound.md) — the longer-than-block bound follows from the small-remainder and large-remainder bounds, and it is not established by the current proved facts
- [05: Uniform residual cutoffs](examinations/05-uniform-residual-cutoffs.md) — short-tail, long-tail, and multiplicity comparisons apply for every leading value, and the remaining claim is `LargeRemainderMiddleBand`
- [06: Uniform fallback for the leading-value bound](examinations/06-uniform-leading-value-fallback.md) — eventual exclusion of large remainders bounds the large-remainder side, and the leading-part bound follows from a bound on the leading part of `m * M!`

## Areas touched

- combinatorics
- factorials
- number-theory
- lean-formalization
- computation
- mathlib

## Ideas

- Large remainder impossible
- Large remainder residual
- Large remainder middle band
- Prefix window bound
- Prefix-window large remainder bound
- Leading part bounded

## Carry forward

- `LargeRemainderCannotChangeLeadingDigits` follows from `LargeRemainderMiddleBand`.
- A residual large remainder has tail length between the short-tail cutoff and the long-tail cutoff.
- If the place value is at most twice `(M - 1)!`, a large remainder forces multiplicity one.
- `PrefixWindowBoundsLeadingValue` follows from `LeadingPartBounded` and `LargeRemainderEventuallyImpossible`.
- `LeadingValueBounded` and `LeadingLargestFinite` remain open.
