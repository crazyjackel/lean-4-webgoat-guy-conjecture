# Notes: lean-formalization

## 2026-12-13 — Edge link module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`
- Summary: `Project/A182478/EdgeLink.lean` proves the reversal transfer and names `EdgeFinitenessEquivalent` and `PalindromicEdgeTransfer`.

## 2026-12-13 — Empty starting library

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md`
- Summary: Formalization started from an empty template. The first Lean artifact is the A182478 membership definition.

## 2026-12-13 — A182478 statements

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md`
- Summary: `Project/A182478.lean` states membership, proves `finite_or_infinite`, and records the pivot, bound, and modular claims as definitions or `Prop`s.

## 2026-12-13 — Leading-largest reduction

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`
- Summary: `Project/A182478/LeadingLargest.lean` proves that each `LeadingLargestWithValue M` is finite and that `LeadingValueBounded` implies `LeadingLargestFinite`. Remainder, weak dominance, digit-length, and leading-digit reconstruction claims are proved. The unproved gap stays as the named propositions `LeadingValueBounded` and `LargeRemainderImpossible`.

## 2026-12-13 — Leading-value prefix lemmas

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`
- Summary: `Project/A182478/LeadingValue.lean` proves that leading value `0` is impossible, that the leading block is canonical, and that the prefix window and quadratic digit-length bound hold. `LeadingValueBounded` is not proved. The remaining claims are `PrefixWindowBoundsLeadingValue`, `LargeRemainderCannotChangeLeadingDigits`, and `LeadingPartBounded`.

## 2026-12-13 — Large remainder split

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves that large remainders cannot occur for leading values `2` through `6`, and that `LargeRemainderResidual` implies `LargeRemainderCannotChangeLeadingDigits`. The residual claim remains unproved.

## 2026-12-13 — Tighter residual split

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves the tighter packed bound, the forced-remainder exclusion, and the leading-value `7` exclusion. `LargeRemainderResidualTight` implies `LargeRemainderCannotChangeLeadingDigits`. The tighter residual claim remains unproved.

## 2026-12-13 — Prefix-window implications

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md`
- Summary: The same file proves that `RemainderBelowPlace` and `LeadingPartBounded` imply `PrefixWindowBoundsLeadingValue`, and that `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded` imply the same bound. `PrefixWindowBoundsLeadingValue` is not proved.

## 2026-12-13 — Uniform residual cutoffs

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves the short-tail cutoff, the long-tail cutoff, and the multiplicity comparison. `LargeRemainderMiddleBand` implies `LargeRemainderResidualTight`. The middle-band claim remains unproved.

## 2026-12-13 — Eventual large-remainder implication

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/06-uniform-leading-value-fallback.md`
- Summary: The same file proves that `LargeRemainderEventuallyImpossible` implies `PrefixWindowLargeRemainderBounded`, and that a bound on the leading part of `m * M!` implies `LeadingPartBounded`. Neither bound is proved.

## 2026-12-13 — Middle-band split

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves the tail-length lower bound, the multiplicity bounds, and the remainder-interval comparison. `LargeRemainderMiddleBandTight` implies `LargeRemainderMiddleBand`. The tighter middle-band claim remains unproved.

## 2026-12-13 — Tightness and pivot classes

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves that the tighter packed bound is attained by the packed configuration. `Project/A182478/PivotClass.lean` proves `RemainingAreMiddlePivot`, finiteness of the equal-length leading-largest members, and `remainingInfiniteClass_of_infinite_seq`.

## 2026-12-13 — Trailing-largest reduction

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`
- Summary: `Project/A182478/TrailingLargest.lean` proves that each `TrailingLargestWithValue T` is finite and that `TrailingValueBounded` implies `TrailingLargestFinite`. It also proves `InfiniteRemainder`.

## 2026-12-13 — Trailing modular lemmas

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: The same file proves that a trailing block value equals `n % 10^L`, and that the surviving factorial sum determines the trailing residue. `TrailingModularBound` implies `TrailingValueBounded`.

## 2026-12-13 — Trailing-value reconstruction

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: For trailing value at least `5`, the trailing value equals the surviving sum modulo `10^(digitLength T)`, and equals the surviving sum when that sum is below the modulus. A single-block trailing-largest witness has trailing value at most `2`.

## 2026-12-13 — Surviving-sum implications

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md`
- Summary: If the surviving sum is below the modulus and that sum is bounded, then `TrailingModularBound` holds. If the below-modulus sum is bounded and the large case has bounded trailing values, then `TrailingModularBound` holds. Those surviving-sum claims remain unproved.
