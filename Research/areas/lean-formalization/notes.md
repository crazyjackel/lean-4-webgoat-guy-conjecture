# Notes: lean-formalization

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
