# Area: lean-formalization

## Scope

Lean statements, definitions, proof structure, and formalization choices for A182478.

## Current understanding

- `Project/A182478.lean` defines membership, the set `seq`, and the finite-or-infinite statements.
- `finite_or_infinite` is proved.
- Unproved research claims are named `Prop`s.
- `Project/A182478/LeadingLargest.lean` proves fixed-leading-value finiteness and the implication from `LeadingValueBounded` to `LeadingLargestFinite`.
- `LeadingValueBounded` and `LargeRemainderImpossible` remain named `Prop`s.
- `Project/A182478/LeadingValue.lean` proves the prefix window and the quadratic digit-length bound.
- The remaining leading-value gap is recorded as `PrefixWindowBoundsLeadingValue`, `LargeRemainderCannotChangeLeadingDigits`, and `LeadingPartBounded`.

## Examination links

- 2026-12-13T1054-skill-setup / [01: Current project state](../../sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md)
- 2026-12-13T1054-skill-setup / [02: Working mathematical target](../../sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md)
- 2026-12-13T1054-skill-verify / [01: Skill and Research layout](../../sessions/2026-12-13T1054-skill-verify/examinations/01-skill-layout.md)
- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
- 2026-12-13T1615-leading-largest / [01: Leading-largest finiteness reduction](../../sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md)
- 2026-12-13T1615-leading-largest / [02: Remaining leading-largest conjectures](../../sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md)
- 2026-12-13T1633-leading-value / [01: Leading block prefix and digit length](../../sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md)
- 2026-12-13T1633-leading-value / [02: Leading-value bound attempt](../../sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md)
