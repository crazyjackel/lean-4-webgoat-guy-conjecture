# Session summary: 2026-12-13T2053-middle-band-tight

## Examinations

- [01: Middle-band discoveries so far](examinations/01-middle-band-discoveries.md) — records the written exclusions, the unverified leading-value `13` argument, the computational searches, and the open cases from `15` onward
- [02: Build cost of the middle-band proofs](examinations/02-build-cost-and-pause.md) — records the recursion-heavy numeric proofs and leaves the middle-band modules out of the project build

## Areas touched

- combinatorics
- factorials
- number-theory
- computation
- lean-formalization
- project-infrastructure

## Ideas

- Large remainder middle-band tight
- Middle-band build isolation

## Carry forward

- `LargeRemainderMiddleBandTight` remains unproved.
- Do not elaborate the middle-band modules until a cheaper formalization is planned.
- `Project.lean` currently leaves `Project.A182478.MiddleBandTight` commented out.
- `LeadingPartBounded` stays with the other development.
- `LeadingValueBounded` and `LeadingLargestFinite` are not claimed.
