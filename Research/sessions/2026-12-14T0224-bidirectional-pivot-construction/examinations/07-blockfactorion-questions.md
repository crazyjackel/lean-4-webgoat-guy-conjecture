# Examination 07: Central questions for block factorions

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:41:00+00:00
- Areas: lean-formalization, combinatorics, project-infrastructure
- Request: Reorganize the repository around a characterization of the constructions that generate block factorions.

## Question

Which central questions should the new `Project/BlockFactorion` layer state, and how should a named construction be represented?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`: `infiniteSequence` already proves `InfiniteSequence`.
- `Research/ideas/constructions/prove-a182478-finite-or-infinite.md`: the finite-or-infinite question is settled.
- `Research/ideas/membership-classes/remaining-infinite-class.md`: the earlier split of classes that could still be infinite.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/InfiniteFromFactorials.lean`, `Project.lean`
- Searches: existing membership, edge-class, and construction declarations
- Commands: `lake build Project.BlockFactorion Project` succeeded

## Findings

- The repository goal is now a characterization of the constructions that generate block factorions. Infinitude remains proved by `infiniteSequence`. Verified by the existing theorem.
- `Project/BlockFactorion/Construction.lean` defines `NamedConstruction` as a name, a set of members, and a proof that those members lie in `A182478.seq`. `NamedConstruction.Finite` and `NamedConstruction.Infinite` record the two statuses. Verified by the build.
- `Project/BlockFactorion/Questions.lean` states `CoveredBy`, `ClassifiedByFiniteness`, `RemainderAfter`, `RemainderInfinite`, and `InfiniteOutside`. These are the central questions: every member belongs to at least one named construction; each construction is finite or infinite; after the Bushuev members are removed, decide which remaining constructions are infinite. Verified by the build.
- Existing files under `Project/A182478/` stay in place. The new layer imports them. Verified by the module imports.
- `Project.lean` imports `Project.BlockFactorion`. Verified by `lake build Project`.

## Literature step map

Not applicable.

## Ideas generated

- Characterize block-factorion constructions — `Research/ideas/constructions/characterize-block-factorion-constructions.md`

## Open points

- `CoveredBy` is stated for a list of constructions. A proof that every member belongs to at least one named construction is not claimed.
- Classification of the remaining constructions is recorded separately.
