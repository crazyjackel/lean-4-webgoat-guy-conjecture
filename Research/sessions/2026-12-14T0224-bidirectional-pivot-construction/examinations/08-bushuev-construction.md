# Examination 08: Bushuev construction

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:41:00+00:00
- Areas: lean-formalization, factorials, combinatorics, literature
- Request: Name the existing trailing construction as the Bushuev construction and prove that its member set is infinite.

## Question

How should the existing trailing construction near large factorials be named, and which existing theorems prove that its members are infinite?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`: the external witness translates to `IsMember`.
- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`: `constructed_above_threshold`, `member_of_final_block`, and `infiniteSequence`.
- `Research/ideas/constructions/literature-construction-near-factorials.md`: the trailing placement of `M` near `M!`.

## Evidence

- Sources inspected: `Project/A182478/FactorialSuffixConstruction.lean`, `Project/A182478/InfiniteFromFactorials.lean`, `Project/A182478/LeastSignificantWitness.lean`, `Project/BlockFactorion/Bushuev.lean`
- Searches: construction threshold, trailing-largest witnesses, and unbounded members
- Commands: `lake build Project.BlockFactorion Project` succeeded. `#print axioms BlockFactorion.bushuevMembers_infinite` reports `propext`, `Classical.choice`, and `Quot.sound`.

## Findings

- A Bushuev member is a number produced by the trailing construction. For some `m` at least `factorialConstructionThreshold`, the number is `m! + r`, the least-significant witness has trailing-block digits `Nat.digits 10 m`, and the other blocks have length at most two. This is `IsBushuevWitness` and `BushuevMembers` in `Project/BlockFactorion/Bushuev.lean`. Verified by the build.
- `bushuevMembers_subset_seq` uses `member_of_final_block`. Verified by the build.
- `bushuev_member_above` produces a Bushuev member above any bound, by the same parameter choice used in `exists_member_above`. `bushuevMembers_infinite` follows because the set is unbounded. Verified by the build.
- `bushuev_trailing_largest` shows that each Bushuev member has a trailing-largest witness, using `constructed_truncation` and `constructed_trailing_largest`. Hence `BushuevMembers ⊆ TrailingLargestMembers`. Verified by the build.
- The named construction is `bushuevConstruction`. `bushuevConstruction_infinite` records that this family is infinite. Verified by the build.

## Literature step map

1. For every sufficiently large `M`, construct `M! + r` with final block `M` and other blocks of length at most two — literature construction recorded in examination 04.
2. Translate the least-significant witness into `IsMember` — `isMember_of_leastSignificant` and `member_of_final_block`.
3. The constructed numbers are unbounded — `bushuev_member_above` and `bushuevMembers_infinite`.

## Ideas generated

- Bushuev construction — `Research/ideas/constructions/bushuev-construction.md`

## Open points

- Whether a Bushuev member can also have a leading-largest witness, a middle-pivot witness, or a palindromic digit string is not decided here.
- Exclusion of the family is by the absence of a Bushuev witness.
