# Examination 09: Named constructions and the remainder

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:41:00+00:00
- Areas: combinatorics, lean-formalization, factorials, project-infrastructure
- Request: Name the other constructions and define the remainder after Bushuev members are excluded.

## Question

Which named constructions should be recorded, which of them already have a proved finite or infinite status, and which candidates remain after the Bushuev members are excluded?

## Prior notes consulted

- `Research/ideas/membership-classes/remaining-infinite-class.md`: the earlier split into longer leading-largest members, trailing-largest members, and middle-pivot members.
- `Research/ideas/hierarchy/centered-pivot-construction.md`: `6402374184741226` is a centered pivot.
- `Research/ideas/constructions/bidirectional-pivot-construction.md`: leading intervals, trailing congruences, and the pivot equation.
- `Research/ideas/local-constraints/small-value-finite-members.md`: `SmallValueMembers 9` is finite.
- `Research/ideas/membership-classes/palindromic-members-finite.md`: palindromic finiteness remains a named claim.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/SmallValueMembers.lean`, `Project/A182478/Palindromic/Leading.lean`, `Project/A182478/Palindromic/Basic.lean`, `Project/A182478/PivotClass.lean`, `Project/A182478/PivotTree.lean`, `Project/BlockFactorion/Classes/`, `Project/BlockFactorion/Remainder.lean`
- Searches: finite-class theorems and the recorded examples `1`, `2`, `40585`, and `6402374184741226`
- Commands: `lake build Project.BlockFactorion Project` succeeded. `#print axioms` for `factorionMembers_finite`, `trailingLargestConstruction_infinite`, and `bidirectionalPivotMembers_eq_seq` reports `propext`, `Classical.choice`, and `Quot.sound`.

## Findings

- Factorion construction: `FactorionMembers` is the set of ordinary factorions, with one-digit blocks `digitBlocks n`. `factorionMembers_subset_oneDigit` places them in `OneDigitBlockMembers`, so `factorionMembers_finite` follows from `oneDigitBlockMembers_finite`. Verified by the build.
- Single-block construction: `SingleBlockConstructionMembers` is `SingleBlockMembers`. `singleBlockConstructionMembers_finite` follows from `singleBlockMembers_finite`. The known members are `1` and `2`, by the existing theorem `singleBlock_eq_one_or_two`. Verified by the build.
- Small-value construction: `SmallValueConstructionMembers` is `SmallValueMembers 9`. `smallValueConstructionMembers_finite` follows from `smallValueMembers_nine_finite`. Verified by the build.
- Leading-largest construction: `LeadingLargestConstructionMembers` is `LeadingLargestMembers`. Finiteness remains open, and is named `LeadingLargestConstructionFinite` without a proof. Verified by the source.
- Trailing-largest construction: `TrailingLargestConstructionMembers` is `TrailingLargestMembers`. `trailingLargestConstruction_infinite` follows because the class contains the Bushuev members. Whether infinitely many trailing-largest members lie outside the Bushuev construction remains open. Verified by the build for infinitude of the whole class.
- Middle-pivot construction: `MiddlePivotConstructionMembers` is `MiddlePivotMembers`. `MiddlePivotOutsideEdges` is the set of members with no leading-largest witness and no trailing-largest witness. `middlePivotOutsideEdges_subset` uses `remaining_infinite_subset_middlePivot`. Infinitude of this class is open. `40585` and `6402374184741226` are the recorded examples in `Project/A182478.lean`. Membership of those examples in `MiddlePivotMembers` is recorded from earlier notes; this examination does not add a new membership proof for `40585`.
- Centered-pivot construction: `CenteredPivotMembers` is a middle-pivot witness with equally many blocks on each side. `centeredPivotMembers_subset_middle` holds. `mem_centeredPivot_A5` records `6402374184741226`. Verified by the build.
- Palindromic construction: `PalindromicConstructionMembers` is `PalindromicMembers`. Finiteness remains the named claim `PalindromicMembersFinite`. Verified by the source.
- Bidirectional pivot construction: `HasPivotPlacement` records the pivot-equation split of a witness. `hasPivotPlacement_of_member` shows that every member has such a split, so `bidirectionalPivotMembers_eq_seq` holds. This names the placement method. It is a generation strategy, and it is not a proved infinite family distinct from `seq`. Verified by the build.
- `NonBushuevMembers` is `seq` with the Bushuev members removed. Exclusion is by the absence of a Bushuev witness. A remaining member may still belong to more than one other construction. Verified by the definition.
- `RemainingInfiniteCandidates` lists leading-largest members outside the Bushuev construction, trailing-largest members outside the Bushuev construction, middle-pivot members outside both edge classes and outside the Bushuev construction, palindromic members outside the Bushuev construction, and centered-pivot members outside the Bushuev construction. No remaining class is claimed finite or infinite. Verified by the source.
- The factorion, single-block, and small-value constructions are finite classes already isolated by existing theorems.

## Literature step map

Not applicable.

## Ideas generated

- Remaining constructions after Bushuev — `Research/ideas/constructions/remaining-constructions-after-bushuev.md`
- Characterize block-factorion constructions — `Research/ideas/constructions/characterize-block-factorion-constructions.md`

## Open points

- Decide which remaining candidates are infinite.
- Decide whether every member belongs to at least one named construction.
- Leading-largest finiteness, palindromic finiteness, and infinitude of the middle-pivot class remain open.
- Whether infinitely many trailing-largest members lie outside the Bushuev construction remains open.
