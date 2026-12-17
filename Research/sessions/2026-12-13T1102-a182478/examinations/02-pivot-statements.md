# Examination 02: Formalizable pivot statements

- Session: 2026-12-13T1102-a182478
- Date: 2026-12-13T11:02:00-05:00
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Formalize all statements that can be formalized from the A182478 research notes.

## Question

Which claims from the pivot, bound, modular, and construction notes can be written as simple Lean definitions or propositions?

## Prior notes consulted

- `Research/sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md`

## Evidence

- Sources inspected: user notes on leading truncations, trailing truncations, middle pivots, side-set sizes, modular constraints, and centered constructions
- Searches: none beyond the Lean encoding
- Commands: `just check-file Project/A182478.lean`

## Findings

- `LeadingIsLargest`, `TrailingIsLargest`, and `HasMiddlePivot` classify a witnessing truncation by the position of a maximal block factorial.
- `LeadingLargestFinite` and `TrailingLargestFinite` state the two finiteness sub-conjectures.
- `InfiniteRemainder` states that if `seq` is infinite and those two classes are finite, the remaining members form an infinite set.
- `RemainingAreMiddlePivot` states that members outside the leading and trailing classes have a middle pivot.
- `leftBlocks` and `rightBlocks` split a middle-pivot truncation.
- `SideSetBound` and `SideSetLengthBound` record upper and lower bounds on side-set values and lengths.
- `InfiniteOfInfinitelyManySizes` and `FiniteOfFinitelyManySizes` state the size-counting criteria.
- `HasSecondPivot`, `PivotTreeStep`, and `NextHighestPivot` record the second-pivot and tree constructions.
- `factorial_succ_eq` and `factorial_gap_grows` record factorial growth.
- `DominantLargestFactorial` and `finite_multiples_below` record the leading-digit multiple constraint.
- `ModularConstraint` records that a truncation sum and the number agree modulo any modulus. `example_145_mod10` checks the `145` case modulo `10`.
- `CenteredPivot` and `HasRepeatedFactorialsAcrossPivot` record the centered pattern from `6402374184741226`.
- Unproved claims remain named `Prop`s. No `sorry` was introduced.

## Literature step map

Not applicable. The notes are an original research sketch, not a published proof.

## Ideas generated

- Middle-pivot remainder after edge cases — `Research/ideas/membership-classes/middle-pivot-remainder.md`
- Centered pivot construction — `Research/ideas/hierarchy/centered-pivot-construction.md`
- Pivot tree of second pivots — `Research/ideas/hierarchy/pivot-tree.md`

## Open points

- Prove `LeadingLargestFinite` and `TrailingLargestFinite`.
- Test whether infinitely many admissible side-set sizes occur.
- Study centered pivots with repeated factorial values.
