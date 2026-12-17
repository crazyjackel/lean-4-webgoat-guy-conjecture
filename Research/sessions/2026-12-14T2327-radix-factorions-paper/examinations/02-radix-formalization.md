# Examination 02: Radix formalization

- Session: 2026-12-14T2327-radix-factorions-paper
- Date: 2026-12-15
- Areas: lean-formalization, number-theory, combinatorics, factorials
- Request: Formalize extended factorions in positive, negative, and complex bases.

## Question

Which declarations formalize the paper, and which encoding choices differ from the paper text?

## Prior notes consulted

- `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/01-paper-step-map.md`

## Evidence

- Sources inspected: `Project/Workspace/Radix/*.lean`
- Commands: `just check-file` on each new module succeeded. `lake build Project` succeeded.

## Findings

- `Basic.lean` defines signed-radix evaluation, admissible partitions, and factorial solutions.
- `NegativeDigits.lean` expands a natural number in a negative radix and bounds the expansion length.
- `GeneralWeight.lean` records the Theorem 1 interval, reservoir, suffix, and congruence lemmas.
- `SignedFactorial.lean` records the local pair and triple comparisons of Corollary 2.
- `PositiveConstruction.lean` constructs residue-class witnesses for bases at least `3`.
- `BinaryConstruction.lean` constructs residue-class witnesses for base `2`.
- `NegativeBuild.lean`, `NegativeConstruct.lean`, and `NegativeResidue.lean` construct negative-radix witnesses and prove `negative_residue_classes_infinite` and `signed_residue_classes_infinite`.
- `DecimalResidues.lean` proves `residueClass_seq_infinite`, `lastDigitClass_seq_infinite`, and `residue_witness_trailing`.
- `RootTransfer.lean` proves zero insertion, fixed-width substitution, and the binary codes of `-1 + i`.
- `Obstruction.lean` proves that a polynomial vanishing at a transcendental is zero, and that a positive single digit equals its factorial only at `1` and `2`.
- `Carlitz.lean` proves the `F_2[T]` product identity for `D_2` and records the example partition.
- `Bounds.lean` records the Proposition 5 constants.
- `Enumeration.lean` records the multiplicity bound, residue fibers, and density consequences.

Encoding deviations:

- Digits are stored least significant first. The project membership encoding for A182478 remains most significant first, and the decimal construction relates the two orders through the existing least-significant translation.
- Negative expansion uses integer remainders and a fuel recursion.
- Negative groups of four switch a pair ending in zero when one is available, and otherwise switch a triple. This encodes the paper's pair and triple comparison.
- The binary construction switches a non-tied pair inside a triple and keeps the remaining digit as a singleton, so the other blocks have length at most two.
- Theorem 1 is represented by its interval, reservoir, suffix, and congruence lemmas. The factorial constructions realize the correction for the factorial weight.
- The Carlitz development records the `F_2[T]` example, the product identity, and the unbounded parameter family.
- Proposition 5 is recorded as the explicit constants and their logarithmic consequences. The constructions use their own explicit thresholds.
- Proposition 6 is represented by the multiplicity-vector bound. A bounded enumeration is not treated as a proof of an unbounded claim.
- Density is encoded as nonemptiness of every residue fiber, which follows from residue-class infinitude.

## Literature step map

See examination 01.

## Ideas generated

- See examination 03.

## Open points

- A construction for superfactorial and factorial-power weights is not yet written.
- A general Carlitz factorial on arbitrary coefficient strings is not yet defined.
