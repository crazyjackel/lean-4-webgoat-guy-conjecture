# Examination 04: Open-question comparison

- Session: 2026-12-14T2327-radix-factorions-paper
- Date: 2026-12-15
- Areas: number-theory, combinatorics, lean-formalization
- Request: See whether the paper advances the open questions for A182478.

## Question

Which open questions change after the residue-class formalization?

## Prior notes consulted

- `Research/ideas/local-constraints/last-digit-finite-classes.md`
- `Research/ideas/constructions/remaining-constructions-after-bushuev.md`
- `Research/ideas/leading-bounds/leading-value-bounded.md`
- `Research/ideas/leading-bounds/leading-largest-finite.md`
- `Research/ideas/membership-classes/palindromic-members-finite.md`
- `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`

## Evidence

- `residueClass_seq_infinite` proves that every residue class of `seq` is infinite.
- `lastDigitClass_seq_infinite` proves that every last-digit class of `seq` is infinite.
- `residue_witness_trailing` places the decimal witnesses in `BushuevMembers` and `TrailingLargestMembers`.
- `signed_residue_classes_infinite` proves residue-class infinitude for every integer radix with absolute value at least `2`.

## Findings

- Residue-class infinitude advances the last-digit picture: every last-digit class of `seq` is infinite, so a finiteness argument cannot succeed by showing that one last-digit class of the whole sequence is empty or finite. It does not prove finiteness of any named category.
- The residue-class witnesses still end in the block `M` near `M!`, with short remaining blocks. They strengthen the infinite trailing family. They do not by themselves produce infinitely many leading-largest, middle-pivot, centered-pivot, or palindromic members outside the Bushuev family.
- `LeadingValueBounded`, `LeadingLargestFinite`, `PalindromicMembersFinite`, `LargeRemainderMiddleBandTight`, and coverage of every member by the named constructions remain open. No proof from this paper settles one of them.
- Palindromic finiteness still depends on the last-digit classes `1` through `9` of the palindromic members. Infinitely many members in each last-digit class of `seq` does not decide those subclasses.

## Ideas generated

- `Research/ideas/radix-factorions/residue-class-infinitude-a182478.md`

## Open points

- Last-digit classes of palindromic members remain the relevant subclasses for palindromic finiteness.
