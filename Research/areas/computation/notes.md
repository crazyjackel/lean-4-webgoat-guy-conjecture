# Notes: computation

## 2026-12-14 — Short palindromic block-factorion search

- Source: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`
- Summary: Among the 53 listed OEIS terms, the only palindromes are `1` and `2`. An exhaustive partition check of decimal palindromes of length `1` through `14` found membership only for `1` and `2`. This is computational evidence only.

## 2026-12-14 — Kernel check of the trailing construction

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`
- Summary: `lake build Project` checks the formalized construction. The earlier threshold illustration remains computational evidence only.

## 2026-12-14 — Threshold illustration for the trailing construction

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`
- Summary: At `m = 2 * 10^200`, the written width and size inequalities of the external construction hold. This is computational evidence only.

## 2026-12-14 — Leading-largest checks on 1 and 2

- Source: `Research/sessions/2026-12-14T0218-leading-largest-hierarchy-constraints/examinations/04-leading-leftover.md`
- Summary: Lean checks the leading-largest split, padding, digit cost, and leftover on the single-block witnesses `1` and `2`. Each leading value occurs once, and the leftover is `0`.

## 2026-12-14 — Digit-cost and side-split checks

- Source: `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/05-witness-checks.md`
- Summary: Lean checks digit cost, padding, leftover sums, and side splits on `145`, `40585`, and `6402374184741226`.

## 2026-12-14 — Recovery checks on known witnesses

- Source: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/03-multiplicity-recovery.md`
- Summary: Lean checks recover the maximal multiplicity of `145`, `40585`, and `6402374184741226` as the corresponding factorial quotient. The centered side-sum subtraction is proved for `6402374184741226`.


## 2026-12-13 — Middle-band searches

- Source: `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/01-middle-band-discoveries.md`
- Summary: A search of leading-largest block sequences for leading value `13` and digit length `11` found no large-remainder witness. A numerical filter left surviving middle-band cases for many leading values from `13` through at least `200`. These checks are computational evidence only.


## 2026-12-13 — Last-digit combinations of listed terms

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/04-last-digit-combinations.md`
- Summary: Every witnessing truncation of the 53 listed OEIS terms satisfies the last-digit congruence and the parity condition on the count of values `0` or `1`. This is computational evidence for those terms.

## 2026-12-13 — Values less than 5 in listed terms

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/03-last-digit-zero.md`
- Summary: Every witnessing truncation of the 53 terms listed by OEIS A182478 contains a block of value less than `5`, including members whose last digit is `0`. This is computational evidence for those terms.

## 2026-12-13 — Smallest-edge classification of short members

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`
- Summary: A bounded search of members with digit length at most `6` and block values at most `12` found mixed witnesses only for `1` and `2`, leading-smallest witnesses for `1`, `2`, and `145`, and trailing-smallest witnesses only for `1` and `2`. This is computational evidence only and does not prove finiteness.

## 2026-12-13 — Pivot trees of known middle-largest witnesses

- Source: `Research/sessions/2026-12-13T2047-pivot-tree/examinations/03-known-example-branching.md`
- Summary: `40585` with blocks `4|0|5|8|5` has its maximum at `8!`. The left side is trailing-largest, the right side is a single block, and the tree does not branch at the root. `6402374184741226` is a centered pivot whose tree branches. Its left maximum is `7!`, its right maximum is `12!`, and the branches end at leading-largest, trailing-largest, or singleton sides. `145` is trailing-largest.

## 2026-12-13 — Known members checked in Lean

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/03-known-examples.md`
- Summary: Explicit truncations prove membership of the first recorded A182478 examples, including the two-digit block `(02)` in `6402374184741226`.

## 2026-12-13 — Leading-largest window search

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: A bounded search of the feasible prefix windows found the leading-largest witness `2` for leading value `2`, and no witnesses for leading values `3` through `10`. The Lean proof does not depend on that search.

## 2026-12-13 — Residual window check

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: A bounded check of residual windows suggested that the tighter packed bound and the forced remainder comparison exclude some cases and leave others open, including leading value `7` with tail length `3` and multiplicity `1`. The Lean proof of the leading-value `7` exclusion does not depend on that check.

## 2026-12-13 — Trailing residue of 145

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: For `145`, the trailing block is `[5]`, and the last digit `5` matches `(1! + 4!) % 10`. This is computational evidence only.

## 2026-12-13 — Small-remainder leading-largest search

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md`
- Summary: An exhaustive search of leading-largest block sequences for leading values `1` through `10` found small-remainder witnesses only for `1` and `2`. This is computational evidence only.

## 2026-12-13 — Side sums of the centered example

- Source: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/03-side-sum-subtraction.md`
- Summary: Direct evaluation gives left sum `5816` and right sum `479007410` for the centered witness of `6402374184741226`. Subtracting `3!` from the left and `12!` from the right leaves `5810` on both sides. This is computational evidence for that example.

## 2026-12-13 — Small factorial residues

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`
- Summary: The factorial residues used by the modular classes are `0! = 1`, `1! = 1`, `2! = 2`, `3! = 6`, `4! = 24`, and `5! = 120`. The Lean proofs evaluate the needed divisibilities and residues with `decide`.

## 2026-12-13 — Last-digit classes of the categories

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md`
- Summary: The last-digit classes are defined by the residue `n % 10`. No computational census of those classes was required for the finite-union implications.
