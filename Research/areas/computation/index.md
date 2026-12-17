# Area: computation

## Scope

Small-case evaluation, certificates, and computational checks that support A182478 statements.

## Current understanding

- The binary example `724` is recorded by block values `[1, 6, 1, 1, 0]`, whose factorials sum to `724`. This bounded check illustrates a solution and does not prove an unbounded claim.
- Membership of `1`, `2`, `145`, `40585`, and `6402374184741226` is proved in Lean by explicit truncations.
- Among the 53 listed OEIS terms, the only palindromes are `1` and `2`. Decimal palindromes of length `1` through `14` include only the members `1` and `2`. This is computational evidence only.
- `145` is recorded as a trailing-largest example.
- A bounded search of feasible prefix windows found the leading-largest witness `2`, and no leading-largest witnesses for leading values `3` through `10`. This is computational evidence only.
- A bounded check of residual windows suggested that the tighter packed bound falls below the place value for some tail lengths, and that the window lower bound exceeds the packed bound for some multiplicities. That check is planning evidence only. The Lean proof does not depend on it.
- For `145`, the trailing block is `[5]`, and the last digit `5` matches `(1! + 4!) % 10`. This is computational evidence only.
- Among the 53 terms listed by OEIS A182478, a search of witnessing truncations found leading-largest witnesses only for `1` and `2`, both palindromes. This is computational evidence only.
- The pivot tree of `40585` does not branch at the root. The pivot tree of `6402374184741226` branches, and the branches end at leading-largest, trailing-largest, or singleton sides. `145` is trailing-largest. These facts are proved in Lean for the recorded witnesses.
- An exhaustive search of leading-largest block sequences for leading values `1` through `10` found small-remainder witnesses only for `1` and `2`. This is computational evidence only.
- On `6402374184741226`, the left factorial sum minus `3!` and the right factorial sum minus `12!` are both `5810`. This subtraction is now proved in Lean.
- The multiplicity recovery statements are checked in Lean for `145`, `40585`, and `6402374184741226`.
- Digit cost, padding, leftover sums, and side splits are checked in Lean for `145`, `40585`, and `6402374184741226`. On `145`, the leftover at value `5` is `1! + 4!`. On `40585`, the sides split the remaining values around the pivot at index `3`. On `6402374184741226`, `[0, 2]` has padding `1`, and the sides share `6`, `4`, `7`, and `2`.
- The leading-largest constraints are checked in Lean for the single-block witnesses `1` and `2`. Each leading value occurs once, the leftover is `0`, and the leading block has padding `0`.
- A bounded search of members with digit length at most `6` and block values at most `12` found members `1`, `2`, `145`, and `40585`. Mixed witnesses occurred only for `1` and `2`. Leading-smallest witnesses occurred for `1`, `2`, and `145`. Trailing-smallest witnesses occurred only for `1` and `2`. This is computational evidence only.
- Every witnessing truncation of the 53 terms listed by OEIS A182478 contains a block of value less than `5`, including members whose last digit is `0`. This is computational evidence only.
- Every witnessing truncation of those listed terms satisfies the last-digit congruence for the counts of values less than `5`. This is computational evidence only.
- A search of leading-largest block sequences for leading value `13` and digit length `11` found no large-remainder witness. A numerical filter of the middle-band inequalities left surviving cases for many leading values from `13` through at least `200`. These checks are computational evidence only.
- At the external threshold `2 * 10^200`, the written width inequality, the bound `2 * B ≤ 20 * m`, and the comparison `d * 362880 + 2 < B` hold. This is computational evidence only. It does not compile the external proof.

## Examination links

- 2026-12-13T1054-skill-setup / [02: Working mathematical target](../../sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md)
- 2026-12-13T1102-a182478 / [03: Known A182478 examples](../../sessions/2026-12-13T1102-a182478/examinations/03-known-examples.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [03: Tighter packed bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md)
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T2036-nonpalindromic-leading / [01: Non-palindromic leading-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md)
- 2026-12-13T2126-zero-prime-factorial-ranking / [03: Side-sum subtraction on the centered example](../../sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/03-side-sum-subtraction.md)
- 2026-12-13T2047-pivot-tree / [03: Pivot trees of the known middle-largest examples](../../sessions/2026-12-13T2047-pivot-tree/examinations/03-known-example-branching.md)
- 2026-12-13T2036-nonpalindromic-leading / [04: Leading-part bound](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md)
- 2026-12-13T2036-nonpalindromic-leading / [05: Leading-smallest and trailing-smallest witnesses](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md)
- 2026-12-13T2144-last-digit-under-five-factorial / [03: Last digit zero](../../sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/03-last-digit-zero.md)
- 2026-12-13T2144-last-digit-under-five-factorial / [04: Combinations for each last digit](../../sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/04-last-digit-combinations.md)
- 2026-12-13T2053-middle-band-tight / [01: Middle-band discoveries so far](../../sessions/2026-12-13T2053-middle-band-tight/examinations/01-middle-band-discoveries.md)
- 2026-12-14T0137-factorial-ranking-side-sum / [03: Multiplicity recovery](../../sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/03-multiplicity-recovery.md)
- 2026-12-14T0208-hierarchy-digit-cost-side-placement / [05: Witness checks](../../sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/05-witness-checks.md)
- 2026-12-14T0218-leading-largest-hierarchy-constraints / [04: Leftover sum of a leading-largest witness](../../sessions/2026-12-14T0218-leading-largest-hierarchy-constraints/examinations/04-leading-leftover.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [04: Literature construction and definition check](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [06: Formalization of the trailing construction](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md)
- 2026-12-14T0355-palindromic-bushuev-ideas / [01: Palindromic members from Bushuev ideas](../../sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md)
- 2026-12-14T2327-radix-factorions-paper / [02: Radix formalization](../../sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md)
