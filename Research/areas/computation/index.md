# Area: computation

## Scope

Small-case evaluation, certificates, and computational checks that support A182478 statements.

## Current understanding

- Membership of `1`, `2`, `145`, `40585`, and `6402374184741226` is proved in Lean by explicit truncations.
- `145` is recorded as a trailing-largest example.
- A bounded search of feasible prefix windows found the leading-largest witness `2`, and no leading-largest witnesses for leading values `3` through `10`. This is computational evidence only.
- A bounded check of residual windows suggested that the tighter packed bound falls below the place value for some tail lengths, and that the window lower bound exceeds the packed bound for some multiplicities. That check is planning evidence only. The Lean proof does not depend on it.
- For `145`, the trailing block is `[5]`, and the last digit `5` matches `(1! + 4!) % 10`. This is computational evidence only.
- Among the 53 terms listed by OEIS A182478, a search of witnessing truncations found leading-largest witnesses only for `1` and `2`, both palindromes. This is computational evidence only.
- The pivot tree of `40585` does not branch at the root. The pivot tree of `6402374184741226` branches, and the branches end at leading-largest, trailing-largest, or singleton sides. `145` is trailing-largest. These facts are proved in Lean for the recorded witnesses.
- An exhaustive search of leading-largest block sequences for leading values `1` through `10` found small-remainder witnesses only for `1` and `2`. This is computational evidence only.

## Examination links

- 2026-12-13T1054-skill-setup / [02: Working mathematical target](../../sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md)
- 2026-12-13T1102-a182478 / [03: Known A182478 examples](../../sessions/2026-12-13T1102-a182478/examinations/03-known-examples.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [03: Tighter packed bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md)
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T2036-nonpalindromic-leading / [01: Non-palindromic leading-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md)
- 2026-12-13T2047-pivot-tree / [03: Pivot trees of the known middle-largest examples](../../sessions/2026-12-13T2047-pivot-tree/examinations/03-known-example-branching.md)
- 2026-12-13T2036-nonpalindromic-leading / [04: Leading-part bound](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md)
