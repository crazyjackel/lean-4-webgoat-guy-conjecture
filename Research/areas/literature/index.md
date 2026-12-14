# Area: literature

## Scope

OEIS entries and other sources that state or study A182478.

## Current understanding

- [OEIS A182478](https://oeis.org/A182478) defines the sequence and lists known terms.
- [OEIS A014080](https://oeis.org/A014080) is the factorion subsequence.
- Block-factorion language matches the contiguous-block reading of the OEIS definition.
- *Extended Factorions Near Every Sufficiently Large Factorial* constructs, for every sufficiently large `M`, an extended factorion near `M!` whose final block is `M`. The accompanying Lean file uses the bound `r ≤ 9! * D + 20 * M`. The definition comparison with `IsMember` found no mismatch after reversing digit order. Compilation of that external file is unchecked on this project's toolchain.
- The construction is formalized in this project, and `infiniteSequence` proves `InfiniteSequence`.
- That trailing construction is named the Bushuev construction. `bushuevMembers_infinite` proves that its member set is infinite.
- The literature construction does not discuss palindromic members. Among the 53 listed OEIS A182478 terms, the only palindromes are `1` and `2`.

## Examination links

- 2026-12-13T1054-skill-setup / [02: Working mathematical target](../../sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md)
- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [04: Literature construction and definition check](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [06: Formalization of the trailing construction](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [08: Bushuev construction](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/08-bushuev-construction.md)
- 2026-12-14T0355-palindromic-bushuev-ideas / [01: Palindromic members from Bushuev ideas](../../sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md)
