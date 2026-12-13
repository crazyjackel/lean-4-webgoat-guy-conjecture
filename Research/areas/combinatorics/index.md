# Area: combinatorics

## Scope

Digit partitions, block truncations, and counting arguments for A182478.

## Current understanding

- A182478 members are decimal strings split into contiguous blocks whose factorial sum recovers the number.
- Leading, trailing, and middle largest-block cases are the main combinatorial split.
- A truncation has at most as many blocks as the number has decimal digits.
- For a leading-largest witness with leading value at least `2`, the non-maximal blocks contribute a remainder of at most `(k - m) * (M - 1)!`.
- The leading block of a positive member is the canonical decimal representation of its value.
- A leading-largest witness with leading value `M ≥ 1` has digit length at most `2 * M^2 + 2`.
- Remainder blocks lie in the tail, so the remainder is at most the tail length times `(M - 1)!` when the leading value is at least `2`.
- Blocks of value `M - 1` occupy at least `digitLength (M - 1)` digits, which gives a packed remainder bound.

## Examination links

- 2026-12-13T1054-skill-setup / [02: Working mathematical target](../../sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md)
- 2026-12-13T1102-a182478 / [02: Formalizable pivot statements](../../sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md)
- 2026-12-13T1615-leading-largest / [01: Leading-largest finiteness reduction](../../sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md)
- 2026-12-13T1615-leading-largest / [02: Remaining leading-largest conjectures](../../sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md)
- 2026-12-13T1633-leading-value / [01: Leading block prefix and digit length](../../sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md)
- 2026-12-13T1633-leading-value / [02: Leading-value bound attempt](../../sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md)
- 2026-12-13T1652-large-remainder / [01: Tail-length remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
