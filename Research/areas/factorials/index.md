# Area: factorials

## Scope

Factorial growth, gaps, and the contribution of block factorials to A182478 sums.

## Current understanding

- `(n + 1)! = (n + 1) * n!`.
- The gap between consecutive factorials grows for `n ≥ 1`.
- A dominant largest factorial constrains leading digits through multiples of that factorial.
- For leading value at least `2`, factorial comparison is value comparison, so every block value is at most the leading value.
- If the leading value is `1`, every other block value is `0` or `1`.
- A leading-largest witness is at least `M!`, because the leading block contributes `M!`.
- If the number equals its leading block, then `M = M!`, so the leading value is `1` or `2`.
- For leading value at least `2`, remainder factorials are at most `(M - 1)!`. For leading value at least `3`, remainder blocks whose value is not `M - 1` contribute at most `(M - 2)!`.

## Examination links

- 2026-12-13T1102-a182478 / [02: Formalizable pivot statements](../../sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md)
- 2026-12-13T1615-leading-largest / [01: Leading-largest finiteness reduction](../../sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md)
- 2026-12-13T1615-leading-largest / [02: Remaining leading-largest conjectures](../../sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md)
- 2026-12-13T1633-leading-value / [01: Leading block prefix and digit length](../../sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md)
- 2026-12-13T1633-leading-value / [02: Leading-value bound attempt](../../sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md)
- 2026-12-13T1652-large-remainder / [01: Tail-length remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
