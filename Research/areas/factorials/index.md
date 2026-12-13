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
- The tighter packed bound charges those smaller factorials only against the leftover tail digits.
- For leading value `7`, three blocks of value `6` contribute `3 * 720`, and the leading block contributes `5040`.
- If the place value is at most twice `(M - 1)!`, a large remainder forces multiplicity one.
- The tighter packed bound is at most the tail length times `(M - 1)!`.
- Multiplicity at least `2` can occur with a large remainder only when the place value is larger than twice `(M - 1)!`.
- If the smaller factorials cannot reach the place value, a large remainder needs a block of value `M - 1`.
- The packed configuration of blocks of value `M - 1` and leftover blocks of value `M - 2` attains the tighter packed bound.
- Factorials of values at least `5` are divisible by `10`, and factorials of values at least `10` are divisible by `100`. Divisibility by a power of `10` passes to every larger factorial.
- For `T ≥ 5`, `10^(digitLength T)` divides `T!`. A surviving block for modulus `10^m` has value less than `5 * m`.
- Both edge classes share the last-digit residue from blocks of value less than `5`, and the last-two-digit residue from blocks of value less than `10`.

## Examination links

- 2026-12-13T1102-a182478 / [02: Formalizable pivot statements](../../sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md)
- 2026-12-13T1615-leading-largest / [01: Leading-largest finiteness reduction](../../sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md)
- 2026-12-13T1615-leading-largest / [02: Remaining leading-largest conjectures](../../sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md)
- 2026-12-13T1633-leading-value / [01: Leading block prefix and digit length](../../sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md)
- 2026-12-13T1633-leading-value / [02: Leading-value bound attempt](../../sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md)
- 2026-12-13T1652-large-remainder / [01: Tail-length remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [03: Tighter packed bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md)
- 2026-12-13T1652-large-remainder / [04: Prefix-window bound on the leading value](../../sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md)
- 2026-12-13T1652-large-remainder / [05: Uniform residual cutoffs](../../sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md)
- 2026-12-13T1652-large-remainder / [06: Uniform fallback for the leading-value bound](../../sessions/2026-12-13T1652-large-remainder/examinations/06-uniform-leading-value-fallback.md)
- 2026-12-13T1652-large-remainder / [07: Middle-band hunt](../../sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md)
- 2026-12-13T1652-large-remainder / [08: Tightness of the tighter packed remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md)
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T1652-large-remainder / [12: Trailing-value reconstruction from the surviving sum](../../sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md)
- 2026-12-13T1652-large-remainder / [15: Edge-finiteness equivalence](../../sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md)
