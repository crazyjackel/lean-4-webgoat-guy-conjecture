# Notes: factorials

## 2026-12-13 — Shared factorial residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`
- Summary: Factorials of values at least `5` vanish modulo `10`, and factorials of values at least `10` vanish modulo `100`. Both edge classes therefore share the last-digit residue of the small-factorial sum and the last-two-digit residue of the factorials of blocks with value less than `10`.

## 2026-12-13 — Growth and multiples

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`
- Summary: Factorial gaps increase, and only finitely many multiples of a fixed factorial can occur below a fixed bound.

## 2026-12-13 — Leading factorial slices

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`
- Summary: A leading-largest witness with leading value `M` has sum at most `D * M!`. For each fixed `M`, exponential digit growth eventually beats that linear bound, so only finitely many such members exist. The remaining factorial question is whether the leading value itself is bounded.

## 2026-12-13 — Leading factorial size

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md`
- Summary: The leading block contributes `M!`, so the member is at least `M!`. Using `M! ≤ M^M`, the digit length of such a witness is at most `2 * M^2 + 2`. If the remainder is below the trailing place value, the leading value is the leading part of `m * M!` or one more. That comparison has not yet bounded `M`.

## 2026-12-13 — Remainder factorial packing

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: Remainder factorials are at most `(M - 1)!`, and the number of remainder blocks is at most the tail length. Blocks of value `M - 1` use at least `digitLength (M - 1)` digits, so the remainder is at most `(t / digitLength (M - 1)) * (M - 1)! + t * (M - 2)!` for leading value at least `3`.

## 2026-12-13 — Leftover factorial contribution

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: After blocks of value `M - 1` take at least `digitLength (M - 1)` digits each, the smaller factorials contribute at most the leftover length times `(M - 2)!`. For leading value `7` and tail length `3`, the only remainder large enough to reach the forced lower bound uses three blocks of value `6`.

## 2026-12-13 — Multiplicity and the place value

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: A large remainder forces the multiplicity times `(M - 1)!` below the place value. If the place value is at most twice `(M - 1)!`, the multiplicity is one. The tighter packed bound stays at most the tail length times `(M - 1)!`.

## 2026-12-13 — Blocks of value `M - 1`

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: If no block has value `M - 1`, the remainder is bounded by the smaller factorials. When those smaller factorials cannot reach the place value, a large remainder needs at least one block of value `M - 1`.

## 2026-12-13 — Attained packed factorials

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md`
- Summary: Blocks of value `M - 1` contribute `(M - 1)!` each, and leftover blocks of value `M - 2` contribute `(M - 2)!` each. Their packed configuration sums to the tighter packed bound.

## 2026-12-13 — Factorial residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: Factorials of values at least `5` end in `0`. Factorials of values at least `10` end in `00`. The last digits of `0!` through `4!` are `1`, `1`, `2`, `6`, and `4`. A factorial divisible by a power of `10` contributes nothing to the corresponding residue of the truncation sum.

## 2026-12-13 — Divisibility by a power of ten

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: If `5 * d ≤ T`, then `10^d` divides `T!`. For `T ≥ 5`, this applies with `d = digitLength T`. A factorial not divisible by `10^m` comes from a value less than `5 * m`.
