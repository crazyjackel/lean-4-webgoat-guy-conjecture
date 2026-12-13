# Notes: factorials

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
