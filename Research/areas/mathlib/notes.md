# Notes: mathlib

## 2026-12-13 — Dependency pin

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md`
- Summary: Mathlib is pinned at `v4.33.1`. A182478 uses digit, factorial, and finite-set declarations from Mathlib.

## 2026-12-13 — Digit length of a block value

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: `Nat.ofDigits_lt_base_pow_length` and `Nat.digits_length_le_iff` show that a decimal block is at least as long as the digit length of its value. `Nat.le_div_iff_mul_le` then bounds the number of blocks of value `M - 1`.

## 2026-12-13 — Division and leftover digits

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: `Nat.div_add_mod` splits the tail length into full blocks of value `M - 1` and leftover digits. `Nat.mul_factorial_pred` compares `digitLength (M - 1) * (M - 2)!` with `(M - 1)!`.

## 2026-12-13 — Digit length and powers of ten

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: `Nat.mul_lt_mul_of_lt_of_le` compares a product with a product of powers of `10`. `Nat.pow_le_pow_right` then compares those powers when the exponents are ordered.
