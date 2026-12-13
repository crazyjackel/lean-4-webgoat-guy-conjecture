# Notes: mathlib

## 2026-12-13 — Dependency pin

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md`
- Summary: Mathlib is pinned at `v4.33.1`. A182478 uses digit, factorial, and finite-set declarations from Mathlib.

## 2026-12-13 — Digit length of a block value

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: `Nat.ofDigits_lt_base_pow_length` and `Nat.digits_length_le_iff` show that a decimal block is at least as long as the digit length of its value. `Nat.le_div_iff_mul_le` then bounds the number of blocks of value `M - 1`.
