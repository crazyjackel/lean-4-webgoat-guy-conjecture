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

## 2026-12-13 — Division bounds for multiplicity

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: `Nat.le_div_iff_mul_le` turns a product bound into a quotient bound. `Nat.le_sub_one_of_lt` turns a strict upper bound into a bound by the predecessor. `max_le` compares the larger of two lower bounds with the remainder.

## 2026-12-13 — Canonical digits and finite differences

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md`
- Summary: `Nat.ofDigits_digits` shows that the canonical decimal digits of `k` recover `k`. `List.replicate` then builds the packed configuration whose factorial sum equals the tighter packed bound. `Set.Finite.subset` and finite unions show that an infinite set minus a finite set stays infinite.

## 2026-12-13 — Trailing digits and factorial divisibility

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: `Nat.self_mod_pow_eq_ofDigits_take` identifies `n % 10^L` with the least significant `L` digits. `Nat.dvd_factorial` and `Nat.factorial_dvd_factorial` show that factorials of large enough values are divisible by powers of `10`. `Nat.mod_mod_of_dvd` compares residues modulo a divisor of a power of `10`.

## 2026-12-13 — Factorial as a product

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: `Nat.factorial_eq_prod_range_add_one` writes `T!` as the product of `1` through `T`. `Finset.prod_image` and `Finset.prod_dvd_prod_of_subset` then show that the product of the first `d` multiples of `p` divides `T!` when `p * d ≤ T`. `Nat.Coprime.pow` combines the powers of `2` and `5`.

## 2026-12-13 — Digit reversal and reversed blocks

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md`
- Summary: `Nat.digits_ofDigits` recovers the digits of a reversed representation when the last digit is nonzero. `Nat.digits_def'` identifies the last digit with the residue modulo `10`. `Nat.ofDigits_append_zero` and `Nat.ofDigits_lt_base_pow_length` show that a trailing zero makes the reversed value smaller than the original number. `List.map_reverse` and `List.dropLast_append_getLast` describe the reversed blocks.
