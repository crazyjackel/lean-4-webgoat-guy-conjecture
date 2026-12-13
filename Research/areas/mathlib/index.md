# Area: mathlib

## Scope

Mathlib declarations, missing library support, and upstreaming candidates under `Project/Mathlib/`.

## Current understanding

- The project depends on Mathlib `v4.33.1`.
- `Project/Mathlib/` is reserved for declarations missing from current Mathlib.
- A182478 uses `Nat.digits`, `Nat.ofDigits`, `Nat.factorial`, `Set.Finite`, and `Set.Infinite`.
- The large-remainder comparison uses `Nat.ofDigits_lt_base_pow_length`, `Nat.digits_length_le_iff`, `Nat.le_div_iff_mul_le`, and `List.length_filter_le`.
- The tighter packed bound uses `Nat.div_add_mod`, `Nat.div_mul_le_self`, `Nat.add_sub_of_le`, and `Nat.mul_factorial_pred`. The leading-value `7` argument uses `List.filter_eq_self`.
- The uniform tail cutoffs use `Nat.mul_lt_mul_of_lt_of_le`, `Nat.mul_lt_mul_of_pos_right`, and `Nat.pow_le_pow_right`.
- The middle-band bounds use `Nat.le_div_iff_mul_le`, `Nat.le_sub_one_of_lt`, and `max_le`.
- The packed configuration uses `Nat.ofDigits_digits`. The infinite-class split uses finite unions and `Set.Finite.subset`.
- Trailing digits use `Nat.self_mod_pow_eq_ofDigits_take` and `Nat.mod_mod_of_dvd`. Factorial modularity uses `Nat.dvd_factorial` and `Nat.factorial_dvd_factorial`.
- The divisibility of `T!` by `10^d` uses `Nat.factorial_eq_prod_range_add_one`, `Finset.prod_image`, and `Finset.prod_dvd_prod_of_subset`.
- Digit reversal uses `Nat.digits_ofDigits`, `Nat.digits_def'`, `Nat.ofDigits_append_zero`, and `Nat.ofDigits_lt_base_pow_length`.

## Examination links

- 2026-12-13T1054-skill-setup / [01: Current project state](../../sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md)
- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [03: Tighter packed bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md)
- 2026-12-13T1652-large-remainder / [05: Uniform residual cutoffs](../../sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md)
- 2026-12-13T1652-large-remainder / [07: Middle-band hunt](../../sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md)
- 2026-12-13T1652-large-remainder / [08: Tightness of the tighter packed remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md)
- 2026-12-13T1652-large-remainder / [09: Remaining classes that could be infinite](../../sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md)
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T1652-large-remainder / [12: Trailing-value reconstruction from the surviving sum](../../sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md)
- 2026-12-13T1652-large-remainder / [14: Reversal transfer between the edge classes](../../sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md)
