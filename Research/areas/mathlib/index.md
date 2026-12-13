# Area: mathlib

## Scope

Mathlib declarations, missing library support, and upstreaming candidates under `Project/Mathlib/`.

## Current understanding

- The project depends on Mathlib `v4.33.1`.
- `Project/Mathlib/` is reserved for declarations missing from current Mathlib.
- A182478 uses `Nat.digits`, `Nat.ofDigits`, `Nat.factorial`, `Set.Finite`, and `Set.Infinite`.
- The large-remainder comparison uses `Nat.ofDigits_lt_base_pow_length`, `Nat.digits_length_le_iff`, `Nat.le_div_iff_mul_le`, and `List.length_filter_le`.

## Examination links

- 2026-12-13T1054-skill-setup / [01: Current project state](../../sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md)
- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
