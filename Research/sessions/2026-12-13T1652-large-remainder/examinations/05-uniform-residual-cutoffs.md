# Examination 05: Uniform residual cutoffs

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Advance the large-remainder comparison with inequalities that apply to every leading value at least `8`.

## Question

Can the residual large-remainder cases be narrowed by comparisons that hold for every leading value, rather than by checking one leading value at a time?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`: the tighter packed bound and `LargeRemainderResidualTight`.
- `Research/ideas/leading-bounds/large-remainder-residual.md`: the remaining comparison for leading values at least `8`.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LeadingLargest.lean`.
- Searches: `Nat.mul_lt_mul_of_lt_of_le`, `Nat.mul_lt_mul_of_pos_right`, `Nat.pow_le_pow_right`, `Nat.div_add_mod`, `Nat.div_le_self`, `Nat.mod_le`.
- Commands: `just check-file Project/A182478/LargeRemainder.lean` and `just check` succeeded.

## Findings

- If the tail bound is below the place value at one tail length, and `(M - 1)!` is smaller than `9` times that place value, every longer tail stays below the place value. Verified by `tail_mul_lt_place_of_ge` and `large_remainder_impossible_of_tail_ge`.
- If the tail length is positive and at least the digit length of the tail plus the digit length of `(M - 1)!`, then `t * (M - 1)! < 10^t`. Verified by `tail_mul_lt_place_of_digitLength_le`.
- A large remainder with positive tail length therefore has tail length below that digit-length cutoff. Verified by `tail_lt_digitLength_cutoff_of_large_remainder`.
- If the tail length plus the digit length of `M + 1` is at most one less than the digit length of `M!`, the prefix window lies below `M!`. Verified by `window_below_factorial_of_short_tail` and `false_of_short_tail`.
- A leading-value witness therefore has tail length above that short-tail cutoff. Verified by `short_tail_cutoff_lt_of_witness`.
- If the place value is at most twice `(M - 1)!`, a large remainder forces multiplicity one. Verified by `count_eq_one_of_place_le_two_pred_factorial`.
- On that range, the count-one comparisons against the tail bound and the tighter packed bound apply. Verified by `false_of_forced_count_one_tail` and `false_of_forced_count_one`.
- For `M ≥ 3`, the tighter packed bound is at most the tail length times `(M - 1)!`. Verified by `tight_packed_le_tail_mul`.
- These comparisons hold for every leading value in their range. They leave a middle tail band. The remaining claim is `LargeRemainderMiddleBand`, which quantifies over every leading value at least `8` and records the band, the forced multiplicity, and the count-one lower bounds.
- If `LargeRemainderMiddleBand` holds, then `LargeRemainderResidualTight` holds. Verified by `largeRemainderResidualTight_of_middleBand`.
- If `LargeRemainderMiddleBand` holds, then `LargeRemainderCannotChangeLeadingDigits` holds. Verified by `largeRemainderCannotChangeLeadingDigits_of_middleBand`.
- The uniform comparisons do not by themselves exclude every middle-band witness. `LargeRemainderMiddleBand` is not proved. Leading value `8` was not treated as a separate finished case.

## Literature step map

Not applicable.

## Ideas generated

- Large remainder middle band — `Research/ideas/leading-bounds/large-remainder-middle-band.md`
- Large remainder residual — `Research/ideas/leading-bounds/large-remainder-residual.md`

## Open points

- Prove or refute `LargeRemainderMiddleBand`.
- The remaining witnesses, if any, lie between the short-tail cutoff and the long-tail cutoff, and satisfy the multiplicity bound.
