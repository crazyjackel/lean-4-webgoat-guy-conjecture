# Examination 03: Tighter packed bound and residual comparison

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Advance the residual large-remainder comparison with a tighter packed bound and the prefix-window remainder.

## Question

Does the tighter packed bound, together with the remainder forced by the prefix window, close the residual large-remainder cases, or does a smaller comparison remain?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`: the packed bound and `LargeRemainderResidual`.
- `Research/ideas/leading-bounds/large-remainder-residual.md`: the remaining comparison for leading values at least `7`.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingValue.lean`.
- Searches: `Nat.div_add_mod`, `Nat.div_mul_le_self`, `Nat.add_sub_of_le`, `Nat.add_sub_assoc`, `Nat.mul_factorial_pred`, `List.filter_eq_self`.
- Commands: `just check-file Project/A182478/LargeRemainder.lean` and `just check` succeeded.

## Findings

- Blocks of value `M - 1` use at least `digitLength (M - 1)` digits each. The smaller factorials can occupy only the leftover tail digits, so their contribution is at most the leftover length times `(M - 2)!`. Verified by `lower_count_le_leftover`.
- The tighter packed bound is `tightPackedRemainderBound M t = (t / d) * (M - 1)! + (t % d) * (M - 2)!`, where `d = digitLength (M - 1)`.
- For `M ≥ 3`, the remainder is at most that tighter bound. Verified by `remainder_le_tight_packed`, using `tight_packed_mono`.
- If the tighter packed bound is smaller than the place value, a remainder at least as large as the place value cannot occur. Verified by `large_remainder_impossible_of_tight_packed_lt`.
- The remainder is `n - m * M!`, and `n` is at least `M` times the place value. If that forced lower bound is larger than the tighter packed bound, no such witness exists. Verified by `false_of_window_remainder_gt_packed`.
- The same comparison applies when the multiplicity is one and the count-one lower bound exceeds the tighter packed bound. Verified by `false_of_count_one_gt_tight_packed`.
- If the remainder reaches the place value, the multiplicity times `(M - 1)!` is strictly smaller than the place value. This is the existing lemma `place_gt_count_mul_pred_factorial`.
- If the multiplicity is one and the tail bound is smaller than `M` times the place value minus `M!`, no such witness exists. This is the existing lemma `false_of_count_one_remainder_too_small`.
- For leading value `7`, a remainder at least as large as the place value cannot occur. Verified by `large_remainder_impossible_of_leading_seven`.
  - Tail length `0` has tail bound `0`, which is smaller than the place value `1`.
  - Tail length at least `4` keeps `t * 720` below `10^t`.
  - Tail lengths `1` and `2` put the prefix window at most `7! = 5040`.
  - The remaining case is tail length `3`, so the number has four digits and lies in `[7000, 7999]`.
  - Multiplicity at least `2` would force the number to be at least `10080`, so the multiplicity is `1` and the remainder is at least `1960`.
  - At most two tail blocks give a remainder at most `1440`.
  - Three one-digit tail blocks with any value at most `5` give a remainder at most `1560`.
  - The only remaining configuration is three blocks of value `6`, whose factorial sum is `7200`. The matching digits would be `7666`, and `7200 ≠ 7666`.
- The residual still has a gap for leading values at least `8`. The smaller claim is `LargeRemainderResidualTight`. It keeps the cases where the tighter packed bound is at least the place value, the forced window difference is at most that bound, and the multiplicity times `(M - 1)!` is smaller than the place value.
- If `LargeRemainderResidualTight` holds, then `LargeRemainderResidual` holds. Verified by `largeRemainderResidual_of_tight`.
- If `LargeRemainderResidualTight` holds, then `LargeRemainderCannotChangeLeadingDigits` holds. Verified by `largeRemainderCannotChangeLeadingDigits_of_residualTight`.
- `LargeRemainderResidualTight` is not proved. `LargeRemainderCannotChangeLeadingDigits`, `LeadingValueBounded`, and `LeadingLargestFinite` are therefore not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Large remainder residual — `Research/ideas/leading-bounds/large-remainder-residual.md`

## Open points

- Prove or refute `LargeRemainderResidualTight`.
- The remaining cases have leading value at least `8`, a tighter packed bound at least as large as the place value, and a forced remainder that does not already exceed that bound.
- `LeadingPartBounded` remains open.
