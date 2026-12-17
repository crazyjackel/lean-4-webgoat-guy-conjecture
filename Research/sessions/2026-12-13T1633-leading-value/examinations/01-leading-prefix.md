# Examination 01: Leading block prefix and digit length

- Session: 2026-12-13T1633-leading-value
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Try to bound the leading block value of leading-largest A182478 witnesses.

## Question

Which digit and prefix facts can be proved before attempting a bound on the leading value?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-value-bounded.md`: use `n = m * M! + R` and the leading digits of `n`.
- `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`: fixed leading-value slices are finite.
- `Research/sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md`: the coarse digit-length bound is `digitLength n < M! + 2`.

## Evidence

- Sources inspected: `Project/A182478/LeadingLargest.lean`, `Project/A182478/LeadingValue.lean`, Mathlib `Data.Nat.Digits.Defs`, `Data.Nat.Digits.Lemmas`, `Data.Nat.Factorial.Basic`.
- Searches: `digits_ofDigits`, `ofDigits_digits`, `ofDigits_append`, `ofDigits_lt_base_pow_length`, `getLast_digit_ne_zero`, `digits_zero_of_eq_zero`, `factorial_le_pow`, `digits_length_le_iff`, `lt_digits_length_iff`.
- Commands: `just check-file Project/A182478/LeadingValue.lean` succeeded.

## Findings

- A positive member starts with a nonzero digit. Verified by `first_digit_ne_zero`, using `Nat.getLast_digit_ne_zero`.
- The leading block therefore starts with a nonzero digit, and its value cannot be `0`. Verified by `leading_value_ne_zero`. The slice `LeadingLargestWithValue 0` is empty.
- The leading block of a positive member is the canonical decimal representation of its value. Verified by `leading_block_eq_decimalDigits`, using `Nat.digits_ofDigits`.
- If `L` is the digit length of `M` and `D` is the digit length of `n`, then `n / 10^(D - L) = M`, and `M * 10^(D - L) ≤ n < (M + 1) * 10^(D - L)`. Verified by `prefix_window`.
- The leading block contributes `M!`, so the multiplicity is at least `1` and `n ≥ M!`. Verified by `factorial_le_of_leading_value`.
- For `M ≥ 1`, `M! ≤ M^M`, and a leading-largest witness has digit length at most `2 * M^2 + 2`. Verified by `digitLength_le_two_mul_sq`.
- Under that bound, `R ≤ D * (M - 1)!` for `M ≥ 2`, and the multiplicity is at most `D`. Verified by `remainder_le_digitLength_mul` and `maxBlockCount_le_digitLength`.
- If the whole digit string is the leading block, then `n = M = M!`, so `M` is `1` or `2`. Verified by `leading_value_le_two_of_single_block`.

## Literature step map

Not applicable. The prefix argument follows the earlier leading-digit reconstruction, not a published proof.

## Ideas generated

- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`
- Prefix window bound — `Research/ideas/leading-bounds/prefix-window-leading-value.md`

## Open points

- The single-block case is bounded. The remaining case is a witness whose digit length is greater than the digit length of the leading value.
