# Examination 04: Leading-part bound

- Session: 2026-12-13T2036-nonpalindromic-leading
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, computation
- Request: Prove or refute `LeadingPartBounded` by splitting the small-remainder cases and comparing the leading part of `m * M!` with a large leading value.

## Question

When a leading-largest witness has remainder below the place value, is the leading value bounded? In that case the leading value equals the leading part of `m * M!` or one more, where `m` is the multiplicity of the leading value.

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-part-bounded.md`: the claim reduces to a bound on `(m * M!) / leadingPlace n M`.
- `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`: the leading value equals that leading part or one more.
- `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md`: `LeadingPartBounded` is one of the two inputs for `LeadingValueBounded`.
- `Research/ideas/membership-classes/nonpalindromic-leading-largest-finite.md`: `LeadingPartBounded` implies `NonPalindromicLeadingPartBounded`.

## Evidence

- Sources inspected: `Project/A182478/LeadingValue.lean`, `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingPart.lean`, `Project/A182478/NonPalindromicLeading.lean`, `Project/A182478/TrailingLargest.lean`.
- Searches: exhaustive enumeration of leading-largest block sequences for leading values `1` through `10`, restricted to the digit-length bound coming from `n ≤ digitLength bound * M!`. A separate numerical search looked for multiplicities at most the digit-length bound for which `(m * M!) / 10^t` equals `M` or `M - 1`.
- Commands: `just check-file Project/A182478/LeadingPart.lean` succeeded. `just check` succeeded: `lake exe mk_all --check` reported no update, and `lake build Project` built `Project.A182478.LeadingPart` and `Project`.

## Findings

- `LeadingPartBounded` is not proved and is not claimed.
- When the remainder is below the place value, the leading part of `m * M!` is `M` or `M - 1`. Verified by `leading_part_eq_self_or_pred`.
- If that leading part equals `M`, then `M * P ≤ m * M!` and `m * M! < (M + 1) * P`, where `P = leadingPlace n M`. Verified by `leading_part_eq_self_interval` and `leading_part_cases_of_small_remainder`.
- If that leading part equals `M - 1`, then `(M - 1) * P ≤ m * M!` and `m * M! < M * P`. Verified by `leading_part_eq_pred_interval` and `leading_part_cases_of_small_remainder`.
- Remainder zero forces the leading part to equal `M`, and forces every block to have the leading value. Verified by `leading_part_eq_self_of_remainder_zero` and `forall_blockValue_eq_of_remainder_zero`.
- Leading value `0` is impossible. Leading value `1` is at most `1`. An equal-length witness has leading value at most `2`. Verified by `leading_value_ne_zero_of_small_remainder`, `leading_value_le_one_of_eq_one`, and `leading_value_le_two_of_equal_length`.
- The multiplicity is at least `1`, and it is either `1` or at least `2`. Verified by `maxBlockCount_pos` and `maxBlockCount_eq_one_or_ge_two`.
- For leading value at least `2`, a remainder block has value at most `M - 1`, and the remainder is at most the number of remainder blocks times `(M - 1)!`. Verified by `remainder_block_value_le_pred` and `remainderSum_le_remainder_blocks`.
- A positive remainder comes from some block whose value differs from `M`. Verified by `exists_remainder_block_of_remainder_pos`.
- If the leading part equals `M - 1`, the remainder is at least the gap from `m * M!` up to `M` times the place value. Verified by `remainder_ge_gap_of_leading_part_pred`.
- If the place value divides `m * M!` and the leading value is at least `4`, a remainder below the place value is impossible. The leading part `M - 1` would contradict the prefix window, and the leading part `M` would make `m * (M - 1)!` equal to a power of `10`, which cannot be divisible by `3`. Verified by `remainder_zero_impossible_of_place_dvd`.
- If the leading value is at least `5` and the tail length is at most `M / 5`, the place value divides `M!`, hence divides `m * M!`, so the same obstruction applies. Verified by `small_remainder_impossible_of_short_tail`.
- Remainder zero implies leading value at most `4`. For leading value at least `5`, `10^(M / 5)` divides `M!` and hence divides the number. The last block then has value `M` and either lies in the trailing zeros or is divisible by that power of `10`, which is impossible for leading value at least `5`. Verified by `remainder_zero_leading_value_le_four`.
- A longer witness has place value at least `10`. Verified by `leadingPlace_ge_ten_of_longer`.
- The remaining small-remainder case is a positive remainder with leading value at least `5` and tail length greater than `M / 5`. That case is named `LeadingPartPositiveRemainderBounded`. A bound in that case implies `LeadingPartBounded`, with bound the maximum of `4` and the positive-remainder bound. Verified by `leadingPartBounded_of_positiveRemainder`.
- The quotient intervals can hold numerically for many leading values up to `60` when the multiplicity is allowed up to the quadratic digit-length bound. Those numerical hits are not witnesses. No unbounded counterexample family was found.
- An exhaustive search of leading-largest block sequences for leading values `1` through `10` found small-remainder witnesses only for `1` and `2`, namely the single-block members `1` and `2`. This is computational evidence only. It does not prove or refute `LeadingPartBounded`.
- If a bound on the leading part of `m * M!` is available, `leadingPartBounded_of_leading_part_quotient` gives `LeadingPartBounded`. The existing handoff lemmas then give `NonPalindromicLeadingPartBounded`, and, together with the corresponding large-remainder hypotheses, `LeadingValueBounded`, `LeadingLargestFinite`, and `PrefixWindowBoundsLeadingValue`. Those conclusions remain conditional.
- `LeadingPartPositiveRemainderBounded` implies `NonPalindromicLeadingPartBounded`, and the same conditional leading-value conclusions. Verified by the handoff lemmas in `Project/A182478/LeadingPart.lean`.

## Literature step map

Not applicable.

## Ideas generated

- Leading part bounded — `Research/ideas/leading-bounds/leading-part-bounded.md`
- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`

## Open points

- Prove or refute `LeadingPartPositiveRemainderBounded`.
- The positive-remainder case with leading value at least `5` and tail length greater than `M / 5` is the remaining comparison.
- `LeadingPartBounded` remains open, so every recorded route from the prefix window to `LeadingValueBounded` still needs that bound.
- The large-remainder half stays outside this examination.
