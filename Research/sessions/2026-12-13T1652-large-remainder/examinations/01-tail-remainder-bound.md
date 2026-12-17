# Examination 01: Tail-length remainder bound

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Compare the remainder of a leading-largest witness with the trailing place value.

## Question

Can the remainder be bounded by the tail length, and does that bound stay below the place value in the cases where the tail is short or the leading value is small?

## Prior notes consulted

- `Research/ideas/leading-bounds/large-remainder-impossible.md`: compare the remainder with `10^(D - L)` more carefully than `D * (M - 1)!`.
- `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`: the crude bound `R ≤ D * (M - 1)!` does not force the remainder below the place value.

## Evidence

- Sources inspected: `Project/A182478/LeadingValue.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/LargeRemainder.lean`.
- Searches: `List.length_filter_le`, `Nat.digits_length_le_iff`, `Nat.mul_factorial_pred`, `Nat.le_div_iff_mul_le`.
- Commands: `just check-file Project/A182478/LargeRemainder.lean` succeeded.

## Findings

- The blocks after the leading block occupy the last `digitLength n - digitLength M` digits. Remainder blocks lie in that tail, so there are at most as many remainder blocks as tail digits. Verified by `remainder_blocks_le_tail`.
- For `M ≥ 2`, the remainder is at most the tail length times `(M - 1)!`. Verified by `remainder_le_tail_mul`.
- If that product is smaller than the place value, the remainder is smaller than the place value. Verified by `remainder_lt_place_of_tail_mul_lt`.
- If the number has the same length as its leading block, the tail length is `0`, the place value is `1`, and a remainder at least as large as the place value cannot occur. Verified by `large_remainder_impossible_of_equal_length`.
- If the prefix window lies entirely below `M!`, no leading-value witness exists. Verified by `false_of_factorial_ge_window`.
- For leading values `2` through `4`, `(M - 1)! ≤ 9`, and `t * C < 10^t` whenever `C ≤ 9` and `t ≥ 1`. Those leading values therefore cannot have a remainder at least as large as the place value. Verified by `large_remainder_impossible_of_leading_le_four`.
- For leading value `5`, tail length `1` puts the prefix window below `5!`, and tail length at least `2` keeps `t * 24` below `10^t`. Verified by `large_remainder_impossible_of_leading_five`.
- For leading value `6`, tail lengths `1` and `2` put the prefix window at most `6!`, and tail length at least `3` keeps `t * 120` below `10^t`. Verified by `large_remainder_impossible_of_leading_six`.
- The claim therefore holds for leading values from `2` through `6`. Verified by `large_remainder_impossible_of_leading_le_six`.
- If the remainder reaches the place value, the multiplicity times `(M - 1)!` is strictly smaller than that place value. Verified by `place_gt_count_mul_pred_factorial`.
- If the multiplicity is one and `M * P - M!` already exceeds the tail bound, no such witness exists. Verified by `false_of_count_one_remainder_too_small`.

## Literature step map

Not applicable.

## Ideas generated

- Large remainder impossible — `Research/ideas/leading-bounds/large-remainder-impossible.md`
- Large remainder residual — `Research/ideas/leading-bounds/large-remainder-residual.md`

## Open points

- The cases with leading value at least `7`, where the tail bound can still reach the place value, need the packed remainder comparison.
