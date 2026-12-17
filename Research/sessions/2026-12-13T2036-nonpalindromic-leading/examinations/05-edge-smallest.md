# Examination 05: Leading-smallest and trailing-smallest witnesses

- Session: 2026-12-13T2036-nonpalindromic-leading
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, computation
- Request: Investigate leading-smallest and trailing-smallest witnesses, prove the constraints a minimal edge block imposes, and apply them to members that lead largest and trail smallest. Do not claim finiteness until it is proved.

## Question

A leading-largest witness has a leading block of maximal factorial. A trailing-largest witness has a trailing block of maximal factorial. The matching smallest predicates ask whether the edge block has minimal factorial. Does a smallest edge force enough structure to bound or exclude classes, especially the mixed class of witnesses that lead largest and trail smallest?

## Prior notes consulted

- `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`: each fixed leading-value slice of the leading-largest class is finite, and a bound on the leading value gives finiteness.
- `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md`: remainder zero implies leading value at most `4`.
- `Research/ideas/leading-bounds/leading-largest-finite.md`: the largest-slice argument uses an upper bound from a maximal edge value.
- `Research/ideas/membership-classes/edge-finiteness-link.md`: single-block members belong to both largest-edge classes and equal `1` or `2`.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/LeadingPart.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/EdgeSmallest.lean`.
- Searches: enumeration of block concatenations with digit length at most `6` and block value at most `12`, classified by leading-smallest, trailing-smallest, and mixed witnesses.
- Commands: `just check-file Project/A182478/EdgeSmallest.lean` succeeded. `just check` succeeded: `lake exe mk_all --check` reported no update, and `lake build Project` built `Project.A182478.EdgeSmallest` and `Project`. The file has 716 lines and contains no `sorry` or `axiom`.

## Findings

- `LeadingIsSmallest (b :: rest)` means every later block factorial is at least the leading block factorial. `TrailingIsSmallest` means every earlier block factorial is at least the trailing block factorial. Defined in `Project/A182478/EdgeSmallest.lean`.
- The member sets are `LeadingSmallestMembers`, `TrailingSmallestMembers`, `LeadingSmallestWithValue`, and `TrailingSmallestWithValue`.
- `LeadingLargestTrailingSmallestMembers` is the set of members with one witness that is both leading-largest and trailing-smallest. `LeadingLargestTrailingSmallestFinite` and `LeadingLargestTrailingSmallestValueBounded` name the finiteness claim and the bound on the leading value of such a witness. Neither is claimed.
- `LeadingLargestAndTrailingSmallestMembers` is `LeadingLargestMembers ∩ TrailingSmallestMembers`. A mixed witness puts the member in that intersection, by `leadingLargestTrailingSmallest_subset_intersection`. The converse is not claimed, because the two memberships may come from different witnesses.
- A single-block witness is both largest and smallest. Single-block members belong to the mixed class and equal `1` or `2`. Verified by `leadingIsLargest_singleton_smallest`, `singleBlock_mem_leadingLargestTrailingSmallest`, and `singleBlock_leadingLargestTrailingSmallest_eq_one_or_two`.
- On a two-block witness, `LeadingIsLargest [b, c]` holds exactly when `TrailingIsSmallest [b, c]` holds, because both say `c! ≤ b!`. Likewise, `LeadingIsSmallest [b, c]` holds exactly when `TrailingIsLargest [b, c]` holds. Verified by `leadingIsLargest_iff_trailingIsSmallest_two_block` and `leadingIsSmallest_iff_trailingIsLargest_two_block`. The two-block case of the mixed class is exactly the two-block leading-largest case, by `two_block_mixed_iff_leading_largest`.
- For a smallest value at least `2`, a larger factorial forces a larger value. Verified by `le_of_factorial_ge`.
- If the leading value is at least `2` and the leading block is smallest, every block value is at least the leading value. The same holds for a trailing-smallest block of value at least `2`. Verified by `blockValue_ge_of_leading_smallest` and `blockValue_ge_of_trailing_smallest`.
- A smallest edge of value `S` gives `block count * S! ≤ n`. Verified by `leading_smallest_sum_ge` and `trailing_smallest_sum_ge`. The lower bound itself does not require `S ≥ 2`.
- A leading block of value `0` or `1` is leading-smallest. A trailing block of value `0` or `1` is trailing-smallest. Verified by `leadingIsSmallest_of_value_le_one` and `trailingIsSmallest_of_value_le_one`. Values `0` and `1` both have factorial `1`, the global minimum.
- If the leading value is at least `2`, a leading-smallest witness has every block value at least `2`, so no block has value `0` or `1`. Verified by `blockValue_ge_two_of_leading_smallest` and `blockValue_ne_zero_or_one_of_leading_smallest`.
- Fixed smallest-value slices are not finite by the largest-slice argument. That argument uses the upper bound `n ≤ digitLength n * M!` from a maximal edge value. A minimal edge value gives a lower bound, and the other blocks may be larger. `leadingLargestWithValue_finite` is not reused for a smallest slice. Finiteness of `LeadingSmallestMembers` and `TrailingSmallestMembers` is not claimed.
- For a mixed witness whose leading value `M` is at least `2` and whose trailing value `T` is at least `2`, every block value lies between `T` and `M`. In particular `T ≤ M`. Verified by `mixed_blockValue_bounds` and `mixed_trailing_value_le_leading`.
- If the trailing value equals the leading value and that value is at least `2`, every block has that value, so the remainder sum is zero. Then `remainder_zero_leading_value_le_four` gives leading value at most `4`. Verified by `remainderSum_eq_zero_of_forall_eq` and `mixed_equal_value_leading_le_four`.
- If every block value is at least `5 * d`, then `10 ^ d` divides the truncation sum. A trailing-smallest witness of trailing value at least `2` therefore has `10 ^ d` dividing `n` whenever `5 * d` is at most the trailing value. The same holds for a leading-smallest witness of leading value at least `2`. Verified by `ten_pow_dvd_truncationSum`, `ten_pow_dvd_of_trailing_smallest`, and `ten_pow_dvd_of_leading_smallest`.
- If `10 ^ d` divides `n` and the trailing block has length at most `d`, the trailing block lies in the trailing zeros of `n`, so its value is `0`. Verified by `trailing_block_zero_of_short`.
- If the trailing block is longer than `d`, its last `d` digits are zero, so `10 ^ d` divides the trailing value. Verified by `trailing_block_dvd_of_long`.
- A trailing-smallest witness has trailing value at most `4`. For trailing value `T ≥ 5`, take `d = T / 5`. The short trailing block would have value `0`. The long trailing block is divisible by `10 ^ d`. For `T ≥ 15`, `lt_ten_pow_div_five` gives `T < 10 ^ d`, so the trailing value would be `0`. For `5 ≤ T ≤ 9`, `d = 1` and `T < 10`. For `10 ≤ T ≤ 14`, `d = 2` and `T < 100`. Each case contradicts a trailing value at least `5`. Verified by `trailing_smallest_value_lt_five`.
- A mixed witness therefore has trailing value at most `4`. Verified by `mixed_trailing_value_le_four`. This bounds the trailing value. It does not bound the leading value, and it does not prove `LeadingLargestTrailingSmallestFinite`.
- Each mixed slice of fixed leading value is finite, because it is a subset of `LeadingLargestWithValue M`. Verified by `leadingLargestTrailingSmallestWithValue_subset` and `leadingLargestTrailingSmallestWithValue_finite`.
- If `LeadingLargestTrailingSmallestValueBounded` holds, the mixed class is a finite union of those slices. Verified by `leadingLargestTrailingSmallestFinite_of_valueBounded`. The value bound itself is not claimed.
- For a leading-smallest witness with leading value `S ≥ 5`, `10 ^ (S / 5)` divides `n`. Verified by `leading_smallest_dvd_of_five_le`. The leading block is the prefix, so this divisibility falls on the trailing digits of `n` and does not bound the leading-smallest value. That bound remains open.
- A bounded search of members with digit length at most `6` and block values at most `12` found members `1`, `2`, `145`, and `40585`. Among the witnesses enumerated there, mixed witnesses occurred only for `1` and `2`. Leading-smallest witnesses occurred for `1`, `2`, and `145`. Trailing-smallest witnesses occurred only for `1` and `2`. `145` was leading-smallest and trailing-largest under the recorded witnesses. `40585` had neither smallest-edge witness in that search. This is computational evidence only. It does not prove finiteness. The search enumerates concatenations in that range and does not classify larger OEIS terms.

## Literature step map

Not applicable.

## Ideas generated

- Leading-smallest members — `Research/ideas/local-constraints/leading-smallest-members.md`
- Trailing-smallest members — `Research/ideas/local-constraints/trailing-smallest-members.md`
- Leading-largest trailing-smallest class — `Research/ideas/local-constraints/leading-largest-trailing-smallest.md`

## Open points

- Bound the leading value of a leading-largest trailing-smallest witness, then apply `leadingLargestTrailingSmallestFinite_of_valueBounded`.
- Decide whether `LeadingSmallestMembers` or `TrailingSmallestMembers` is finite. A fixed smallest-value slice is not finite by the largest-slice argument.
- The trailing-zero divisibility of a leading-smallest witness with leading value at least `5` does not yet bound that leading value.
- The intersection `LeadingLargestMembers ∩ TrailingSmallestMembers` may be larger than the mixed class, because the two memberships may come from different witnesses.
- `LeadingLargestTrailingSmallestFinite` and `LeadingLargestTrailingSmallestValueBounded` remain unclaimed.
