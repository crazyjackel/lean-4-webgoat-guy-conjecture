# Examination 07: Middle-band hunt

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Narrow `LargeRemainderMiddleBand` with comparisons that hold for every leading value at least `8`.

## Question

Do the tail-length lower bound, the multiplicity bounds, and the remainder interval close the middle band, or does a smaller uniform claim remain?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`: the middle-band claim and the tail cutoffs.
- `Research/ideas/leading-bounds/large-remainder-middle-band.md`: the remaining comparison in the middle tail band.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingValue.lean`.
- Searches: `digitLength_mono`, `Nat.le_div_iff_mul_le`, `Nat.le_sub_one_of_lt`, `max_le`.
- Commands: `just check-file Project/A182478/LargeRemainder.lean` and `just check` succeeded.

## Findings

- For `M ≥ 1`, `M ≤ M!`. Verified by `le_factorial_self`.
- A leading-value witness is at least `M!`, so its digit length is at least the digit length of `M!`. Verified by `digitLength_ge_factorial_of_leading_value`.
- The tail length of such a witness is at least the digit length of `M!` minus the digit length of `M`. Verified by `tail_length_ge_factorial_digits`.
- A large remainder bounds the multiplicity by the place value divided by `(M - 1)!`. Verified by `count_le_place_div_pred_factorial`.
- The multiplicity times `M!` is smaller than `(M + 1)` times the place value. Verified by `count_mul_factorial_lt_window`.
- The multiplicity is at most `((M + 1) * place - 1) / M!`. Verified by `count_le_window_div_factorial`.
- The multiplicity is at most the digit length. This is the existing lemma `maxBlockCount_le_digitLength`.
- Multiplicity at least `2` can occur with a large remainder only when the place value is larger than twice `(M - 1)!`. Verified by `place_gt_two_pred_factorial_of_count_ge_two`.
- If no block has value `M - 1`, the remainder is at most the number of smaller remainder blocks times `(M - 2)!`. Verified by `remainder_le_lower_of_no_pred`.
- If the tail length times `(M - 2)!` is smaller than the place value, a large remainder needs at least one block of value `M - 1`. Verified by `exists_pred_block_of_large_remainder`.
- The remainder lies between the place value and the tighter packed bound, and also above the forced window difference. Verified by `remainder_mem_middle_interval`.
- If the larger of those two lower bounds exceeds the tighter packed bound, no such witness exists. Verified by `false_of_middle_interval_empty`.
- These comparisons do not exclude every middle-band witness. The remaining claim is `LargeRemainderMiddleBandTight`, which quantifies over every leading value at least `8` and records the new bounds.
- If `LargeRemainderMiddleBandTight` holds, then `LargeRemainderMiddleBand` holds. Verified by `largeRemainderMiddleBand_of_tight`.
- If `LargeRemainderMiddleBandTight` holds, then `LargeRemainderResidualTight` holds. Verified by `largeRemainderResidualTight_of_middleBandTight`.
- If `LargeRemainderMiddleBandTight` holds, then `LargeRemainderCannotChangeLeadingDigits` holds. Verified by `largeRemainderCannotChangeLeadingDigits_of_middleBandTight`.
- `LargeRemainderMiddleBandTight` is not proved. Leading value `8` was not treated as a separate finished case.
- `LeadingValueBounded` and `LeadingLargestFinite` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Large remainder middle band — `Research/ideas/leading-bounds/large-remainder-middle-band.md`
- Large remainder middle-band tight — `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`

## Open points

- Prove or refute `LargeRemainderMiddleBandTight`.
- The remaining witnesses have tail length at least the digit length of `M!` minus the digit length of `M`, a bounded multiplicity, and a remainder interval whose lower end does not exceed the tighter packed bound.
- When the smaller factorials cannot reach the place value, a remaining witness has a block of value `M - 1`.
