# Examination 01: Leading-largest finiteness reduction

- Session: 2026-12-13T1615-leading-largest
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Prove `LeadingLargestFinite` or split it into smaller conjectures.

## Question

Can the current A182478 lemmas prove that only finitely many members have a witnessing truncation whose leading block has maximal factorial? If not, which part of the argument is available now?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-largest-finite.md`: the class is finite if factorial growth and leading-digit constraints control the witnesses.
- `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`: `LeadingLargestFinite` was stated as a named `Prop`.
- `Research/areas/factorials/notes.md`: factorial gaps grow, and only finitely many multiples of a fixed factorial lie below a fixed bound.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/LeadingLargest.lean`, Mathlib `Data.Nat.Digits.Lemmas`, `Data.Nat.Factorial.Basic`, `Data.Set.Finite.Basic`, `Data.Set.Finite.Lattice`.
- Searches: local Mathlib names `length_digits`, `lt_digits_length_iff`, `lt_base_pow_length_digits`, `factorial_lt`, `factorial_eq_one`, `finite_le_nat`, `Finite.biUnion`, `Nat.add_mul_div_left`, `Nat.mul_div_mul_right`.
- Commands: `just check-file Project/A182478/LeadingLargest.lean` succeeded; `just mk-all` updated `Project.lean`; `just check` succeeded.

## Findings

- A truncation has at most as many blocks as `n` has decimal digits, because every block is nonempty. Verified by `blocks_length_le_digits`.
- If every block factorial is at most `M!`, the truncation sum is at most the block count times `M!`, hence at most `D * M!`. Verified by `leading_sum_le` for a leading-largest witness with leading value `M`.
- If `n > 0`, then `10^(D-1) ≤ n`. Verified by `pow_digitLength_le`, using `Nat.lt_digits_length_iff`.
- For `M ≥ 2`, factorial comparison is value comparison. A leading-largest witness with leading value `M` therefore has every block value at most `M`. Verified by `blockValue_le_of_leading_largest`.
- If the leading value is `1`, every block factorial is at most `1`, so every block value is `0` or `1`. Verified by `blockValue_le_one_of_leading_one`.
- For each fixed `M`, the slice `LeadingLargestWithValue M` is finite. The proof uses an explicit bound `digitBound C = C + 2`: every `D ≥ C + 2` satisfies `D * C < 10^(D-1)`. A slice member with digit length at least that bound would satisfy `10^(D-1) ≤ n ≤ D * M! < 10^(D-1)`. Hence the digit length is bounded, and `n < 10^D` bounds the member. Verified by `exists_digit_bound` and `leadingLargestWithValue_finite`.
- `LeadingLargestMembers` is the union of the slices `LeadingLargestWithValue M`. If some `B` bounds every leading value that occurs, the union is a finite union of finite slices. Verified by `leadingLargestFinite_of_leadingValueBounded`.
- `LeadingLargestFinite` itself is not proved. The remaining gap is `LeadingValueBounded`.

## Literature step map

The ChatGPT block-factorion notes supply the reconstruction identity and the weaker dominance bound. The formalization follows that split:

1. Write the block values and let `M` be the leading value, which is maximal among block values when `M ≥ 2`.
2. Let `m` be the number of blocks with value `M`, and let `R` be the sum of the remaining factorials.
3. Then `n = m * M! + R`. Verified by `truncationSum_eq_count_add_remainder`.
4. The notes also record `0 ≤ R ≤ (k - m) * (M - 1)!` and `m ≤ n / M! ≤ m + (k - m) / M`. These are proved in examination 02.
5. The notes warn that `k` can grow with `M`, so dominance of `M!` over one smaller factorial does not control the sum of the remaining terms. That warning is kept: the unfinished dominance sketch is not treated as a proof of bounded leading values.

## Ideas generated

- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`
- Large remainder impossible — `Research/ideas/leading-bounds/large-remainder-impossible.md`

## Open points

- Prove or refute `LeadingValueBounded`.
- The leading-digit constraint is available as a reconstruction identity, but it has not yet been shown to bound `M`.
