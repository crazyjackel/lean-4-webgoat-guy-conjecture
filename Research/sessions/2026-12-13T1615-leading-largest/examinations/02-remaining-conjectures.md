# Examination 02: Remaining leading-largest conjectures

- Session: 2026-12-13T1615-leading-largest
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Split the unproved part of `LeadingLargestFinite` into smaller named conjectures, and prove the elementary pieces.

## Question

Which of the remainder, dominance, digit-length, and leading-digit claims can be proved from the current definitions, and which statements remain open?

## Prior notes consulted

- `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`: fixed leading-value slices are finite, and bounded leading values imply `LeadingLargestFinite`.

## Evidence

- Sources inspected: `Project/A182478/LeadingLargest.lean`.
- Searches: list filter lengths, `Nat.le_div_iff_mul_le`, `Nat.add_mul_div_left`, `Nat.mul_factorial_pred`.
- Commands: `just check-file Project/A182478/LeadingLargest.lean` and `just check` both succeeded after the new declarations were added.

## Findings

- `RemainderBound` is proved by `remainderBound`. For a leading-largest witness with leading value `M ≥ 2`, every block value is at most `M`. A block whose value is not `M` therefore has value at most `M - 1`, so its factorial is at most `(M - 1)!`. The remainder is at most `(k - m) * (M - 1)!`.
- `WeakDominance` is proved by `weakDominance`. From `n = m * M! + R` one gets `m ≤ n / M!`. The remainder bound and `M! = M * (M - 1)!` give `R / M! ≤ (k - m) / M`, hence `n / M! ≤ m + (k - m) / M`.
- `DigitLengthBound` is proved by `digitLengthBound`. Every member of `LeadingLargestWithValue M` has digit length strictly less than `M! + 2`.
- `LeadingDigitsMatchMultiple` is proved by `leadingDigitsMatchMultiple`. The leading digits of `n` are the leading block, and `n` equals the number of maximal blocks times `M!`, plus the remainder.
- `LeadingValueBounded` remains open. It says that some `B` bounds the leading block value of every leading-largest witness.
- `LargeRemainderImpossible` remains open. It is stated as the claim that the proved reconstruction, remainder, dominance, and digit-length bounds imply `LeadingValueBounded`. The intended mathematical content is that a remainder large enough to move the leading digits cannot be supplied by the smaller factorials once `k ≤ D` and `D` is bounded in terms of `M`.
- The argument that the leading digits of `n` must match a multiple of `M!` is not yet a bound on `M`. The number of blocks can grow with `M`, and the remainder can change the leading digits. One smaller factorial being smaller than `M!` does not control the sum of the remaining terms.
- The cases `M = 1` stay separate from the remainder bound, because other factorials at most `1` only force other block values to be `0` or `1`. Fixed-value finiteness still applies to `M = 1` and `M = 0`.

## Literature step map

1. Reconstruct `n = m * M! + R` — ChatGPT block-factorion notes, formalized as `truncationSum_eq_count_add_remainder`.
2. Bound the remainder by `(k - m) * (M - 1)!` — same notes, formalized as `remainderBound`.
3. Deduce the weaker dominance inequalities — same notes, formalized as `weakDominance`.
4. Use `k ≤ D` and `n ≤ D * M!` to control digit length for each fixed `M` — same notes, formalized as `digitLengthBound`. The notes mention Stirling for `D = M log10(M) + O(M)`. That estimate was not needed for the fixed-value finiteness proof, which uses the elementary comparison of `D * M!` with `10^(D-1)`.
5. The pasted notes end at “This has an important consequence:” and do not supply the later leading-digit argument. The leading-digit step is therefore recorded as an open route, not as a completed proof.

## Ideas generated

- Leading value bounded — `Research/ideas/leading-bounds/leading-value-bounded.md`
- Large remainder impossible — `Research/ideas/leading-bounds/large-remainder-impossible.md`

## Open points

- Show that a remainder large enough to change the leading digits of `m * M! + R` cannot occur for large leading values.
- Decide whether the finitely many slices with leading value `1`, and any slice with leading value `0`, need a separate bound argument once large leading values are excluded.
- `LeadingLargestFinite` should be claimed only after `LeadingValueBounded` is proved.
