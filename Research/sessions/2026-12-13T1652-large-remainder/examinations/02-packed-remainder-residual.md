# Examination 02: Packed remainder bound and residual comparison

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, computation
- Request: Use multiplicity, the prefix window, and digit packing on the remaining large-remainder cases.

## Question

After the tail-length bound, does digit packing force the remainder below the place value, or does a smaller comparison remain?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md`: the tail-length bound and the leading values `2` through `6`.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`.
- Searches: `Nat.ofDigits_lt_base_pow_length`, `Nat.digits_length_le_iff`, `Nat.le_div_iff_mul_le`.
- Commands: `just check-file Project/A182478/LargeRemainder.lean` and `just check` succeeded.
- A bounded search of feasible prefix windows found the leading-largest witness `2` for leading value `2`, and no witnesses for leading values `3` through `10`. This is computational evidence only.

## Findings

- A block whose digits are below `10` has length at least the digit length of its value, when that value is used only through the digit-length comparison from `value < 10^length`. Verified by `block_length_ge_digitLength`.
- Blocks of value `M - 1` each occupy at least `digitLength (M - 1)` digits, so their number is at most the tail length divided by that digit length. Verified by `pred_count_le_div`.
- For `M ≥ 3`, the remainder is at most `(t / digitLength (M - 1)) * (M - 1)! + t * (M - 2)!`. Verified by `remainder_le_packed`.
- If that packed bound is smaller than the place value, a remainder at least as large as the place value cannot occur. Verified by `large_remainder_impossible_of_packed_lt`.
- The packed bound does not by itself settle every remaining case. A remainder can still sit below the packed bound and at least as large as the place value.
- The remaining comparison is `LargeRemainderResidual`. It keeps the cases with leading value at least `7`, where the tail bound is at least the place value, `M!` is smaller than `(M + 1)` times the place value, and the packed bound is at least the place value.
- If `LargeRemainderResidual` holds, then `LargeRemainderCannotChangeLeadingDigits` holds. Verified by `largeRemainderCannotChangeLeadingDigits_of_residual`.
- `LargeRemainderCannotChangeLeadingDigits` is not proved. `LeadingValueBounded` and `LeadingLargestFinite` are therefore not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Large remainder residual — `Research/ideas/leading-bounds/large-remainder-residual.md`

## Open points

- Prove or refute `LargeRemainderResidual`.
- The residual comparison still has to use the actual digits, because the packed bound can exceed the place value while a matching witness may still fail to exist.
- `LeadingPartBounded` remains open.
