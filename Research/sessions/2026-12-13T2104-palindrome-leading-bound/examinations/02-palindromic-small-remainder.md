# Examination 02: Palindromic small-remainder leading values

- Session: 2026-12-13T2104-palindrome-leading-bound
- Date: 2026-12-13T21:05:00+00:00
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Use the palindromic suffix to bound the leading value of a palindromic small-remainder witness.

## Question

Which palindromic small-remainder witnesses have a bounded leading value from the suffix constraints?

## Prior notes consulted

- `Research/ideas/leading-bounds/leading-part-bounded.md`: `LeadingPartBounded` is the small-remainder bound, and it is not proved.
- `Research/ideas/membership-classes/palindromic-members-finite.md`: the last `digitLength M` digits of a palindromic leading-largest witness are the reverse of the digits of `M`.
- `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md`: the leading-part input covers every leading-largest witness.

## Evidence

- Sources inspected: `Project/A182478/LeadingValueBound.lean`, `Project/A182478/Palindromic/Trailing.lean`, `Project/A182478/Palindromic/Leading.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LeadingPart.lean`
- Searches: `suffix_value_eq_digitReversal_of_palindromic_leading`, `remainder_zero_leading_value_le_four`, `leading_value_le_two_of_single_block`
- Commands: `just check-file Project/A182478/LeadingValueBound.lean` succeeded; `just check` succeeded

## Findings

- The last digit of a palindromic small-remainder witness equals the first digit of `M`, when the digits of `M` are nonempty. Verified by `palindromic_small_remainder_last_digit`.
- When the tail has the same length as the leading block, the place value is `10 ^ digitLength M`. The prefix window then gives `n < (M + 1) * 10 ^ digitLength M`, and `10 ^ digitLength M ≤ 10 * M`.
- For `M ≥ 8`, `10 * (M + 1) ≤ (M - 1)!`, so `(M + 1) * 10 ^ digitLength M ≤ M!`. A leading-largest witness is at least `M!`, so that configuration is impossible. The leading value is therefore at most `7`. Verified by `palindromic_small_remainder_leading_value_le_seven_of_tail_eq`.
- The suffix identity `n % 10 ^ digitLength M = digitReversal M` is used on that case. The bound itself comes from the prefix window and factorial growth.
- When the tail length equals `digitLength M`, the remainder is below that place value, and `10 ^ digitLength M` divides `M!`, the remainder equals `digitReversal M`. Verified by `palindromic_small_remainder_eq_digitReversal_of_tail_eq`.
- An equal-length witness has leading value at most `2`, by `leading_value_le_two_of_single_block`.
- Remainder zero is already bounded by `4` for every leading-largest witness, by `remainder_zero_leading_value_le_four`.
- `PalindromicLeadingPartBounded` names the palindromic small-remainder bound. It follows from `PalindromicLeadingPartOtherTailBounded`, which covers the remaining tail lengths. Verified by `palindromicLeadingPartBounded_of_other_tail`.
- `leadingPartBounded_of_palindromic_and_nonPalindromic` recovers `LeadingPartBounded` from the palindromic small-remainder bound and `NonPalindromicLeadingPartBounded`. Both inputs remain open, so `LeadingPartBounded` is not claimed.
- The equal-tail bound does not bound a non-palindromic witness, whose low digits are not the reverse of `M`.
- `PalindromicLeadingValueBounded` is not claimed. The other tail lengths, and the large-remainder palindromic witnesses, remain outside the proved bound.
- On the symmetric subclass, a trailing bound already bounds the leading value. That transfer still leaves the non-symmetric palindromic witnesses.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic small-remainder bound — `Research/ideas/leading-bounds/palindrome-leading-value-links.md`

## Open points

- `PalindromicLeadingPartOtherTailBounded` remains open.
- `PalindromicLeadingPartBounded` remains open.
- The palindromic large-remainder half remains open.
