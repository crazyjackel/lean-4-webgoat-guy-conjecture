# Examination 26: Two-block palindromic leading emptiness

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Prove that palindromic two-block leading-largest members are empty, then develop the three-block case.

## Question

Is the set of palindromic two-block leading-largest members empty?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/25-two-block-palindromic-finite.md`: every two-block palindromic leading-largest member has leading value at most `99`, and those members are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md`: a short-trailing two-block palindromic leading-largest witness has leading value at most `6`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`: there is no two-digit palindromic member.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`
- Searches: local declarations for `two_block_leading_value_le_six_of_short_trailing`, `palindromicMembersOfLength_two_empty`, `two_block_long_trailing_eq_digitReversal`, and `two_block_long_trailing_value_le_four`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Verified: a short-trailing two-block palindromic leading-largest witness has leading value at most `6`, leading block length `1`, and trailing block length `1`, hence digit length `2`.
- Verified: no such short-trailing witness exists, because `palindromicMembersOfLength_two_empty` says there is no two-digit palindromic member.
- Verified: no equal-length two-block witness exists, because equal length is a short-trailing case.
- Verified: a one-digit nonzero value equals its digit reversal.
- Verified: no long-trailing witness has `M ≤ 9`. In that case `T = M` and `n = 2 * M!`. The digits are `M`, then zeros, then `M`, so `2 * (M - 1)! = 10 ^ c.length + 1`. The left side is even and the right side is odd.
- Verified: if `digitReversal M ≤ 4` and `M ≠ 0`, then every digit of `M` after the first is zero, and the first digit equals `digitReversal M`. Equivalently, `M = digitReversal M * 10 ^ k`.
- Verified: no long-trailing witness has `M ≥ 10`. The last digit forces `T ≤ 4`, and `T = digitReversal M`, so `M = T * 10 ^ k` with `k ≥ 1`. The last digit also forces `T! % 10 = T`, so `T` is `1`, `2`, or `4`. The cases `T = 1` and `T = 2` contradict divisibility by `3`. The case `T = 4` gives `M = 4 * 10 ^ k`, so `n % 100 = 24`, while the first two digits `4, 0` force `n % 100 = 4`.
- Verified: `PalindromicTwoBlockLeadingMembers` is empty, and the short-trailing, equal-length, and long-trailing subclasses are empty.
- Verified: the earlier finiteness of `PalindromicTwoBlockLeadingMembers` follows from emptiness.
- Emptiness of this two-block subclass does not prove emptiness or finiteness of all palindromic members, and does not prove finiteness of either full edge class.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, `PalindromicMembersFinite`, `LeadingLargestFinite`, and `TrailingLargestFinite` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Develop the three-block palindromic leading-largest case.
- Decide `PalindromicMembersFinite`.
