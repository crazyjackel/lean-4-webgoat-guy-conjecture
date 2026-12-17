# Examination 14: Reversal transfer between the edge classes

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, lean-formalization, mathlib
- Request: Link leading-largest and trailing-largest finiteness.

## Question

Which transfer between leading-largest and trailing-largest witnesses follows from reversing the blocks or the digits?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`: an infinite sequence puts infinitely many members in one of the remaining classes. That split allows one edge class to be finite while the other is infinite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`: each fixed trailing-value slice is finite, and a single-block trailing value is at most `2`.
- `Research/ideas/leading-bounds/leading-largest-finite.md` and `Research/ideas/trailing-bounds/trailing-largest-finite.md`: both classes are reduced to a bound on the corresponding block value.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/EdgeLink.lean`
- Searches: local declarations for `LeadingIsLargest`, `TrailingIsLargest`, `trailingIsLargest_iff`, `trailing_value_le_two_of_single_block`, and `member_mod10_eq_smallFactorialSum`
- Mathlib: `Nat.digits_ofDigits`, `Nat.digits_def'`, `Nat.ofDigits_append_zero`, `Nat.ofDigits_lt_base_pow_length`, `List.dropLast_append_getLast`, `List.map_reverse`
- Commands: `just check-file Project/A182478/EdgeLink.lean` succeeded; `just check` succeeded

## Findings

- Defined: `blockOrderReverse` reverses the order of the blocks. `digitReversedBlocks` reverses the digits inside each block and reverses the block order. `digitReversal n` is the number written by the reversed decimal digits of `n`.
- Verified: `truncationSum_blockOrderReverse` shows that reversing the block order preserves the factorial sum.
- Verified: `leadingIsLargest_reverse` and `trailingIsLargest_reverse` show that reversing the block order swaps `LeadingIsLargest` with `TrailingIsLargest`.
- Verified: `flatten_digitReversedBlocks` shows that the digit-reversed blocks flatten to the reversed digit string.
- Verified: if `n` is nonzero and `n % 10 ≠ 0`, then `digitReversedBlocks_truncation` shows that the digit-reversed blocks are a truncation of `digitReversal n`.
- Verified: if `n` is nonzero and `n % 10 = 0`, then `digitReversal n ≠ n`, because the reversed value is smaller than `10^(digitLength n - 1)`.
- Verified: `trailing_of_blockOrderReverse` and `leading_of_blockOrderReverse` transfer a witness when the reversed block order keeps the same digits.
- Verified: if `digitReversal n = n` and every block of a leading-largest witness is a digit palindrome, then `trailing_of_palindromic_leading` places `n` in `TrailingLargestMembers`. The converse is `leading_of_palindromic_trailing`.
- Digit reversal of a block changes the block value unless the block is a digit palindrome. An infinite leading-largest family therefore need not produce an infinite trailing-largest family.
- Verified: `PalindromicLeadingLargestMembers` is finite if `LeadingLargestFinite` holds, and `PalindromicTrailingLargestMembers` is finite if `TrailingLargestFinite` holds.
- Verified: `PalindromicBlockEdgeMembers` is finite if either full edge class is finite, because those members belong to both classes.
- Verified: `SingleBlockMembers` belong to both edge classes. Each such member equals `1` or `2`, so the set is finite.
- The general claim that a palindromic member has a leading-largest witness exactly when it has a trailing-largest witness is named `PalindromicEdgeTransfer`. It follows if every palindromic edge witness can be chosen with digit-palindromic blocks.

## Literature step map

Not applicable.

## Ideas generated

- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`

## Open points

- Decide `PalindromicEdgeTransfer` for palindromic witnesses whose blocks are not digit palindromes.
- `LeadingLargestFinite` and `TrailingLargestFinite` remain unproved.
