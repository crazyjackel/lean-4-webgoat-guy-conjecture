# Examination 16: Palindromic constraints and finite subclasses

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, factorials, lean-formalization, mathlib
- Request: Demonstrate the finiteness of palindromic block factorions.

## Question

Which palindromic members of A182478 are finite from the current bounds, and which end-digit constraints does the palindrome condition give?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md`: palindromic witnesses whose blocks are digit palindromes transfer between the edge classes.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`: both edge classes share the last-digit and last-two-digit residues.
- `Research/ideas/membership-classes/edge-finiteness-link.md`: palindromic edge members are finite if the corresponding full edge class is finite.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/LeadingValue.lean`
- Searches: local declarations for `digitReversal`, `LeadingLargestWithValue`, `TrailingLargestWithValue`, `leading_block_eq_decimalDigits`, and `smallFactorialSum`
- Mathlib: `List.reverse_take`, `List.head?_reverse`, `Nat.digits_def'`, `Nat.lt_factorial_self`, `Nat.lt_base_pow_length_digits`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Defined: `PalindromicMembers` is the set of members with `digitReversal n = n`. `PalindromicMembersFinite` is the claim that this set is finite.
- Verified: a palindromic member is nonzero, and its first digit equals its last digit.
- Verified: the first digit of a palindromic member equals `smallFactorialSum % 10` for any witnessing truncation.
- Verified: when the digit length is at least `2`, the last two digits are the reverse of the first two digits. The last two digits equal `lowFactorialSum % 100`.
- Verified: palindromic members of each fixed digit length form a finite set, because every such number is less than `10 ^ D`.
- Verified: palindromic members of digit length `1` are exactly `1` and `2`.
- Verified: there is no two-digit palindromic member. A one-block witness would require `n! = n` for `n ≥ 10`. A two-block witness would require `2 * a! = 11 * a` for a digit `a` from `1` to `9`.
- Verified: palindromic leading-largest members of each fixed leading value are finite, and palindromic trailing-largest members of each fixed trailing value are finite.
- Verified: a fixed bound on the leading value makes the corresponding palindromic leading-largest members finite. A fixed bound on the trailing value does the same for the palindromic trailing-largest members.
- Verified: single-block palindromic members are finite.
- Verified: for a palindromic leading-largest witness with leading value `M`, the last `digitLength M` digits are the reverse of the digits of `M`.
- Verified: if those last digits form the trailing block, the trailing value equals `digitReversal M`.
- Verified: if the number is a palindrome, the block lengths are symmetric, and every block is a digit palindrome, then the first and last blocks are equal. If the first block is largest, the witness is also trailing-largest.
- Verified: in that symmetric case, the leading value equals the value of the last block of the reversed witness.
- The suffix and symmetry constraints fix the end digits. They do not by themselves bound the leading value or the trailing value.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- Bound the leading value of a palindromic leading-largest witness.
- Bound the trailing value of a palindromic trailing-largest witness.
- Bound the digit length of a palindromic member.
