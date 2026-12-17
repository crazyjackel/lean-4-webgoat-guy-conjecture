# Examination 18: Palindromic leading-value constraints

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, factorials, lean-formalization, mathlib
- Request: Advance palindromic block-factorion finiteness.

## Question

Which leading values remain for palindromic leading-largest members, and which end digits of `M` are fixed by the palindrome and the shared residues?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`: palindromic members of each fixed digit length and each fixed edge value are finite.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/17-palindromic-finiteness-reduction.md`: palindromic edge finiteness follows from a bound on the leading value or the trailing value.
- `Research/ideas/membership-classes/palindromic-members-finite.md`: the next check is a bound on the leading value of a palindromic leading-largest witness.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: local declarations for `PalindromicLeadingLargestMembers`, `leading_block_eq_decimalDigits`, `smallFactorialSum`, and `lowFactorialSum`
- Mathlib: `List.head_take`, `List.reverse_drop`, `Nat.self_mod_pow_eq_ofDigits_take`, `Nat.ofDigits_digits`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Verified: palindromic leading-largest members with leading value at most `9` form a finite set.
- Verified: palindromic trailing-largest members with trailing value at most `9` form a finite set.
- Defined: `PalindromicLeadingLargestAtLeastTen` is the palindromic leading-largest members that have a witness with leading value at least `10`.
- Verified: palindromic leading-largest members are finite if and only if `PalindromicLeadingLargestAtLeastTen` is finite.
- Verified: a palindromic leading-largest witness with leading value at least `10` has digit length at least `2`, and its leading block has length at least `2`.
- Verified: the last digit of a palindromic leading-largest member equals the first digit of its leading value `M`.
- Verified: this first digit of `M` equals `smallFactorialSum % 10`.
- Verified: if `M < 10`, then `M` equals that first digit, so `M = smallFactorialSum % 10`.
- Verified: if `M ≥ 10`, the last two digits of the member are the reverse of the first two digits of `M`.
- Verified: those last two digits, as the residue `n % 100`, equal `lowFactorialSum % 100`.
- Verified: if `M` is itself a digit palindrome, then the last `digitLength M` digits of the member are the digits of `M`, and `n % 10^(digitLength M) = M`.
- Verified: a digit-palindromic leading value does not end in `0`, because its first digit is nonzero and equals its last digit.
- The end-digit constraints fix the first digits of `M`. They do not by themselves bound `M`.
- `PalindromicLeadingValueBounded` remains unproved.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10`.
- Bound the trailing value of a palindromic trailing-largest witness.
