# Examination 21: Trailing constraints on a palindromic leading value

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, number-theory, factorials, lean-formalization, mathlib
- Request: Use trailing modular constraints and trailing-length constraints from the leading side to test an upper bound on palindromic leading values at least `10`.

## Question

Do the trailing length bounds and the trailing modular constraints give a uniform upper bound on the leading value `M` of a palindromic leading-largest witness with `M ≥ 10`?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/20-palindromic-value-bound-link.md`: the palindromic leading and trailing value bounds transfer on the symmetric subclass.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md`: the last digit equals the first digit of `M`, and the last two digits reverse the first two digits of `M` when `M ≥ 10`.
- `Research/sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md`: a leading-largest witness with leading value `M ≥ 1` has digit length at most `2 * M^2 + 2`.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/LeadingValue.lean`
- Searches: local declarations for `digitLength_le_two_mul_sq`, `trailing_block_length_ge_digitLength_of_truncation`, `trailing_value_eq_mod`, and `trailing_mod_pow_eq`
- Mathlib: `Nat.self_mod_pow_eq_ofDigits_take`, `Nat.ofDigits_lt_base_pow_length`, `Nat.mod_le`, `Nat.mod_eq_of_lt`, `List.reverse_drop`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check` succeeded

## Findings

- Verified: a trailing block of nonzero value has length at least the digit length of that value, for a palindromic trailing-largest witness.
- Verified: the trailing block length is at most `digitLength n`.
- Verified: a palindromic leading-largest witness with leading value `M ≥ 1` has trailing block length at most `2 * M^2 + 2`.
- Verified: if the leading block is the whole digit string, then `M ≤ 2`.
- Verified: if `digitLength M = digitLength n`, then the leading block is the whole digit string, so `M ≤ 2`.
- Verified: a single-block palindromic leading-largest witness has `M ≤ 2`.
- Verified: if a palindromic member has a leading-largest witness of value `M` and a trailing-largest witness of value `T`, then `T % 10` equals the first digit of `M`.
- Verified: the last `digitLength M` digits of a palindromic leading-largest member are the reverse of the digits of `M`, and the value of those digits is `digitReversal M`.
- Verified: if the trailing block length is at least `digitLength M`, then `T % 10^(digitLength M)` equals that suffix value, and that residue equals `digitReversal M`.
- Verified: `T ≥ digitReversal M` in that case.
- Verified: if `M` is a digit palindrome and the trailing block length is at least `digitLength M`, then `T ≥ M`.
- Verified: if the trailing block length equals `digitLength M`, then the trailing value equals `digitReversal M`.
- Verified: a symmetric digit-palindromic leading witness has leading value equal to `digitReversal M`.
- Named and proved: `PalindromicTrailingRelatesToLeading` records that these constraints relate `T` to `digitReversal M`.
- These constraints do not bound `M`. `digitReversal M` can stay small while `M` grows by trailing zeros, and the surviving factorial sum can grow with the number of blocks.
- The length bound `2 * M^2 + 2` grows with `M`, so it does not give a uniform upper bound on `M`.
- The modular reconstruction determines a residue of `T`. It does not bound `M`.
- No uniform upper bound on palindromic leading values at least `10` follows from these constraints.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite` remain unproved.
- Finiteness of the palindromic subclass does not imply finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of a palindromic leading-largest witness with `M ≥ 10`.
- Decide `PalindromicMembersFinite`.
- Decide `PalindromicValueBoundsEquivalent`.
