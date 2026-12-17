# Idea: Palindromic search from Bushuev ideas

- Status: active
- Areas: combinatorics, number-theory, factorials, computation
- Origin: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`

## Statement

The Bushuev construction does not directly produce palindromic block factorions. A search for them can still use the prescribed-end idea: choose candidates whose leading digits are `M` and whose trailing digits are the reverse of the digits of `M`, then test whether some block partition has factorial sum equal to the number.

A palindromic Bushuev witness has parameter not ending in `0`. That condition is proved. Emptiness of `BushuevMembers ∩ PalindromicMembers` remains open.

A palindromic Bushuev witness also forces a leading zero run in its parameter factorial. If `n = M! + r` is palindromic and `r < 10^t`, where `t = factorialTrailingZeros M`, then `r ≠ 0`, `r % 10 ≠ 0`, the first `digitLength r` digits are the reverse of the digits of `r`, and the next `t - digitLength r` digits are zero. The same leading digits occur in `M!` when `2 * t ≤ digitLength (M!)`.

For a palindromic Bushuev witness, `r ≤ digitLength n * 99!`, `r < 10^t`, the digit lengths of `M! + r` and `M!` agree, and `2 * t ≤ digitLength (M!)`. The case `digitReversal M = M` is the same leading-zero statement with that extra hypothesis.

`FactorialLeadingZeroRunSublinear` is named and unproved. Under that hypothesis, palindromic Bushuev members are finite, and the subclass whose parameter is itself a digit palindrome is finite. This conditional result does not prove emptiness of the intersection and does not prove the hypothesis.

## Motivation

The palindromic class is one of the remaining candidates after the Bushuev members are excluded. The construction supplies a way to prescribe an ending and to tune a factorial sum. Those ideas can constrain a palindromic search even when the constructed numbers themselves are not palindromes.

## Current status

`bushuevWitness_mod10_eq_parameter` proves that the last digit of a Bushuev witness equals the last digit of its parameter. `palindromic_bushuevWitness_parameter_mod_ne_zero` proves that a palindromic Bushuev witness has parameter not divisible by `10`.

`palindromic_bushuev_leading_zero_run` applies the leading-zero conclusion to a palindromic Bushuev witness. `palindromic_bushuev_leading_zero_run_of_parameter_palindrome` records the same conclusion when `digitReversal M = M`. `palindromic_bushuev_members_finite_of_sublinear` and `palindromic_bushuev_palindromic_parameter_finite_of_sublinear` prove the conditional finiteness statements. `FactorialLeadingZeroRunSublinear` remains unproved.

An exhaustive partition check of decimal palindromes of length `1` through `14` found only `1` and `2`. Among the 53 listed OEIS terms, the only palindromes are `1` and `2`. These checks are computational evidence only.

`PalindromicMembersFinite` is not claimed.

## Next check

A palindromic Bushuev witness in `S(factorial, +, 10)` has parameter not ending in `0`. Decide whether that intersection of placements is empty.
