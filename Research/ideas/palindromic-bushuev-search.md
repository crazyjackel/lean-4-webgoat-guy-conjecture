# Idea: Palindromic search from Bushuev ideas

- Status: active
- Areas: combinatorics, number-theory, factorials, computation
- Origin: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`

## Statement

The Bushuev construction does not directly produce palindromic block factorions. A search for them can still use the prescribed-end idea: choose candidates whose leading digits are `M` and whose trailing digits are the reverse of the digits of `M`, then test whether some block partition has factorial sum equal to the number.

A palindromic Bushuev witness has parameter not ending in `0`. That condition is proved. Emptiness of `BushuevMembers ∩ PalindromicMembers` remains open.

## Motivation

The palindromic class is one of the remaining candidates after the Bushuev members are excluded. The construction supplies a way to prescribe an ending and to tune a factorial sum. Those ideas can constrain a palindromic search even when the constructed numbers themselves are not palindromes.

## Current status

`bushuevWitness_mod10_eq_parameter` proves that the last digit of a Bushuev witness equals the last digit of its parameter. `palindromic_bushuevWitness_parameter_mod_ne_zero` proves that a palindromic Bushuev witness has parameter not divisible by `10`.

An exhaustive partition check of decimal palindromes of length `1` through `14` found only `1` and `2`. Among the 53 listed OEIS terms, the only palindromes are `1` and `2`. These checks are computational evidence only.

`PalindromicMembersFinite` is not claimed.

## Next check

Search palindromic candidates with prescribed reversed ends, and decide whether the Bushuev-palindromic intersection is empty. Do not treat a bounded search as a proof of finiteness or emptiness.
