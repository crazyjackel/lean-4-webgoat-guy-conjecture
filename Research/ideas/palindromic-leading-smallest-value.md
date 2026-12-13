# Idea: Palindromic leading-smallest value at most 4

- Status: inbox
- Areas: combinatorics, number-theory, factorials
- Origin: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`

## Statement

A leading-smallest witness with leading value at least `5` has every block value at least `5`, so the member ends in `0`. A palindrome does not end in `0`. A palindromic leading-smallest witness therefore has leading value at most `4`.

A palindromic mixed witness with trailing value at least `2` has even last digit, and that last digit equals the first digit. A palindromic leading-smallest witness with leading value at least `2` likewise has even last digit and even first digit.

A palindromic witness that is leading-smallest and trailing-largest, with leading-smallest value at least `5`, would also end in `0`. Such a palindromic witness therefore has leading-smallest value at most `4`.

This claim is unverified. It does not prove finiteness of the palindromic leading-smallest members.

## Motivation

The last-digit obstruction from a smallest edge of value at least `5` meets the fact that a palindrome does not end in `0`.

## Next check

Prove the palindromic leading-smallest bound from `blockValue_ge_of_leading_smallest`, `last_digit_zero_of_forall_blockValue_ge_five`, and `palindromic_lastDigitClass_zero_empty`.
