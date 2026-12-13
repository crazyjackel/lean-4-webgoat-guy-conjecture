# Idea: Trailing-smallest last-digit parity

- Status: inbox
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`

## Statement

A trailing-smallest witness with trailing value at least `2` has every block value at least `2`. Factorials of values at least `2` are even, so the member has even last digit. An odd last digit then forces trailing value `0` or `1` on every trailing-smallest witness.

The same parity applies to a leading-smallest witness with leading value at least `2`, and to a mixed leading-largest trailing-smallest witness whose trailing value is at least `2`.

A trailing-smallest witness with trailing value `4` has every block value at least `4`. Values `0` through `3` are absent, and values at least `5` contribute `0` modulo `10`. The last digit is then `4` times the number of blocks of value `4`, modulo `10`, so that count is determined modulo `5` by the last digit.

This claim is unverified.

## Motivation

Last-digit parity separates the smallest-edge witnesses of value at least `2` from the odd last-digit classes. The count of blocks of value `4` is then constrained when the trailing-smallest value is `4`.

## Next check

Prove the even-last-digit claim from `blockValue_ge_of_trailing_smallest` and the parity of factorials, then check the count of blocks of value `4`.
