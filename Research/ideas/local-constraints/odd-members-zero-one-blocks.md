# Idea: Odd members and blocks of value 0 or 1

- Status: inbox
- Areas: number-theory, factorials
- Origin: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`

## Statement

An odd member has an odd number of blocks of value `0` or `1` in every witnessing truncation, because every factorial of a value at least `2` is even, and values `0` and `1` each contribute `1`.

An odd last digit therefore requires an odd count of blocks of value `0` or `1`. A trailing-smallest, leading-smallest, or mixed witness whose relevant edge value is at least `2` excludes those blocks, so such a witness cannot belong to an odd member.

This claim is unverified. It matches the recorded fact that the count of values `0` or `1` has the same parity as the last digit.

## Motivation

Parity of the small factorials separates odd members from witnesses whose block values are all at least `2`.

## Next check

Test the conjecture that an odd member of `S(factorial, +, 10)` has an odd number of blocks of value `0` or `1`.
