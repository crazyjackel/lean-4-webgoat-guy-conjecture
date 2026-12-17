# Idea: Trailing-smallest members

- Status: active
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`

## Statement

`TrailingSmallestMembers` is the set of A182478 members with a witness whose trailing block has minimal factorial. The question is whether that class is finite.

## Motivation

A trailing-smallest block of value at least `2` forces every block value to be at least the trailing value. For trailing value at least `5`, that lower bound forces trailing zeros of the member, and those zeros contradict a trailing value at least `5`.

## Current reduction

A trailing-smallest witness has trailing value at most `4`, by `trailing_smallest_value_lt_five`. A trailing block of value `0` or `1` is trailing-smallest whenever it occurs. If the trailing value is at least `2`, every block value is at least the trailing value, and a trailing value `T` gives `block count * T! ≤ n`.

On a two-block witness, trailing-smallest holds exactly when the witness is leading-largest.

The trailing-value bound does not by itself prove finiteness of `TrailingSmallestMembers`. The other blocks may be larger than the trailing value, and a fixed trailing-smallest value does not give the upper bound used for a fixed trailing-largest value.

Finiteness of `TrailingSmallestMembers` is not claimed.

## Next check

A trailing-smallest witness in `S(factorial, +, 10)` has trailing value at most `4`. Decide whether that placement class is finite.
