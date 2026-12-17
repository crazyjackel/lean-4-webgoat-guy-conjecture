# Idea: Zeros and nearby factorials

- Status: inbox
- Areas: combinatorics, factorials
- Origin: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/01-zero-counting.md`

## Statement

A zero digit in an A182478 member is either a block of value `0`, which contributes `0! = 1`, or a padding digit that leaves the block value unchanged while adding a digit. For `k ≥ 5`, the number of trailing zeros of `k!` is the number of factors of `5` in `k!`, so values in one range `[5m, 5(m+1) − 1]` have factorials with the same trailing-zero count. Nearby values with nearby factorials therefore share that count.

## Motivation

Padding zeros let the same block value appear with different digit lengths, as `02` and `2` do in `6402374184741226`. A shared trailing-zero count marks values whose factorials have the same number of factors of `5`, which is the divisibility already used for the trailing residue. The zero digits of the member are not the trailing zeros of the factorials, because the member is the sum of those factorials.

## Next check

A padding zero preserves a block value in a witness from `S(factorial, +, 10)`. Nearby factorials in a range of length `5` share a trailing-zero count; use that only as a placement constraint.
