# Idea: Small-value reduction to values at least 10

- Status: inbox
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`

## Statement

A leading-largest witness with leading value at most `9` has every block value at most `9`, so the member lies in `SmallValueMembers 9`, which is finite. Mixed finiteness therefore reduces to mixed witnesses with leading value at least `10`.

A trailing-largest witness with trailing value at most `9` has every block value at most `9`, including trailing values `0` and `1`, whose block values are at most `1`. Those members lie in `SmallValueMembers 9`. Trailing-largest finiteness therefore reduces to trailing value at least `10`.

A middle-pivot witness whose maximal block value is at most `9` has every block value at most `9`. Those middle-pivot members lie in `SmallValueMembers 9` and are finite. An infinite middle-pivot family, if one exists, needs a maximal block value at least `10`.

This claim is unverified as an inclusion. `smallValueMembers_nine_finite` already proves that `SmallValueMembers 9` is finite, and the intersections of that set with the listed classes are finite. The reduction itself is not claimed as a theorem here. It does not prove finiteness of the classes with a value at least `10`.

## Motivation

A maximal block value at most `9` bounds every block value, and members whose block values are all at most `9` are finite.

## Next check

Test the conjecture that mixed, trailing-largest, and middle-pivot witnesses in `S(factorial, +, 10)` whose values are at most `9` lie in `SmallValueMembers 9`.
