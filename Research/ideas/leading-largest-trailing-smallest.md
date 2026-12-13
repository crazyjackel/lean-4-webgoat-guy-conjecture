# Idea: Leading-largest trailing-smallest class

- Status: active
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`

## Statement

`LeadingLargestTrailingSmallestMembers` is the set of A182478 members with one witness that is both leading-largest and trailing-smallest. `LeadingLargestTrailingSmallestFinite` asks whether that class is finite. `LeadingLargestTrailingSmallestValueBounded` asks whether the leading value of such a witness is bounded.

## Motivation

The mixed class combines a maximal leading factorial with a minimal trailing factorial. If the leading value is bounded, the class is a finite union of finite slices.

## Current reduction

Single-block members belong to the mixed class and equal `1` or `2`. On a two-block witness, the mixed condition is exactly the leading-largest condition.

If the leading value `M` is at least `2` and the trailing value `T` is at least `2`, then `T ≤ blockValue c ≤ M` for every block `c`, so `T ≤ M`. If `T = M ≥ 2`, every block has value `M`, the remainder sum is zero, and `M ≤ 4`.

A mixed witness has trailing value at most `4`, by `mixed_trailing_value_le_four`. That bounds the trailing value. It does not bound the leading value.

Each mixed slice of fixed leading value is finite, because it is a subset of `LeadingLargestWithValue M`. If `LeadingLargestTrailingSmallestValueBounded` holds, the mixed class is finite. The value bound is not claimed, and `LeadingLargestTrailingSmallestFinite` is not claimed.

A mixed witness puts the member in `LeadingLargestMembers ∩ TrailingSmallestMembers`. The converse need not hold, because the two memberships may come from different witnesses.

## Next check

Bound the leading value of a mixed witness, using the trailing-value bound `T ≤ 4` and the comparison `T ≤ blockValue c ≤ M`, then apply `leadingLargestTrailingSmallestFinite_of_valueBounded`.
