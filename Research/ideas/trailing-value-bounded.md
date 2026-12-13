# Idea: Trailing value bounded

- Status: active
- Areas: combinatorics, number-theory
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`

## Statement

The trailing block value is bounded on trailing-largest witnesses.

In Lean this is `TrailingValueBounded`. If it holds, then `TrailingLargestFinite` holds.

## Motivation

Each fixed trailing-value slice is finite. A bound on the trailing value therefore makes the trailing-largest class finite.

## Next check

Use the trailing-digit modular constraints to bound the trailing value.
