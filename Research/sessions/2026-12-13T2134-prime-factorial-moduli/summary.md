# Session summary: 2026-12-13T2134-prime-factorial-moduli

## Examinations

- [01: Divisibility from a block-value lower bound](examinations/01-divisibility-from-lower-bound.md) — a lower bound on every block value forces the corresponding divisibility of the member
- [02: Vanishing trailing residue](examinations/02-vanishing-trailing-residue.md) — the trailing residue is `0` when every block value reaches the survival threshold
- [03: Impossible all-large trailing case](examinations/03-impossible-all-large.md) — a trailing value at least `5` cannot have every block value at least the survival threshold

## Areas touched

- number-theory
- factorials
- lean-formalization
- mathlib

## Ideas

- Prime valuations of block factorials

## Carry forward

- The trailing residue is `0` when every block value is at least the survival threshold. This does not prove a uniform trailing-value bound, because a witness can contain a block below the threshold.
- `TrailingValueBounded`, `TrailingLargestFinite`, and `TrailingModularBound` remain unclaimed.
- The remaining trailing-value gap is a bound on witnesses that contain a block below the survival threshold.
