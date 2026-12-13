# Idea: Trailing modular bound

- Status: active
- Areas: number-theory, factorials
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`

## Statement

The modular constraints on the trailing digits bound the trailing value of a trailing-largest witness.

In Lean this is `TrailingModularBound`. If it holds, then `TrailingValueBounded` holds, and therefore `TrailingLargestFinite` holds.

## Motivation

The trailing value equals `n % 10^L`. Factorials of values at least `5` vanish modulo `10`, and larger factorials vanish modulo higher powers of `10`. The surviving factorial sum therefore determines the trailing residue.

## Next check

Bound the trailing value from the surviving factorial sum, including the case where that sum is not smaller than the modulus.
