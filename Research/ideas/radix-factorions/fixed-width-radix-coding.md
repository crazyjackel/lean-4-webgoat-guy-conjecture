# Idea: Fixed-width radix coding, including `-1 + i`

- Status: formalized
- Areas: number-theory, combinatorics, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

A fixed-width substitution whose codes have the source digit values transports an evaluation when `β^k = s`. For `β = -1 + i`, the base-`(-4)` digits `0, 1, 2, 3` map to the binary codes `0000`, `0001`, `1100`, and `1101`.

## Motivation

The substitution gives binary solutions in an off-axis complex radix.

## Current status

`evalComplex_substituteCodes` proves the substitution identity. `gaussianCode_value` and `gaussianCode_substitute` check the codes for `-1 + i`. The codes are stored least significant digit first.

## Next check

Fixed-width coding transports membership from base `-4` to the radix `-1 + i`. Record uniqueness of those binary expansions when a placement argument needs a single representative.
