# Idea: Root transfer by zero insertion

- Status: formalized
- Areas: number-theory, literature, lean-formalization
- Origin: `Research/sessions/2026-12-14T2327-radix-factorions-paper/examinations/02-radix-formalization.md`

## Statement

If `β^k = s`, inserting `k - 1` zeros between successive digits transports a radix-`s` evaluation to radix `β`.

## Motivation

Integer-radix identities then give solutions in complex radices that are roots of those integers.

## Current status

`evalComplex_insertZeros` and `rootTransfer_preserves_value` prove the evaluation identity.

## Next check

Zero insertion transports a solution of one concatenation problem to a root radix. The next membership question is which transported strings remain solutions after the block boundaries move.
