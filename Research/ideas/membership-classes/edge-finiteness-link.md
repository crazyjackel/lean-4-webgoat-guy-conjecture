# Idea: Edge finiteness link

- Status: active
- Areas: combinatorics, number-theory, factorials
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`

## Statement

`LeadingLargestFinite` and `TrailingLargestFinite` are linked by block reversal, digit reversal, and the shared last-digit constraints. The claim that the two finiteness statements are equivalent is `EdgeFinitenessEquivalent`.

## Motivation

If one edge class is finite exactly when the other is finite, a bound on one side would settle the other side.

## Current reduction

Reversing the block order preserves the factorial sum and swaps a leading-largest witness with a trailing-largest witness. Digit-reversed blocks truncate the number written by the reversed digits when the original number does not end in `0`.

If the digits form a palindrome and every block is a digit palindrome, a leading-largest witness transfers to a trailing-largest witness, and conversely. Those palindromic block-edge members are finite if either full edge class is finite. Single-block members belong to both classes and equal `1` or `2`.

The last digit of either edge class equals the small-factorial sum modulo `10`. The last two digits equal the factorial sum of blocks with value less than `10`, modulo `100`. That shared residue constrains both classes and does not bound either block value.

Reversal changes the number unless the digits form a palindrome, so an infinite family in one class need not produce an infinite family in the other. `EdgeFinitenessEquivalent` and `PalindromicEdgeTransfer` remain named claims.

## Next check

Decide whether finiteness of the leading-largest placement in `S(factorial, +, 10)` is equivalent to finiteness of the trailing-largest placement. `EdgeFinitenessEquivalent` remains open.
