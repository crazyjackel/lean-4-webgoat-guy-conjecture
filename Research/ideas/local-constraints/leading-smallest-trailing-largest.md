# Idea: Leading-smallest trailing-largest class

- Status: inbox
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`

## Statement

A witness that is leading-smallest and trailing-largest is the opposite mixed class. On two blocks this is the trailing-largest case, because leading-smallest holds exactly when trailing-largest holds.

For leading-smallest value at least `2` and trailing-largest value at least `2`, every block value lies between those two edge values. If the leading-smallest value is at least `5`, the member ends in `0`. A palindromic witness of this opposite mixed class therefore has leading-smallest value at most `4`.

Block reversal swaps leading-smallest with trailing-smallest, and swaps the mixed class with this opposite mixed class. Reversal changes the number unless the digits form a palindrome, so finiteness does not transfer directly.

This claim is unverified. The opposite mixed class is not yet defined in Lean. Finiteness of this class is not claimed.

## Motivation

The recorded mixed class combines a largest leading block with a smallest trailing block. The opposite combination constrains block values from below by the leading-smallest value and from above by the trailing-largest value.

## Next check

Describe the opposite mixed placement inside `S(factorial, +, 10)`: the block values lie between the leading-smallest value and the trailing-largest value.
