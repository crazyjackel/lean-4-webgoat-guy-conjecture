# Examination 03: Last digit zero

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:44:00+00:00
- Areas: number-theory, computation
- Request: Formalize last-digit control by values underneath `5!`.

## Question

Does a last digit of `0` force a block of value less than `5`?

## Prior notes consulted

- `Research/ideas/hierarchy/zero-counting-nearby-factorials.md`: a padding zero preserves the block value.

## Evidence

- Sources inspected: `Project/A182478/PrimeFactorialModuli.lean`, OEIS A182478 listed terms
- Searches: witnessing truncations of the 53 listed terms
- Commands: a search of every witnessing truncation of those listed terms

## Findings

- If the last digit is `0`, then `smallFactorialSum bs % 10 = 0`, by `smallFactorialSum_mod10_eq_zero_of_last_digit_zero`. The values less than `5` still control that digit.
- Absence of those blocks forces the residue `0`. That residue does not by itself contradict membership.
- The claim that every member with last digit `0` has a block of value less than `5` is stronger than last-digit control alone, and it is not claimed.
- Every witnessing truncation of the 53 terms listed by OEIS A182478 contains a block of value less than `5`, including members whose last digit is `0`, such as `1226182612121026603220` and `15511212476253916951990720`. This is computational evidence for the listed terms.
- `6402374184741226` uses values `2`, `3`, and `4`. `4872206390059820318` uses values `2`, `3`, and `4`. `2 = 2!` uses value `2`.

## Literature step map

1. Listed terms of A182478 — OEIS A182478

## Ideas generated

- Last-digit control by values underneath 5! — `Research/ideas/local-constraints/last-digit-under-five-factorial.md`

## Open points

- Decide whether a member with last digit `0` must contain a block of value less than `5`.
