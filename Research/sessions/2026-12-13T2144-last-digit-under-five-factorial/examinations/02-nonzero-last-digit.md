# Examination 02: Nonzero last digit requires a value less than 5

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:44:00+00:00
- Areas: number-theory, lean-formalization
- Request: Formalize last-digit control by values underneath `5!`.

## Question

Does a nonzero last digit require a block of value less than `5`?

## Prior notes consulted

- `Research/sessions/2026-12-13T2134-prime-factorial-moduli/examinations/02-vanishing-trailing-residue.md`: if every block value is at least `5`, the last digit is `0`.

## Evidence

- Sources inspected: `Project/A182478/PrimeFactorialModuli.lean`
- Searches: `last_digit_eq_zero_of_block_lower_bound_five`
- Commands: `just check-file Project/A182478/PrimeFactorialModuli.lean`

## Findings

- If every block value is at least `5`, then `smallFactorialSum bs = 0`, by `smallFactorialSum_eq_zero_of_forall_ge_five`.
- If every block value is at least `5`, the last digit is `0`, by `last_digit_zero_of_forall_blockValue_ge_five`, which reuses `last_digit_eq_zero_of_block_lower_bound_five`.
- If the last digit is not `0`, every witnessing truncation contains a block of value less than `5`. This is `exists_blockValue_lt_five_of_last_digit_ne_zero`.
- Without such a block, the last digit would be `0`.

## Literature step map

Not applicable.

## Ideas generated

- Last-digit control by values underneath 5! — `Research/ideas/local-constraints/last-digit-under-five-factorial.md`

## Open points

- The nonzero last-digit requirement does not apply when the last digit is `0`.
