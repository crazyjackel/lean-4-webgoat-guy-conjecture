# Examination 01: Last-digit control by values underneath 5!

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:44:00+00:00
- Areas: number-theory, factorials, lean-formalization
- Request: Formalize last-digit control by values underneath `5!`.

## Question

Do the block values underneath `5!` control the last digit of an A182478 member completely?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`: the last digit is determined by blocks of value less than `5`.
- `Research/ideas/hierarchy/prime-factorial-moduli.md`: if every block value is at least `5`, the member is divisible by `10`.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, `Project/A182478/PrimeFactorialModuli.lean`
- Searches: `smallFactorialSum`, `member_mod10_eq_smallFactorialSum`, `ten_dvd_factorial_of_five_le`
- Commands: `just check-file Project/A182478/PrimeFactorialModuli.lean`, `just check`

## Findings

- A block value underneath `5!` is a value less than `5`. If `k < 5`, then `k! < 5!`. If `5 ≤ k`, then `5! ≤ k!`. These are `factorial_lt_five_factorial_of_lt_five`, `five_factorial_le_factorial_of_five_le`, and `factorial_lt_five_factorial_iff`.
- A block of value at least `5` contributes `0` to the last digit, by `blockFactorial_mod10_eq_zero_of_five_le`.
- `last_digit_controlled_by_values_lt_five` records that a witnessing truncation satisfies `n % 10 = smallFactorialSum bs % 10`. The last digit is the last digit of the sum of the factorials of the blocks of value less than `5`.
- Blocks of value at least `5` do not change that digit.
- `just check-file` and `just check` succeeded.

## Literature step map

Not applicable.

## Ideas generated

- Last-digit control by values underneath 5! — `Research/ideas/local-constraints/last-digit-under-five-factorial.md`

## Open points

- Last-digit control does not bound the member.
