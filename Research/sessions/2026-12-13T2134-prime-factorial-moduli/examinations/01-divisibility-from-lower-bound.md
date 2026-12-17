# Examination 01: Divisibility from a block-value lower bound

- Session: 2026-12-13T2134-prime-factorial-moduli
- Date: 2026-12-13T21:34:00+00:00
- Areas: number-theory, factorials, lean-formalization, mathlib
- Request: Formalize the prime-factorial modulus relations for A182478.

## Question

Does a lower bound on every block value force the corresponding divisibility of the member?

## Prior notes consulted

- `Research/ideas/hierarchy/prime-factorial-moduli.md`: divisibility depends on the size of the block value relative to the divisor, not on whether the value is prime or composite.
- `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/02-prime-factorial-moduli.md`: if every block value is at least a prime `p`, then `p` divides the member.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, `Project/A182478/PrimeFactorialModuli.lean`
- Searches: `Nat.dvd_factorial`, `ten_dvd_factorial_of_five_le`, `ten_pow_dvd_factorial_of_mul_le`
- Commands: `just check-file Project/A182478/PrimeFactorialModuli.lean`

## Findings

- `Nat.dvd_factorial` says that if `0 < d` and `d ≤ k`, then `d` divides `k!`. The new module records this as `dvd_factorial_of_pos_le`.
- If every block value is at least `G`, and `0 < d` with `d ≤ G`, then `d` divides every block factorial, divides the truncation sum, and divides the member. These are `dvd_blockFactorial_of_lower_bound`, `dvd_truncationSum_of_block_lower_bound`, and `dvd_member_of_block_lower_bound`.
- If every block value is at least `G`, and `5 * m ≤ G`, then `10 ^ m` divides every block factorial, divides the truncation sum, and divides the member. These are `ten_pow_dvd_blockFactorial_of_lower_bound`, `ten_pow_dvd_truncationSum_of_block_lower_bound`, and `ten_pow_dvd_member_of_block_lower_bound`.
- The argument uses the lower bound `G`. It does not test whether a block value is prime.
- `just check-file` on the new module succeeded.

## Literature step map

Not applicable.

## Ideas generated

- Prime valuations of block factorials — `Research/ideas/hierarchy/prime-factorial-moduli.md`

## Open points

- A witness can contain a block below the lower bound, so this divisibility does not apply to every member.
