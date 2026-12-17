# Examination 02: Prime valuations of block factorials

- Session: 2026-12-13T2126-zero-prime-factorial-ranking
- Date: 2026-12-13T21:26:00+00:00
- Areas: number-theory, factorials
- Request: Add the most useful formulation of the prime-factorial idea to the idea inbox.

## Question

How should prime valuations of factorials constrain the trailing digits of an A182478 member?

## Prior notes consulted

- `Research/ideas/trailing-bounds/trailing-surviving-sum.md`: a surviving block for modulus `10^m` has value less than `5 * m`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`: `10^d` divides `T!` when `5 * d ≤ T`.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`
- Searches: `ten_dvd_factorial_of_five_le`, `surviving_value_lt_of_not_dvd`, `ten_pow_dvd_factorial_of_mul_le`
- Commands: none

## Findings

- Legendre's formula gives the exponent of a prime `p` in `k!` as `⌊k/p⌋ + ⌊k/p²⌋ + ⋯`.
- That exponent is at least `1` as soon as `k ≥ p`. If every block value is at least a prime `p`, then `p` divides every block factorial and divides the member.
- This divisibility depends on the size of the block value relative to `p`. It does not depend on whether the block value is prime or composite.
- For `k ≥ 5`, `10` divides `k!`, by `ten_dvd_factorial_of_five_le`.
- A block survives modulus `10^m` only when its value is less than `5 * m`, by `surviving_value_lt_of_not_dvd`.
- The useful formulation is that if every block value is at least `G`, and `G` is large enough for a modulus `M`, then `M` divides the member. The blocks that can affect the trailing residue are the ones whose values stay below the survival threshold.

## Literature step map

Not applicable.

## Ideas generated

- Prime valuations of block factorials — `Research/ideas/hierarchy/prime-factorial-moduli.md`

## Open points

- Use the survival threshold to bound the trailing residue when every block value is at least a fixed `G`.
