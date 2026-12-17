# Examination 02: Vanishing trailing residue

- Session: 2026-12-13T2134-prime-factorial-moduli
- Date: 2026-12-13T21:34:00+00:00
- Areas: number-theory, factorials, lean-formalization
- Request: Formalize the prime-factorial modulus relations for A182478.

## Question

When every block value reaches the survival threshold, what is the trailing residue?

## Prior notes consulted

- `Research/ideas/hierarchy/prime-factorial-moduli.md`: the next check is to use the survival threshold to bound the trailing residue when every block value is at least a fixed `G`.
- `Research/ideas/trailing-bounds/trailing-surviving-sum.md`: a surviving block for modulus `10^m` has value less than `5 * m`.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, `Project/A182478/PrimeFactorialModuli.lean`
- Searches: `survivingFactorialSum`, `trailing_mod_pow_eq`, `surviving_value_lt_of_not_dvd`
- Commands: `just check-file Project/A182478/PrimeFactorialModuli.lean`

## Findings

- Under the lower-bound hypothesis with `5 * m ≤ G`, the surviving factorial sum at modulus `10 ^ m` is `0`. This is `survivingFactorialSum_eq_zero_of_block_lower_bound`.
- If every block value is at least `G`, `5 * m ≤ G`, and `m` is at most the trailing-block length, then the trailing value is `0` modulo `10 ^ m`. This is `trailing_mod_eq_zero_of_block_lower_bound`.
- If every block value is at least `5`, the member is divisible by `10`, so its last digit is `0`, and the trailing value is `0` modulo `10`. These are `ten_dvd_member_of_block_lower_bound_five`, `last_digit_eq_zero_of_block_lower_bound_five`, and `trailing_last_digit_eq_zero_of_block_lower_bound_five`.
- The residue bound available from the survival threshold is that the trailing residue is `0` once every block value reaches that threshold.
- This does not bound an arbitrary trailing value, because a witness can contain a block below the threshold. The witness `145` has blocks of value `1` and `4`, both below `5`.

## Literature step map

Not applicable.

## Ideas generated

- Prime valuations of block factorials — `Research/ideas/hierarchy/prime-factorial-moduli.md`

## Open points

- A uniform trailing-value bound still needs a constraint on witnesses that contain a block below the survival threshold.
