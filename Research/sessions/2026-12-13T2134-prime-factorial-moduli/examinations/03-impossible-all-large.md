# Examination 03: Impossible all-large trailing case

- Session: 2026-12-13T2134-prime-factorial-moduli
- Date: 2026-12-13T21:34:00+00:00
- Areas: number-theory, factorials, lean-formalization
- Request: Formalize the prime-factorial modulus relations for A182478.

## Question

Can a trailing value at least `5` have every block value at least the survival threshold for its digit length?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`: for `T ≥ 5`, `10 ^ digitLength T` divides `T!`.
- `Research/ideas/trailing-bounds/trailing-value-bounded.md`: trailing values at most `9` are bounded by `9`, and the remaining gap is a bound for `T ≥ 10`.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, `Project/A182478/PrimeFactorialModuli.lean`
- Searches: `trailing_block_length_ge_digitLength_of_truncation`, `lt_pow_digitLength`
- Commands: `just check-file Project/A182478/PrimeFactorialModuli.lean`

## Findings

- A trailing witness with trailing value `T ≥ 5` cannot have every block value at least `5 * digitLength T`. This is `not_all_blocks_ge_survival_threshold`.
- The trailing residue modulo `10 ^ digitLength T` would be `0`. Since `T < 10 ^ digitLength T`, that residue forces `T = 0`, which contradicts `T ≥ 5`.
- The trailing block length is at least `digitLength T` when the trailing value is nonzero, so the residue comparison applies.
- This exclusion does not prove `TrailingValueBounded`, `TrailingLargestFinite`, or `TrailingModularBound`. A trailing-largest witness with `T ≥ 5` must contain some block whose value is less than `5 * digitLength T`. That block may be the trailing block itself, or an earlier block.
- The remaining trailing-value gap is a bound on witnesses that contain such a smaller block.

## Literature step map

Not applicable.

## Ideas generated

- Prime valuations of block factorials — `Research/ideas/hierarchy/prime-factorial-moduli.md`

## Open points

- Bound the trailing value of a witness that contains a block below the survival threshold.
