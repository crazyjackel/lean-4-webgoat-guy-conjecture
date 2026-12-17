# Examination 04: Combinations for each last digit

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:45:00+00:00
- Areas: number-theory, factorials, computation
- Request: Examine the combinations of values underneath `5!` that can produce each last digit from `0` to `9`.

## Question

For a member ending in a digit `L` from `0` to `9`, which combinations of blocks of value less than `5` are allowed?

## Prior notes consulted

- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md`: values less than `5` control the last digit completely.
- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/02-nonzero-last-digit.md`: a nonzero last digit requires a block of value less than `5`.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, `Project/A182478/PrimeFactorialModuli.lean`
- Searches: witnessing truncations of the 53 terms listed by OEIS A182478
- Commands: enumeration of count residues and of the listed witnesses

## Findings

- Blocks of value `0` and value `1` both contribute `1`. Let `A` be the number of blocks of value `0` or `1`, `B` the number of value `2`, `C` the number of value `3`, and `D` the number of value `4`.
- The last digit `L` satisfies `A + 2B + 6C + 4D ≡ L (mod 10)`.
- The contributions `2B`, `6C`, and `4D` are even, so `A` and `L` have the same parity. An even last digit requires an even count of blocks of value `0` or `1`. An odd last digit requires an odd count of those blocks.
- The count `A` matters modulo `10`. The counts `B`, `C`, and `D` matter modulo `5`, because `2 * 5`, `6 * 5`, and `4 * 5` are multiples of `10`.
- Each last digit is produced by exactly `125` residue classes of `(A mod 10, B mod 5, C mod 5, D mod 5)`. Every digit from `0` to `9` is reachable.
- The smallest combinations are:
  - `0`: no block of value less than `5`
  - `1`: one block of value `0` or `1`
  - `2`: one block of value `2`
  - `3`: one block of value `0` or `1`, and one block of value `2`
  - `4`: one block of value `4`
  - `5`: one block of value `0` or `1`, and one block of value `4`
  - `6`: one block of value `3`
  - `7`: one block of value `0` or `1`, and one block of value `3`
  - `8`: two blocks of value `4`, or one block of value `2` and one block of value `3`
  - `9`: one block of value `0` or `1` and two blocks of value `4`, or one block of value `0` or `1`, one block of value `2`, and one block of value `3`
- Every witnessing truncation of the 53 listed OEIS terms satisfies both the congruence and the parity condition. This is computational evidence for those terms.
- The combinations are limited to the count tuples that satisfy the congruence. They are not limited to one combination for each last digit.

## Literature step map

1. Listed terms of A182478 — OEIS A182478

## Ideas generated

- Last-digit control by values underneath 5! — `Research/ideas/local-constraints/last-digit-under-five-factorial.md`

## Open points

- The congruence limits the counts. It does not bound the number of blocks of value less than `5`.
