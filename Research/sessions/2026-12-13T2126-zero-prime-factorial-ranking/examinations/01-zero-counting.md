# Examination 01: Zeros and nearby factorials

- Session: 2026-12-13T2126-zero-prime-factorial-ranking
- Date: 2026-12-13T21:26:00+00:00
- Areas: combinatorics, factorials
- Request: Add the most useful formulation of the zero-counting idea to the idea inbox.

## Question

Which relation between zero digits and nearby factorials is useful for A182478?

## Prior notes consulted

- `Research/ideas/hierarchy/centered-pivot-construction.md`: `6402374184741226` uses the block `02`.
- `Research/sessions/2026-12-13T1102-a182478/examinations/03-known-examples.md`: `40585` has a block of value `0`.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/TrailingLargest.lean`
- Searches: `exampleBlocksA5`, `ten_dvd_factorial_of_five_le`
- Commands: none. The side comparison from the previous examination was reused as computational evidence.

## Findings

- A block of value `0` contributes `0! = 1`. The member `40585` has such a block.
- An internal zero can pad a block without changing its value. The block `02` has value `2`, the same value as the later block `2` in `6402374184741226`.
- For `k ≥ 5`, the number of trailing zeros of `k!` is the number of factors of `5` in `k!`. Values in one range `[5m, 5(m+1) − 1]` share that count.
- Trailing zeros of the factorials are not the zero digits of the member, because the member is the sum of the block factorials and carries can change zero digits.
- The useful formulation is that a padding zero preserves the block value while changing the digit length, a value-zero block contributes `1`, and nearby values in one range of length `5` have factorials with the same number of trailing zeros.

## Literature step map

Not applicable.

## Ideas generated

- Zeros and nearby factorials — `Research/ideas/hierarchy/zero-counting-nearby-factorials.md`

## Open points

- Decide whether padding zeros force a repeated block value that can be counted against the factorial sum.
