# Session summary: 2026-12-13T2126-zero-prime-factorial-ranking

## Examinations

- [01: Zeros and nearby factorials](examinations/01-zero-counting.md) — a padding zero preserves the block value, and nearby values in one range of length `5` have factorials with the same trailing-zero count
- [02: Prime valuations of block factorials](examinations/02-prime-factorial-moduli.md) — divisibility depends on the size of the block value relative to the prime, and survival modulo `10^m` forces value less than `5m`
- [03: Side-sum subtraction on the centered example](examinations/03-side-sum-subtraction.md) — the two sides of `6402374184741226` have equal factorial sums after `3!` is removed from the left and `12!` is removed from the right

## Areas touched

- combinatorics
- factorials
- number-theory
- computation

## Ideas

- Zeros and nearby factorials
- Prime valuations of block factorials
- Side-sum subtraction and factorial ranking

## Carry forward

- A padding zero preserves the block value while changing the digit length. A value-zero block contributes `1`.
- If every block value is at least a prime `p`, then `p` divides the member. Survival modulo `10^m` forces the block value to be less than `5m`.
- On `6402374184741226`, the side factorial sums differ by `12! − 3!`, because the remaining side values agree as multisets.
