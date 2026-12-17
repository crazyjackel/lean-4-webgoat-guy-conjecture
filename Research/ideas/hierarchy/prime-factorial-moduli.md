# Idea: Prime valuations of block factorials

- Status: active
- Areas: number-theory, factorials
- Origin: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/02-prime-factorial-moduli.md`

## Statement

The exponent of a prime `p` in `k!` is `⌊k/p⌋ + ⌊k/p²⌋ + ⋯`. That exponent is at least `1` as soon as `k ≥ p`. If every block value is at least a prime `p`, then `p` divides every block factorial and divides the member. This depends on the size of the block value relative to `p`, not on whether the value is prime or composite. A block survives modulus `10^m` only when its value is less than `5m`. If every block value is at least `G`, and `G` is large enough for a modulus `M`, then `M` divides the member, and the blocks that can affect the trailing residue are the ones whose values stay below the survival threshold.

If every block value is at least `G`, and `0 < d ≤ G`, then `d` divides every block factorial, divides the truncation sum, and divides the member. If `5 * m ≤ G`, then `10 ^ m` divides the member, the surviving factorial sum at that modulus is `0`, and the trailing value is `0` modulo `10 ^ m` when `m` is at most the trailing-block length.

If every block value is at least `5`, the member is divisible by `10`, so its last digit is `0`, and the trailing value is `0` modulo `10`.

A trailing witness with trailing value `T ≥ 5` cannot have every block value at least `5 * digitLength T`. The trailing residue modulo `10 ^ digitLength T` would be `0`, and `T < 10 ^ digitLength T`, so `T` would be `0`.

## Motivation

The trailing value is determined by the surviving factorial sum. Prime valuations separate the blocks that vanish modulo a power of `10` from the blocks that determine the residue. A lower bound on every block value forces divisibility of the member, which constrains the trailing digits.

The residue bound available from the survival threshold is that the trailing residue is `0` once every block value reaches that threshold. This does not bound an arbitrary trailing value, because a witness can contain a block below the threshold. It does not prove `TrailingValueBounded`, `TrailingLargestFinite`, or `TrailingModularBound`.

## Next check

When every block value in a witness from `S(factorial, +, 10)` reaches the survival threshold, the trailing residue is `0`. This does not bound an arbitrary trailing placement.
