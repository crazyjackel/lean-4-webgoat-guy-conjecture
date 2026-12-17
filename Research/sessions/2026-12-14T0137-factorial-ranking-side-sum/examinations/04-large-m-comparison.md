# Examination 04: Large maximal values

- Session: 2026-12-14T0137-factorial-ranking-side-sum
- Date: 2026-12-14T01:37:35+00:00
- Areas: factorials, mathlib, lean-formalization, number-theory
- Request: Formalize side-sum subtraction and factorial ranking, recover maximal-block multiplicity when the remainder is dominated, and connect that hierarchy to pivot trees.

## Question

For sufficiently large maximal block value `M`, does a witness satisfy `digitLength n < M * digitLength (M - 1)`, so that the multiplicity of `M` is recoverable?

## Prior notes consulted

- The quadratic bound `digitLength n ≤ 2 * M^2 + 2` is too weak, because `M * digitLength (M - 1)` grows like `M log M`.

## Evidence

- Sources inspected: `Mathlib/Analysis/SpecialFunctions/Stirling.lean`, `Mathlib/Analysis/Complex/ExponentialBounds.lean`, `Mathlib/Analysis/SpecialFunctions/Log/Basic.lean`
- Searches: `Stirling.le_log_factorial_stirling` is a lower bound on `log (n!)`. `Stirling.le_factorial_stirling` is a lower bound on `n!`. `Stirling.factorial_isEquivalent_stirling` gives an asymptotic upper bound for sufficiently large `n`. The digit-length upper bound needs an upper bound on `log (M!)`.
- Commands: `just check-file Project/A182478/FactorialHierarchy.lean` succeeded.

## Findings

- The upper estimate used here is elementary: `2^M * M! ≤ (M + 1)^M`, proved from the binomial expansion of `(M + 2)^(M + 1)`. Verified by `two_pow_mul_factorial_le`.
- Consequently `log (M!) ≤ M log (M + 1) - M log 2`. Verified by `log_factorial_le`.
- A witness whose block values are at most `M` satisfies `n ≤ digitLength n * M!`, so the digit length is controlled by `log (digitLength n) + log (M!)`. Verified by `digitLength_real_le_of_max_value`.
- `log x ≤ 2 * sqrt x` for `x > 0`, and `1/2 < log 2`. Verified by `log_le_two_sqrt` and `half_lt_log_two`.
- For every `M ≥ 4096`, a truncation whose block values are at most `M` satisfies `digitLength n < M * digitLength (M - 1)`. Verified by `exists_large_maxValue_ranking`, which states existence of a threshold and uses `4096`.
- Under the same hypotheses, if some block has value `M` and `M ≥ 2`, then `maxBlockCount bs M = n / M!`. Verified by `maxBlockCount_eq_div_of_large_maxValue`.
- The comparison is uniform in `M`. It does not enumerate successive maximal values.
- Stirling's global bounds available here are lower bounds. The elementary factorial bound supplies the upper estimate needed for digit length.

## Literature step map

Not applicable.

## Ideas generated

- Side-sum subtraction and factorial ranking — `Research/ideas/hierarchy/side-sum-subtraction.md`

## Open points

- The threshold `4096` is sufficient for the estimate. It is not claimed to be sharp.
- Large maximal values recover multiplicity. They do not by themselves bound the number of members.
