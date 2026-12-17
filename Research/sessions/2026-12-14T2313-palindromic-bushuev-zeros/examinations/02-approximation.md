# Examination 02: Approximation form of the palindromic zero-run constraint

- Session: 2026-12-14T2313-palindromic-bushuev-zeros
- Date: 2026-12-14T23:13:22+00:00
- Areas: number-theory, factorials, lean-formalization
- Request: Formalize the natural-number approximation and the logarithmic form of the palindromic factorial-shift constraint.

## Question

What numerical conditions follow from the decomposition of `M!` forced by a palindromic shift `M! + r`?

## Prior notes consulted

- `Research/sessions/2026-12-14T2313-palindromic-bushuev-zeros/examinations/01-zero-run.md`: the leading digits give the decomposition of `M!`.
- `Project/Workspace/Common/Hierarchy.lean`: `Real.log` is already used for digit-length comparisons.

## Evidence

- Sources inspected: `Project/Workspace/Palindromic/BushuevZeros.lean`, `Project/Workspace/Common/Hierarchy.lean`.
- Commands: `lake build Project` succeeded. `palindromic_factorial_nat_approx` and `palindromic_factorial_log_approx` depend on `propext`, `Classical.choice`, and `Quot.sound`.

## Findings

- Let `A = digitReversal r * 10^(L - ℓ)`, with `L = digitLength (M!)` and `ℓ = digitLength r`.
- Under `M ≥ 5`, `r < 10^t`, palindromicity of `M! + r`, and `2 * t ≤ L`, the natural-number approximation is `A ≤ M!`, and the excess satisfies
  `(M! - A) * 10^(t - 1) < A`.
- The proof uses `digitReversal r ≥ 10^(ℓ - 1)`, so `A ≥ 10^(L - 1)`, while the excess is `P * 10^t` with `P < 10^(L - 2*t)`.
- The logarithmic form is
  `0 ≤ log(M!) / log(10) - log(digitReversal r) / log(10) - (L - ℓ) < (10 / 10^t) / log(10)`.
  The upper bound equals `10^(1 - t) / log(10)`.
- These inequalities are necessary conditions. They do not prove that such palindromes are finite, and they do not prove `PalindromicMembersFinite`.

## Literature step map

Not applicable.

## Ideas generated

- The approximation reduces palindromicity of `M! + r` to a closeness condition between `M!` and a shifted reverse of `r`. This is recorded with the palindromic Bushuev idea.

## Open points

- The inequalities do not by themselves exclude large parameters.
- The leading-zero-run hypothesis remains unproved.
