# Examination 12: Trailing-value reconstruction from the surviving sum

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: number-theory, factorials, mathlib, lean-formalization
- Request: Try to establish `TrailingModularBound`.

## Question

Do the trailing-digit modular constraints recover the trailing value, and does that recovery bound the trailing value?

## Prior notes consulted

- `Research/ideas/trailing-bounds/trailing-modular-bound.md`: the modular constraints are intended to bound the trailing value.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`: the surviving factorial sum determines the trailing residue.
- `Research/ideas/trailing-bounds/trailing-value-bounded.md`: a bound on the trailing value implies `TrailingLargestFinite`.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, Mathlib `Data.Nat.Factorial.BigOperators`
- Searches: `Nat.lt_factorial_self`, `Nat.factorial_eq_prod_range_add_one`, `Finset.prod_image`, `Finset.prod_dvd_prod_of_subset`, `Nat.Coprime.pow`
- Commands: `just check-file Project/A182478/TrailingLargest.lean` succeeded; `just check` succeeded

## Findings

- Verified: if the trailing block is the whole digit string, the trailing value is at most `2`. In that case `n = T = T!`, so `T` cannot be at least `3`.
- Verified: a trailing block of nonzero value has length at least the digit length of that value.
- Verified: `T < 10^(digitLength T)`.
- Verified: `10^(d-1) ≥ 5 * d` for `d ≥ 2`, and `5 ≤ T` implies `5 * digitLength T ≤ T`.
- Verified: if `5 * d ≤ T`, then `10^d` divides `T!`, because `1` through `T` contain at least `d` multiples of `2` and at least `d` multiples of `5`.
- Verified: for `T ≥ 5`, `10^(digitLength T)` divides `T!`.
- Verified: for a trailing-largest witness with `T ≥ 5`, `T` equals the surviving factorial sum at modulus `10^(digitLength T)`, taken modulo that power of `10`.
- Verified: if that surviving sum is smaller than `10^(digitLength T)`, then `T` equals the surviving sum.
- Verified: a block whose value `k` satisfies `5 * m ≤ k` has factorial divisible by `10^m`. A surviving block for that modulus therefore has value less than `5 * m`.
- Verified: the surviving sum is at most the number of surviving blocks times `(5 * m - 1)!`.
- The reconstruction identifies the trailing value. It does not by itself give a uniform bound, because the surviving sum can still grow with the number of surviving blocks.
- `TrailingModularBound` is not proved.

## Literature step map

Not applicable.

## Ideas generated

- Trailing surviving-sum cases — `Research/ideas/trailing-bounds/trailing-surviving-sum.md`

## Open points

- Bound the surviving sum when it is smaller than the modulus.
- Bound the trailing value when the surviving sum is at least the modulus.
