# Examination 11: Trailing digits and factorial modularity

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: number-theory, factorials, mathlib, lean-formalization
- Request: Work on trailing-largest finiteness, using modular constraints on the trailing digits and modularity interactions with factorials.

## Question

Which modular constraints relate the trailing block value to the factorials of the blocks?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`: trailing-largest finiteness reduces to `TrailingValueBounded`.
- `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`: `ModularConstraint` records agreement of a truncation sum with the number modulo any modulus.
- `Research/areas/mathlib/notes.md`: digit and factorial declarations already used for A182478.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, Mathlib `Data.Nat.Digits.Defs`, `Data.Nat.Factorial.Basic`
- Searches: `Nat.self_mod_pow_eq_ofDigits_take`, `Nat.dvd_factorial`, `Nat.factorial_dvd_factorial`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, `Nat.mod_mod_of_dvd`
- Commands: `just check-file Project/A182478/TrailingLargest.lean` succeeded; `just check` succeeded

## Findings

- Verified: the last block of a truncation is a suffix of `decimalDigits n`.
- Verified: if that block has length `L`, its value equals `n % 10^L`.
- Verified: a trailing block of nonzero value has length at least the digit length of that value.
- Verified: the last digit of the trailing value equals the last digit of `n`. If `m ≤ L`, the trailing value and `n` agree modulo `10^m`.
- Verified: `5 ≤ k` implies `10 ∣ k!`, and `10 ≤ k` implies `100 ∣ k!`.
- Verified: if `m ≤ k`, then `m! ∣ k!`, so divisibility of `m!` by a power of `10` passes to every larger factorial.
- Verified: the last digits of `0!` through `4!` are `1`, `1`, `2`, `6`, and `4`.
- Verified: `n % 10` equals the sum of the factorials of blocks with value less than `5`, modulo `10`.
- Verified: for a trailing-largest witness, the last digit of the trailing value equals that same residue. The proved equality does not need the trailing value to be at least `5`.
- Verified: if `m ≤ L`, the trailing value is congruent modulo `10^m` to the sum of the factorials that are not divisible by `10^m`. The divisibility hypothesis `10^m ∣ T!` is recorded, and the congruence itself follows from the trailing-digit identity and the vanishing of divisible factorials.
- Verified: if that surviving sum is smaller than `10^m`, it equals `T % 10^m`.
- Named: `TrailingModularBound` says that these modular constraints bound the trailing value. If it holds, then `TrailingValueBounded` holds, and therefore `TrailingLargestFinite` holds.
- `TrailingValueBounded` and `TrailingModularBound` remain unproved.
- Computational evidence only: for `145`, the trailing block is `[5]`, and the last digit `5` matches `(1! + 4!) % 10`. The Lean proof does not depend on this check.

## Literature step map

Not applicable.

## Ideas generated

- Trailing modular bound — `Research/ideas/trailing-bounds/trailing-modular-bound.md`

## Open points

- Use the surviving factorial sum to bound the trailing value.
- The modular constraints have not yet been shown to bound the trailing value.
