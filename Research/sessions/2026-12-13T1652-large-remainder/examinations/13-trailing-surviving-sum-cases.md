# Examination 13: Remaining surviving-sum cases

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: number-theory, factorials, combinatorics, lean-formalization
- Request: Try to establish `TrailingModularBound`.

## Question

Which remaining claims would turn the surviving-sum reconstruction into a bound on the trailing value?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`: for trailing value at least `5`, the trailing value equals the surviving sum when that sum is below the modulus, and equals the surviving sum modulo the modulus otherwise.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`
- Searches: local declarations for `survivingFactorialSum`, `TrailingModularBound`, and `TrailingValueBounded`
- Commands: `just check-file Project/A182478/TrailingLargest.lean` succeeded; `just check` succeeded

## Findings

- Named: `TrailingSurvivingSumBelowModulus` says that a trailing-largest witness with trailing value at least `5` has surviving sum smaller than `10^(digitLength T)`.
- Named: `TrailingSurvivingSumBounded` says that the surviving sum below the modulus is bounded on those witnesses.
- Named: `TrailingSurvivingSumLarge` says that trailing values are bounded when the surviving sum is at least the modulus.
- Verified: if the surviving sum is below the modulus and at most `B`, then the trailing value is at most `B`.
- Verified: if the surviving sum is below the modulus and that sum is bounded, then `TrailingValueBounded` holds, `TrailingLargestFinite` holds, and `TrailingModularBound` holds.
- Verified: if the surviving sum below the modulus is bounded and the large surviving-sum case has bounded trailing values, then `TrailingValueBounded` holds, `TrailingLargestFinite` holds, and `TrailingModularBound` holds.
- Verified: when the surviving sum is at least the modulus, the trailing value equals the surviving sum modulo `10^(digitLength T)`.
- Trailing values below `5` are at most `4`.
- `TrailingSurvivingSumBelowModulus`, `TrailingSurvivingSumBounded`, and `TrailingSurvivingSumLarge` remain unproved.
- `TrailingModularBound`, `TrailingValueBounded`, and `TrailingLargestFinite` remain unproved.
- Computational evidence only: for `145`, the trailing value is `5`, and the last digit matches the small factorial sum. The Lean proof does not depend on this check.

## Literature step map

Not applicable.

## Ideas generated

- Trailing surviving-sum cases — `Research/ideas/trailing-bounds/trailing-surviving-sum.md`

## Open points

- Prove or refute `TrailingSurvivingSumBelowModulus`.
- Bound the surviving sum below the modulus.
- Bound the trailing value when the surviving sum is at least the modulus.
