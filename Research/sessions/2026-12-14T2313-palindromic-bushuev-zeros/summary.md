# Session summary: 2026-12-14T2313-palindromic-bushuev-zeros

## Examinations

- [01: Leading zero runs of palindromic factorial shifts](examinations/01-zero-run.md) — a palindromic `M! + r` with `r < 10^t` forces a leading zero run of length `t - digitLength r`.
- [02: Approximation form of the palindromic zero-run constraint](examinations/02-approximation.md) — the decomposition gives a natural-number approximation and a logarithmic closeness condition.
- [03: Conditional finiteness under a leading-zero-run hypothesis](examinations/03-conditional-finiteness.md) — under the unproved hypothesis `FactorialLeadingZeroRunSublinear`, palindromic Bushuev members, the palindromic-parameter subclass, and polynomial factorial shifts are finite.

## Areas touched

- number-theory
- factorials
- combinatorics
- lean-formalization

## Ideas

- Palindromic search from Bushuev ideas
- Palindromic block-factorion finiteness

## Carry forward

- `FactorialLeadingZeroRunSublinear` is named and unproved.
- Conditional finiteness does not prove `PalindromicMembersFinite` or emptiness of the Bushuev-palindromic intersection.
- The new module is `Project/Workspace/Palindromic/BushuevZeros.lean`.
