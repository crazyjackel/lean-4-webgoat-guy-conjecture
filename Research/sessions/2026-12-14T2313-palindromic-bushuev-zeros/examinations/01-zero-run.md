# Examination 01: Leading zero runs of palindromic factorial shifts

- Session: 2026-12-14T2313-palindromic-bushuev-zeros
- Date: 2026-12-14T23:13:22+00:00
- Areas: number-theory, factorials, lean-formalization
- Request: Formalize the strengthened trailing-zero constraint for palindromic numbers of the form `M! + r`.

## Question

If `n = M! + r` is a palindrome and `r` is smaller than `10^t`, where `t` is the decimal trailing-zero count of `M!`, which leading digits of `n` and of `M!` are forced?

## Prior notes consulted

- `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`: a palindromic Bushuev witness has parameter not ending in `0`.
- `Research/ideas/membership-classes/palindromic-bushuev-search.md`: emptiness of the Bushuev-palindromic intersection remains open.
- `Research/ideas/constructions/bushuev-construction.md`: the construction reserves a trailing zero run and leaves the leading digits of `M!` unchanged when `r` is small.

## Evidence

- Sources inspected: `Project/Workspace/Palindromic/BushuevZeros.lean`, `Project/Workspace/Intersections/Combination.lean`, `Project/Workspace/Palindromic/Basic.lean`, `Project/Workspace/Common/Digits.lean`.
- Searches: local declarations for `trailingZeroCount`, `padicValNat`, and palindrome digit lemmas.
- Commands: `lake build Project` succeeded. The new theorems depend on `propext`, `Classical.choice`, and `Quot.sound`.

## Findings

- `factorialTrailingZeros M` is `padicValNat 5 (M!)`. The new module does not import `Combination.lean`.
- For every `M`, `10 ^ factorialTrailingZeros M` divides `M!`, and `M / 5 ≤ factorialTrailingZeros M`. The identity `4 * factorialTrailingZeros M = M - s_5(M)` is recorded, so `4 * factorialTrailingZeros M ≤ M`.
- If `r < 10^t` and `r ≠ 0`, the last `t` digits of `M! + r`, most significant first, are `t - digitLength r` zeros followed by the digits of `r`. If `r = 0`, those digits are `t` zeros.
- A palindrome does not end in `0`. For `M ≥ 5`, a palindromic `M! + r` therefore has `r ≠ 0` and `r % 10 ≠ 0`.
- The first `digitLength r` digits of that palindrome are the reverse of the digits of `r`, and the next `t - digitLength r` digits are zero.
- When `2 * t ≤ digitLength (M!)`, the same leading digits occur in `M!`. The zero run starts immediately after the first `digitLength r` digits and has length `t - digitLength r`, so it lies inside the first `t` digits.
- The leading value of those first `digitLength r` digits is `digitReversal r`, and
  `M! = digitReversal r * 10^(L - ℓ) + P * 10^t`
  for some `P < 10^(L - 2*t)`, where `L = digitLength (M!)` and `ℓ = digitLength r`.
- This argument uses `r < 10^t`. It does not use `M = digitReversal M`, the Bushuev partition, or the correction cost `S`.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic Bushuev zero-run constraints — `Research/ideas/membership-classes/palindromic-bushuev-search.md`

## Open points

- The leading-zero-run hypothesis is not used in this examination and remains unproved.
- Emptiness of the Bushuev-palindromic intersection is not claimed.
