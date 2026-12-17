# Examination 03: Conditional finiteness under a leading-zero-run hypothesis

- Session: 2026-12-14T2313-palindromic-bushuev-zeros
- Date: 2026-12-14T23:13:22+00:00
- Areas: number-theory, factorials, combinatorics, lean-formalization
- Request: Apply the leading-zero condition to palindromic Bushuev witnesses and prove the conditional finiteness statements.

## Question

Which finiteness statements follow if long zero runs in the leading trailing-zero window of `M!` are sublinear?

## Prior notes consulted

- `Research/sessions/2026-12-14T2313-palindromic-bushuev-zeros/examinations/01-zero-run.md`: a palindromic shift forces a leading zero run of length `t - digitLength r`.
- `Research/ideas/membership-classes/palindromic-members-finite.md`: `PalindromicMembersFinite` remains open.
- `Research/ideas/membership-classes/palindromic-bushuev-search.md`: emptiness of the Bushuev-palindromic intersection remains open.

## Evidence

- Sources inspected: `Project/Workspace/Palindromic/BushuevZeros.lean`, `Project/BlockFactorion/Bushuev.lean`, `Project/Workspace/Bushuev/SuffixConstruction.lean`.
- Commands: `lake build Project` succeeded. The conditional finiteness theorems depend on `propext`, `Classical.choice`, and `Quot.sound`.

## Findings

- A Bushuev remainder satisfies `r ≤ digitLength n * 99!`, because every tail block has length at most two and value at most `99`.
- For a Bushuev witness, `r ≤ (digitLength (M!) + 1) * 99!` and `r < M!`. The same remainder is smaller than `10^t`, the digit lengths of `M! + r` and `M!` agree, and `2 * t ≤ digitLength (M!)`.
- A palindromic Bushuev witness therefore satisfies the leading-zero conclusion. The case `digitReversal M = M` is the same statement with that extra hypothesis.
- `FactorialLeadingZeroRunSublinear` says that for every positive real `c`, every sufficiently large `M` has every zero run inside the first `factorialTrailingZeros M` digits of `M!` of length at most `c * M`. This hypothesis is named and left unproved.
- Assuming that hypothesis, `PalindromicBushuevMembers` is finite. For large `M`, the required run has length `t - digitLength r`, and that length satisfies `M + 1 ≤ 16 * (t - digitLength r)`. The hypothesis with `c = 1/16` excludes those parameters. Each remaining parameter contributes finitely many members, because `n = M! + r` and `r` is bounded by `(M^2 + 1) * 99!`.
- The subclass `PalindromicBushuevMembersWithPalindromicParameter`, whose parameter satisfies `digitReversal M = M`, is finite for the same reason.
- For each fixed exponent `k`, `PalindromicFactorialShifts k` is finite under the same hypothesis. This statement does not require a Bushuev witness. For large `M`, `digitLength r ≤ digitLength (M^k) ≤ M / 40`, and the same zero-run comparison applies.
- These results do not claim `PalindromicMembersFinite`, emptiness of the Bushuev-palindromic intersection, or `FactorialLeadingZeroRunSublinear`.

## Literature step map

Not applicable.

## Ideas generated

- Conditional finiteness of palindromic Bushuev members — `Research/ideas/membership-classes/palindromic-bushuev-search.md`
- The same hypothesis also bounds palindromic factorial shifts with polynomial remainders — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- `FactorialLeadingZeroRunSublinear` is unproved.
- Unconditional finiteness of palindromic Bushuev members is not claimed.
- `PalindromicMembersFinite` remains open.
