# Notes: factorials

## 2026-12-14 — Leading zeros forced by a palindromic factorial shift

- Source: `Research/sessions/2026-12-14T2313-palindromic-bushuev-zeros/examinations/02-approximation.md`
- Summary: The leading digits of a palindromic `M! + r` give `M! = digitReversal r * 10^(L - ℓ) + P * 10^t`. The excess is small enough for a natural-number approximation and a logarithmic closeness condition.


## 2026-12-14 — Leading digits of a constructed factorial member

- Source: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`
- Summary: For a constructed Bushuev number, adding `r` changes only the reserved trailing digits, so the leading digits remain those of `m!`. A palindrome would require those leading digits to mirror the reserved suffix, including a zero run of length `2 * 99!`. That written condition is not a proof that the intersection is empty.

## 2026-12-14 — Members near large factorials

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`
- Summary: For every `m` above the construction threshold, some `r` makes `m! + r` a member whose trailing block has value `m`. Those members are unbounded.

## 2026-12-14 — Block cost and maximal-value classes

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/01-ranking-block-cost.md`
- Summary: Factorial ranking charges block values against the factorial sum and does not locate those blocks. A witness with every block value at most `M` satisfies `n ≤ digitLength n * M!`, which bounds each fixed maximal-value class. That general finiteness statement is not yet a named theorem.

## 2026-12-14 — Leading-largest digit cost and leftover

- Source: `Research/sessions/2026-12-14T0218-leading-largest-hierarchy-constraints/examinations/04-leading-leftover.md`
- Summary: Later copies of a leading value occupy tail digits. A dominated leading remainder equals `n % M!` and, for leading value at least `2`, is at most the remaining budget times `(M - 1)!`.

## 2026-12-14 — Digit cost and leftover sums

- Source: `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/03-leftover-sum.md`
- Summary: A dominated value `M ≥ 1` occupies at least `(n / M!) * digitLength M` digits. The leftover remainder equals `n % M!` and the factorial sum of the remaining blocks.

## 2026-12-14 — Packed ranking and multiplicity recovery

- Source: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/03-multiplicity-recovery.md`
- Summary: A remainder below `M!` recovers the multiplicity of `M` as `n / M!`. Ranking supplies that remainder bound when the opposing digit budget is below `M * digitLength (M - 1)`. Every maximal value at least `4096` satisfies that digit condition.


## 2026-12-13 — Size gaps for middle-band leading values

- Source: `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/01-middle-band-discoveries.md`
- Summary: For leading values `8` through `12` and for `14`, a long tail makes `digitLength n * M!` smaller than `M` times the place value. The remaining short tails fail the multiplicity comparison against the prefix window.


## 2026-12-13 — Factorials of block values at most 9

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`
- Summary: A block value of at most `9` has factorial at most `9!`, and a block value of at most `4` has factorial at most `24`. If every block value is at most `9`, the member is at most `digitLength n * 9!`. If every block value is at most `4`, the member is at most `digitLength n * 24`.

## 2026-12-13 — Combination conjectures from factorial parity

- Source: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`
- Summary: Factorials of values at least `2` are even. A witness whose block values are all at least `2` is conjectured to have even last digit, and an odd member is conjectured to have an odd number of blocks of value `0` or `1`. These claims are unverified.

## 2026-12-13 — Small factorial contributions to the last digit

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/04-last-digit-combinations.md`
- Summary: Blocks of value `0` or `1` contribute `1`, value `2` contributes `2`, value `3` contributes `6`, and value `4` contributes `4`. Their counts determine the last digit through `A + 2B + 6C + 4D`.

## 2026-12-13 — Factorials underneath 5!

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md`
- Summary: A value less than `5` has factorial less than `5!`, and a value at least `5` has factorial at least `5!`. A block of value at least `5` contributes `0` to the last digit.

## 2026-12-13 — Smallest-edge factorial comparison

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`
- Summary: Values `0` and `1` both have factorial `1`. For a smallest value at least `2`, a larger factorial forces a larger value. If every block value is at least `5 * d`, then `10 ^ d` divides the truncation sum. A trailing-smallest witness has trailing value at most `4`.

## 2026-12-13 — Divisibility from a block-value lower bound

- Source: `Research/sessions/2026-12-13T2134-prime-factorial-moduli/examinations/01-divisibility-from-lower-bound.md`
- Summary: If `0 < d` and `d ≤ k`, then `d` divides `k!`. If every block value is at least `G`, and `0 < d ≤ G`, then `d` divides every block factorial. If `5 * m ≤ G`, then `10 ^ m` divides every block factorial. The argument uses the size of the block value.

## 2026-12-13 — Leading part of a small remainder

- Source: `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md`
- Summary: If the remainder is below the trailing place value, the leading value equals the leading part of `m * M!`, or one more. `LeadingPartBounded` asks for a uniform bound on that leading value. The bound remains open and is one of the two inputs to `LeadingValueBounded`.

## 2026-12-13 — Next-highest block factorials

- Source: `Research/sessions/2026-12-13T2047-pivot-tree/examinations/02-pivot-tree-step.md`
- Summary: Among the blocks other than one maximal-factorial index, a next-highest factorial exists when the list has at least two blocks. That index is a second pivot. On the known examples, the maximum of `40585` is `8!`, the left maximum of `6402374184741226` is `7!`, and the right maximum is `12!`.

## 2026-12-13 — One-digit block factorials

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md`
- Summary: A one-digit block has value at most `9`, so its factorial is at most `9!`. A member split into one-digit blocks is therefore at most `digitLength n * 9!`.

## 2026-12-13 — Two-digit palindromic factorials

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`
- Summary: A two-digit palindrome cannot equal its own factorial. Two equal digits `a` cannot satisfy `2 * a! = 11 * a` for `a` from `1` to `9`.

## 2026-12-13 — Shared factorial residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`
- Summary: Factorials of values at least `5` vanish modulo `10`, and factorials of values at least `10` vanish modulo `100`. Both edge classes therefore share the last-digit residue of the small-factorial sum and the last-two-digit residue of the factorials of blocks with value less than `10`.

## 2026-12-13 — Growth and multiples

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`
- Summary: Factorial gaps increase, and only finitely many multiples of a fixed factorial can occur below a fixed bound.

## 2026-12-13 — Leading factorial slices

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`
- Summary: A leading-largest witness with leading value `M` has sum at most `D * M!`. For each fixed `M`, exponential digit growth eventually beats that linear bound, so only finitely many such members exist. The remaining factorial question is whether the leading value itself is bounded.

## 2026-12-13 — Leading factorial size

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md`
- Summary: The leading block contributes `M!`, so the member is at least `M!`. Using `M! ≤ M^M`, the digit length of such a witness is at most `2 * M^2 + 2`. If the remainder is below the trailing place value, the leading value is the leading part of `m * M!` or one more. That comparison has not yet bounded `M`.

## 2026-12-13 — Remainder factorial packing

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: Remainder factorials are at most `(M - 1)!`, and the number of remainder blocks is at most the tail length. Blocks of value `M - 1` use at least `digitLength (M - 1)` digits, so the remainder is at most `(t / digitLength (M - 1)) * (M - 1)! + t * (M - 2)!` for leading value at least `3`.

## 2026-12-13 — Leftover factorial contribution

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: After blocks of value `M - 1` take at least `digitLength (M - 1)` digits each, the smaller factorials contribute at most the leftover length times `(M - 2)!`. For leading value `7` and tail length `3`, the only remainder large enough to reach the forced lower bound uses three blocks of value `6`.

## 2026-12-13 — Multiplicity and the place value

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: A large remainder forces the multiplicity times `(M - 1)!` below the place value. If the place value is at most twice `(M - 1)!`, the multiplicity is one. The tighter packed bound stays at most the tail length times `(M - 1)!`.

## 2026-12-13 — Blocks of value `M - 1`

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: If no block has value `M - 1`, the remainder is bounded by the smaller factorials. When those smaller factorials cannot reach the place value, a large remainder needs at least one block of value `M - 1`.

## 2026-12-13 — Attained packed factorials

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md`
- Summary: Blocks of value `M - 1` contribute `(M - 1)!` each, and leftover blocks of value `M - 2` contribute `(M - 2)!` each. Their packed configuration sums to the tighter packed bound.

## 2026-12-13 — Factorial residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: Factorials of values at least `5` end in `0`. Factorials of values at least `10` end in `00`. The last digits of `0!` through `4!` are `1`, `1`, `2`, `6`, and `4`. A factorial divisible by a power of `10` contributes nothing to the corresponding residue of the truncation sum.

## 2026-12-13 — Divisibility by a power of ten

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: If `5 * d ≤ T`, then `10^d` divides `T!`. For `T ≥ 5`, this applies with `d = digitLength T`. A factorial not divisible by `10^m` comes from a value less than `5 * m`.

## 2026-12-13 — Trailing zeros of a large leading factorial

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md`
- Summary: For `M ≥ 100`, `digitLength M ≤ M / 5`, so `10 ^ digitLength M` divides `M!`. A longer-trailing two-block palindromic residue then forces `T! = T`, hence `T = 1` or `T = 2`. The resulting forms of `M` make `M!` a power of `10` or twice a power of `10`, which cannot be divisible by `3`.

## 2026-12-13 — Three-block factorial residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md`
- Summary: A three-block witness satisfies `n = M! + U! + T!`. For `M ≥ 100`, the leading factorial vanishes modulo `10 ^ digitLength M`, so the low digits are determined by `U! + T!`. If both values are at least `5 * digitLength M`, both factorials vanish modulo that power of `10`. A middle value at most `4` has factorial at most `24`. For `M ≥ 12`, `1000 * M ^ 3 ≤ M!`.

## 2026-12-13 — Middle factorial sums

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`
- Summary: The middle factorial sum is the sum of the factorials of the middle blocks. If every middle value is at most `4`, that sum is at most `24` times the number of middle blocks. For each fixed exponent, a constant multiple of a power of `M` is at most `M!` once `M` is large enough.

## 2026-12-13 — Three-block trailing factorials

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/33-three-block-palindromic-base.md`
- Summary: A trailing value at least `15` has `10 ^ (T / 5)` dividing `T!`, and `T < 10 ^ (T / 5)`. A middle value at most `4` has factorial `1`, `2`, `6`, or `24`. The residue then forces the trailing value to equal that middle factorial, and the remaining case forces `10 ^ digitLength M` to divide `24!`.

## 2026-12-13 — Factorial growth against the equal-tail place value

- Source: `Research/sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md`
- Summary: For `M ≥ 1`, `10 ^ digitLength M ≤ 10 * M`. For `M ≥ 8`, `10 * (M + 1) ≤ (M - 1)!`, so `M!` is at least `(M + 1) * 10 ^ digitLength M`. A leading-largest witness is at least `M!`, while the prefix window places it below `(M + 1)` times the place value. When the tail length equals `digitLength M`, that comparison forces the leading value to be at most `7`.

## 2026-12-13 — Surviving factorials below the modulus

- Source: `Research/sessions/2026-12-13T2110-trailing-surviving-sum/examinations/03-below-modulus-constraints.md`
- Summary: Every surviving factorial is at most the surviving sum, and every factorial is at least `1`. A sum below the modulus therefore keeps each surviving factorial and the surviving count below the modulus. For digit length `1`, a surviving value is at most `4`, and a sum below `10` excludes `4! = 24`.

## 2026-12-13 — Trailing zeros and the zero remainder

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md`
- Summary: Remainder zero forces every block to have the leading value. For leading value at least `5`, `10^(M / 5)` divides `M!`, and the last block then contradicts that divisibility unless the leading value is at most `4`. If the place value divides `m * M!` and the leading value is at least `4`, a remainder below the place value is impossible, because `3` divides `(M - 1)!` and does not divide a power of `10`.

## 2026-12-13 — Trailing zeros and factorial divisibility

- Source: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/01-zero-counting.md`
- Summary: For `k ≥ 5`, the trailing-zero count of `k!` is the number of factors of `5`. A larger factorial is divisible by every smaller factorial, so `3! × 6!` and `3! × 12!` both divide `18!`. A repeated value contributes a multiple of its factorial.

## 2026-12-13 — Surviving factorial residues

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`
- Summary: Values at least `2` vanish modulo `2`, values at least `3` vanish modulo `3` and modulo `6`, values at least `4` vanish modulo `4` and modulo `8`, values at least `5` vanish modulo `5` and modulo `10`, and values at least `6` vanish modulo `9`. The remaining factorials determine the residue class.

## 2026-12-14 — Bushuev members near large factorials

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/08-bushuev-construction.md`
- Summary: A Bushuev member is `m! + r` for some `m` at least the construction threshold, with trailing-block value `m` and other blocks of length at most two. The constructed numbers are unbounded, so `bushuevMembers_infinite` holds.

## 2026-12-13 — Count residues of surviving values

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/08-other-finite-partitions.md`
- Summary: The counts of values `0` or `1`, `2`, `3`, and `4` determine the last digit. Their residues modulo `10`, `5`, `5`, and `5` give finitely many count-residue classes. A further bound on the counts would be needed to make a class finite.
