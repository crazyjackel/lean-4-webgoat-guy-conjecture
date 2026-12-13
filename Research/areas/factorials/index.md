# Area: factorials

## Scope

Factorial growth, gaps, and the contribution of block factorials to A182478 sums.

## Current understanding

- `(n + 1)! = (n + 1) * n!`.
- The gap between consecutive factorials grows for `n ≥ 1`.
- A dominant largest factorial constrains leading digits through multiples of that factorial.
- For leading value at least `2`, factorial comparison is value comparison, so every block value is at most the leading value.
- If the leading value is `1`, every other block value is `0` or `1`.
- A leading-largest witness is at least `M!`, because the leading block contributes `M!`.
- If the number equals its leading block, then `M = M!`, so the leading value is `1` or `2`.
- For leading value at least `2`, remainder factorials are at most `(M - 1)!`. For leading value at least `3`, remainder blocks whose value is not `M - 1` contribute at most `(M - 2)!`.
- The tighter packed bound charges those smaller factorials only against the leftover tail digits.
- For leading value `7`, three blocks of value `6` contribute `3 * 720`, and the leading block contributes `5040`.
- If the place value is at most twice `(M - 1)!`, a large remainder forces multiplicity one.
- The tighter packed bound is at most the tail length times `(M - 1)!`.
- Multiplicity at least `2` can occur with a large remainder only when the place value is larger than twice `(M - 1)!`.
- If the smaller factorials cannot reach the place value, a large remainder needs a block of value `M - 1`.
- The packed configuration of blocks of value `M - 1` and leftover blocks of value `M - 2` attains the tighter packed bound.
- Factorials of values at least `5` are divisible by `10`, and factorials of values at least `10` are divisible by `100`. Divisibility by a power of `10` passes to every larger factorial.
- For `T ≥ 5`, `10^(digitLength T)` divides `T!`. A surviving block for modulus `10^m` has value less than `5 * m`.
- Both edge classes share the last-digit residue from blocks of value less than `5`, and the last-two-digit residue from blocks of value less than `10`.
- A two-digit palindrome cannot equal a factorial sum of its one-block or two-block partitions.
- A one-digit block has factorial at most `9!`, so a one-digit-block member is at most `digitLength n * 9!`.
- The surviving factorial sum can grow with the number of blocks, so the relation between the trailing value and `digitReversal M` does not bound the palindromic leading value.
- A block of length at most `L` has factorial at most `(10 ^ L - 1)!`. For `M ≥ 7`, `100 * M ^ 2 ≤ M!`, which bounds short-trailing two-block palindromic leading values by `6`.
- For `M ≥ 12`, `1000 * M ^ 3 ≤ M!`, which bounds short three-block palindromic leading values by `11`. A value at most `4` has factorial at most `24`.
- For each fixed exponent `k` and coefficient `C`, `C * M ^ k ≤ M!` for all sufficiently large `M`. If every middle value is at most `4`, the middle factorial sum is at most `24` times the number of middle blocks.
- A one-block member equals `1` or `2`, because a single-block factorial sum equals the number itself.
- A next-highest pivot is a maximal factorial among the blocks other than one maximal index. Its factorial may equal the largest factorial when several blocks share the maximum.
- When the remainder is below the trailing place value, the leading value is the leading part of `m * M!`, or one more. A bound on that leading part is `LeadingPartBounded`.
- For `M ≥ 8`, `10 * (M + 1) ≤ (M - 1)!`. Together with `10 ^ digitLength M ≤ 10 * M`, this shows that a leading-largest witness whose tail length equals `digitLength M` cannot have leading value at least `8`.
- If the remainder is zero, every block has the leading value, and that leading value is at most `4`. For leading value at least `5`, `10^(M / 5)` divides `M!`. If the place value divides `m * M!` and the leading value is at least `4`, a remainder below the place value is impossible, because `3` divides `(M - 1)!` and does not divide a power of `10`.
- For the witness `145`, the surviving factorials at modulus `10` are `1!` and `4!`, and their sum is `25`. Every factorial is at least `1`, so a surviving sum is at least the number of surviving blocks. `4! = 24` is at least `10`.

## Examination links

- 2026-12-13T1102-a182478 / [02: Formalizable pivot statements](../../sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md)
- 2026-12-13T1615-leading-largest / [01: Leading-largest finiteness reduction](../../sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md)
- 2026-12-13T1615-leading-largest / [02: Remaining leading-largest conjectures](../../sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md)
- 2026-12-13T1633-leading-value / [01: Leading block prefix and digit length](../../sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md)
- 2026-12-13T1633-leading-value / [02: Leading-value bound attempt](../../sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md)
- 2026-12-13T1652-large-remainder / [01: Tail-length remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [03: Tighter packed bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md)
- 2026-12-13T1652-large-remainder / [04: Prefix-window bound on the leading value](../../sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md)
- 2026-12-13T1652-large-remainder / [05: Uniform residual cutoffs](../../sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md)
- 2026-12-13T1652-large-remainder / [06: Uniform fallback for the leading-value bound](../../sessions/2026-12-13T1652-large-remainder/examinations/06-uniform-leading-value-fallback.md)
- 2026-12-13T1652-large-remainder / [07: Middle-band hunt](../../sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md)
- 2026-12-13T1652-large-remainder / [08: Tightness of the tighter packed remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md)
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T1652-large-remainder / [12: Trailing-value reconstruction from the surviving sum](../../sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md)
- 2026-12-13T1652-large-remainder / [15: Edge-finiteness equivalence](../../sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md)
- 2026-12-13T1652-large-remainder / [16: Palindromic constraints and finite subclasses](../../sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md)
- 2026-12-13T1652-large-remainder / [19: Palindromic one-digit-block witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md)
- 2026-12-13T1652-large-remainder / [21: Trailing constraints on a palindromic leading value](../../sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md)
- 2026-12-13T1652-large-remainder / [22: Members with bounded block length](../../sessions/2026-12-13T1652-large-remainder/examinations/22-bounded-block-length.md)
- 2026-12-13T1652-large-remainder / [23: Two-block palindromic leading witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md)
- 2026-12-13T1652-large-remainder / [24: Longer-trailing two-block palindromic witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md)
- 2026-12-13T1652-large-remainder / [25: Two-block palindromic leading finiteness](../../sessions/2026-12-13T1652-large-remainder/examinations/25-two-block-palindromic-finite.md)
- 2026-12-13T1652-large-remainder / [26: Two-block palindromic leading emptiness](../../sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md)
- 2026-12-13T1652-large-remainder / [27: Three-block palindromic leading witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md)
- 2026-12-13T1652-large-remainder / [29: N-block induction from the three-block classes](../../sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md)
- 2026-12-13T1652-large-remainder / [31: Fixed palindromic block-count classes](../../sessions/2026-12-13T1652-large-remainder/examinations/31-palindromic-fixed-block-counts.md)
- 2026-12-13T2047-pivot-tree / [02: Existence of a pivot-tree step](../../sessions/2026-12-13T2047-pivot-tree/examinations/02-pivot-tree-step.md)
- 2026-12-13T2047-pivot-tree / [03: Pivot trees of the known middle-largest examples](../../sessions/2026-12-13T2047-pivot-tree/examinations/03-known-example-branching.md)
- 2026-12-13T2054-leading-value-bound / [01: Inputs required for the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md)
- 2026-12-13T2110-trailing-surviving-sum / [01: Below-modulus counterexample](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/01-below-modulus-counterexample.md)
- 2026-12-13T2110-trailing-surviving-sum / [03: Below-modulus constraints and the large-sum case](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/03-below-modulus-constraints.md)
- 2026-12-13T2104-palindrome-leading-bound / [02: Palindromic small-remainder leading values](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md)
- 2026-12-13T2036-nonpalindromic-leading / [04: Leading-part bound](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md)
