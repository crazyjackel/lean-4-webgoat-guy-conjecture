# Notes: combinatorics

## 2026-12-13 — Edge reversal

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md`
- Summary: Reversing the block order preserves the factorial sum and swaps leading-largest witnesses with trailing-largest witnesses. Palindromic witnesses whose blocks are digit palindromes transfer between the two edge classes. Single-block members belong to both classes and equal `1` or `2`.

## 2026-12-13 — Block partitions

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md`
- Summary: A182478 is a combinatorial condition on contiguous decimal blocks. Later notes should track leading-largest, trailing-largest, and middle-pivot truncations.

## 2026-12-13 — Leading-largest block counts

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md`
- Summary: The number of blocks is at most the decimal length. A leading-largest witness reconstructs as `m * M! + R`, with a proved remainder bound and weak dominance inequalities when the leading value is at least `2`. The block count can still grow with `M`, so those inequalities do not by themselves bound the leading value.

## 2026-12-13 — Canonical leading blocks

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md`
- Summary: A positive leading block starts with a nonzero digit and equals the canonical decimal digits of its value. The leading block length is therefore the digit length of that value, and the remaining digits form the tail of the prefix window.

## 2026-12-13 — Tail remainder blocks

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: Remainder blocks lie in the tail of a leading-largest witness. Their factorials are bounded by the tail length times `(M - 1)!`, and more tightly by packing blocks of value `M - 1`. The remaining large-remainder comparison is `LargeRemainderResidual`.

## 2026-12-13 — Leftover-digit packing

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: Smaller remainder factorials occupy only the tail digits left after the blocks of value `M - 1`. That tighter packed bound, together with the remainder forced by the prefix window, excludes leading value `7`. The remaining comparison is `LargeRemainderResidualTight`.

## 2026-12-13 — Longer-than-block leading values

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md`
- Summary: A bound on longer witnesses splits into the case where the remainder is below the place value and the case where it reaches the place value. The prefix identity identifies the leading digits and does not by itself bound the leading value.

## 2026-12-13 — Uniform tail cutoffs

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: A short tail puts the prefix window below `M!`. A long tail puts `t * (M - 1)!` below the place value. A large remainder therefore has tail length in the middle band, for every leading value in the range of those comparisons.

## 2026-12-13 — Eventual large-remainder exclusion

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/06-uniform-leading-value-fallback.md`
- Summary: If large remainders cannot occur from some leading value onward, the large-remainder side of the longer-than-block case is bounded. The middle-band claim remains the uniform gap.

## 2026-12-13 — Middle-band bounds

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: A leading-value witness has tail length at least the digit length of `M!` minus the digit length of `M`. A large remainder bounds the multiplicity and places the remainder in an interval between the place value and the tighter packed bound. The remaining comparison is `LargeRemainderMiddleBandTight`.

## 2026-12-13 — Packed remainder tightness

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md`
- Summary: The tighter packed bound is attained by `t / d` blocks of value `M - 1` and leftover blocks of value `M - 2`. Equality with the bound leaves the leftover term as the remaining slack above the leading packed term.

## 2026-12-13 — Pivot classification

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`
- Summary: A maximal block is leading, trailing, or interior. Members outside both edge classes have a middle pivot. The classes that could still be infinite are the longer leading-largest members, the trailing-largest members that are not leading-largest, and the middle-pivot members outside both edge classes.

## 2026-12-13 — Trailing-largest slices

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`
- Summary: A trailing-largest witness with trailing value `T` has sum at most the digit length times `T!`. Each fixed trailing-value slice is therefore finite. Trailing values `0` and `1` give finite slices. The remaining gap is a bound on the trailing value.

## 2026-12-13 — Surviving blocks

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: A single-block trailing-largest witness has trailing value at most `2`. Surviving blocks for modulus `10^m` have value less than `5 * m`, and their factorial sum is at most the number of surviving blocks times `(5 * m - 1)!`.
