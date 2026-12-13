# Area: combinatorics

## Scope

Digit partitions, block truncations, and counting arguments for A182478.

## Current understanding

- A182478 members are decimal strings split into contiguous blocks whose factorial sum recovers the number.
- Leading, trailing, and middle largest-block cases are the main combinatorial split.
- A truncation has at most as many blocks as the number has decimal digits.
- For a leading-largest witness with leading value at least `2`, the non-maximal blocks contribute a remainder of at most `(k - m) * (M - 1)!`.
- The leading block of a positive member is the canonical decimal representation of its value.
- A leading-largest witness with leading value `M ≥ 1` has digit length at most `2 * M^2 + 2`.
- Remainder blocks lie in the tail, so the remainder is at most the tail length times `(M - 1)!` when the leading value is at least `2`.
- Blocks of value `M - 1` occupy at least `digitLength (M - 1)` digits, which gives a packed remainder bound.
- The smaller factorials occupy only the leftover tail digits, which gives a tighter packed remainder bound.
- For leading value `7`, a remainder at least as large as the place value cannot occur. The remaining large-remainder comparison is `LargeRemainderResidualTight`.
- Short-tail and long-tail cutoffs apply for every leading value. The remaining comparison is `LargeRemainderMiddleBand`.
- The tail length of a leading-value witness is at least the digit length of `M!` minus the digit length of `M`. The remaining middle-band comparison is `LargeRemainderMiddleBandTight`.
- The tighter packed bound is attained by the packed configuration of blocks of value `M - 1` and leftover blocks of value `M - 2`.
- A member outside the leading-largest and trailing-largest classes has a middle-pivot witness. The equal-length leading-largest members are finite.
- Each fixed trailing-value slice is finite. Trailing-largest finiteness follows if the trailing block value is bounded.
- A single-block trailing-largest witness has trailing value at most `2`. The surviving factorial sum is at most the number of surviving blocks times `(5 * m - 1)!`.
- Block-order reversal swaps the two edge predicates. Palindromic witnesses with digit-palindromic blocks transfer between the edge classes. Single-block members belong to both classes.

## Examination links

- 2026-12-13T1054-skill-setup / [02: Working mathematical target](../../sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md)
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
- 2026-12-13T1652-large-remainder / [09: Remaining classes that could be infinite](../../sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md)
- 2026-12-13T1652-large-remainder / [10: Trailing-largest finiteness reduction](../../sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md)
- 2026-12-13T1652-large-remainder / [12: Trailing-value reconstruction from the surviving sum](../../sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md)
- 2026-12-13T1652-large-remainder / [13: Remaining surviving-sum cases](../../sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md)
- 2026-12-13T1652-large-remainder / [14: Reversal transfer between the edge classes](../../sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md)
