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
- Palindromic members of each fixed digit length are finite. There is no two-digit palindromic member.
- Palindromic leading-largest members are finite if and only if the members with leading value at least `10` are finite. One-digit-block members are finite.
- On the symmetric palindromic subclass, a bound on either the leading value or the trailing value gives a bound on the other. Palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite.
- A palindromic leading-largest witness with leading value `M ≥ 1` has trailing block length at most `2 * M^2 + 2`. A single-block witness has leading value at most `2`.
- Members whose blocks have length at most `L` are finite. A short-trailing two-block palindromic leading-largest witness has leading value at most `6`, and those members are finite.
- Two-block palindromic leading-largest members are empty. Three-block palindromic leading-largest members with short middle and trailing blocks have leading value at most `11` and are finite.
- For each fixed block count, short-length palindromic leading-largest members are finite. Small-middle witnesses with at most `41` middle blocks are finite, and long-trailing small-value witnesses with at most `40` middle blocks are finite.
- Palindromic members are finite if the block count is bounded and each fixed block-count class is finite. Block count `0` is empty, and block count `1` is finite.
- Leading-largest members split into palindromic and non-palindromic classes. Equal-length non-palindromic leading-largest members are empty, and non-palindromic leading-largest finiteness follows from a bound on the non-palindromic leading value.
- Trailing-largest members split into palindromic and non-palindromic classes. Single-block non-palindromic trailing-largest members are empty, non-palindromic slices of trailing value at most `1` are empty, and non-palindromic trailing-largest finiteness follows from a bound on the non-palindromic trailing value.
- Non-palindromic trailing-largest members with a trailing block of length at most `L` are finite. The one-digit trailing subclass is finite, and the subclass whose blocks all have length at most `L` is finite. A uniform bound on the trailing value remains open.
- A middle-pivot witness has a pivot tree. Both side sets are nonempty, and each nonempty side set is leading-largest, trailing-largest, or middle-pivot. The depth of one witness is at most its block count. `40585` does not branch at the root, and `6402374184741226` branches.
- `LeadingValueBounded` follows from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`. The bound is not proved. If it holds, the leading-largest class, the non-palindromic leading-largest class, the palindromic leading-largest subclass, and the longer leading-largest class are finite.
- `LeadingValueBounded` is equivalent to the conjunction of `PalindromicLeadingValueBounded` and `NonPalindromicLeadingValueBounded`. A palindromic small-remainder witness whose tail length equals the leading-block length has leading value at most `7`. The remaining non-palindromic half is `NonPalindromicLeadingValueBounded`.
- When the remainder is below the place value, the leading part of `m * M!` is `M` or `M - 1`. Remainder zero implies leading value at most `4`. A small remainder with leading value at least `5` and tail length at most `M / 5` is impossible. The positive-remainder bound remains open, so `LeadingPartBounded` is not claimed.
- Trailing values at most `9` are bounded by `9`. A below-modulus surviving sum keeps the surviving count below the modulus. The trailing-value bound remains open.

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
- 2026-12-13T1652-large-remainder / [16: Palindromic constraints and finite subclasses](../../sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md)
- 2026-12-13T1652-large-remainder / [17: Palindromic finiteness reduction](../../sessions/2026-12-13T1652-large-remainder/examinations/17-palindromic-finiteness-reduction.md)
- 2026-12-13T1652-large-remainder / [18: Palindromic leading-value constraints](../../sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md)
- 2026-12-13T1652-large-remainder / [19: Palindromic one-digit-block witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md)
- 2026-12-13T1652-large-remainder / [20: Palindromic leading and trailing value-bound link](../../sessions/2026-12-13T1652-large-remainder/examinations/20-palindromic-value-bound-link.md)
- 2026-12-13T1652-large-remainder / [21: Trailing constraints on a palindromic leading value](../../sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md)
- 2026-12-13T1652-large-remainder / [22: Members with bounded block length](../../sessions/2026-12-13T1652-large-remainder/examinations/22-bounded-block-length.md)
- 2026-12-13T1652-large-remainder / [23: Two-block palindromic leading witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md)
- 2026-12-13T1652-large-remainder / [24: Longer-trailing two-block palindromic witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md)
- 2026-12-13T1652-large-remainder / [25: Two-block palindromic leading finiteness](../../sessions/2026-12-13T1652-large-remainder/examinations/25-two-block-palindromic-finite.md)
- 2026-12-13T1652-large-remainder / [26: Two-block palindromic leading emptiness](../../sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md)
- 2026-12-13T1652-large-remainder / [27: Three-block palindromic leading witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md)
- 2026-12-13T1652-large-remainder / [29: N-block induction from the three-block classes](../../sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md)
- 2026-12-13T1652-large-remainder / [30: Palindromic finiteness from finite block counts](../../sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md)
- 2026-12-13T1652-large-remainder / [31: Fixed palindromic block-count classes](../../sessions/2026-12-13T1652-large-remainder/examinations/31-palindromic-fixed-block-counts.md)
- 2026-12-13T2036-nonpalindromic-leading / [01: Non-palindromic leading-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md)
- 2026-12-13T2036-nonpalindromic-leading / [02: Non-palindromic trailing-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md)
- 2026-12-13T2036-nonpalindromic-leading / [03: Non-palindromic trailing-largest boundedness](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/03-nonpalindromic-trailing-bound.md)
- 2026-12-13T1652-large-remainder / [32: Two-block palindromic base](../../sessions/2026-12-13T1652-large-remainder/examinations/32-two-block-palindromic-base.md)
- 2026-12-13T1652-large-remainder / [33: Three-block palindromic base](../../sessions/2026-12-13T1652-large-remainder/examinations/33-three-block-palindromic-base.md)
- 2026-12-13T1652-large-remainder / [34: Block-count induction from the two-block and three-block bases](../../sessions/2026-12-13T1652-large-remainder/examinations/34-block-count-induction-bases.md)
- 2026-12-13T2047-pivot-tree / [01: Pivot-tree definitions](../../sessions/2026-12-13T2047-pivot-tree/examinations/01-pivot-tree-definitions.md)
- 2026-12-13T2047-pivot-tree / [02: Existence of a pivot-tree step](../../sessions/2026-12-13T2047-pivot-tree/examinations/02-pivot-tree-step.md)
- 2026-12-13T2047-pivot-tree / [03: Pivot trees of the known middle-largest examples](../../sessions/2026-12-13T2047-pivot-tree/examinations/03-known-example-branching.md)
- 2026-12-13T2054-leading-value-bound / [02: Assembly of the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/02-leading-value-assembly.md)
- 2026-12-13T2054-leading-value-bound / [03: Claims that follow from the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/03-leading-value-downstream.md)
- 2026-12-13T2104-palindrome-leading-bound / [01: Split of the leading-value bound](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/01-palindromic-nonpalindromic-split.md)
- 2026-12-13T2104-palindrome-leading-bound / [02: Palindromic small-remainder leading values](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md)
- 2026-12-13T2104-palindrome-leading-bound / [03: Remaining non-palindromic half](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/03-nonpalindromic-half.md)
- 2026-12-13T2110-trailing-surviving-sum / [02: Reduction to trailing values at least 10](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/02-reduction-from-ten.md)
- 2026-12-13T2110-trailing-surviving-sum / [03: Below-modulus constraints and the large-sum case](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/03-below-modulus-constraints.md)
- 2026-12-13T2036-nonpalindromic-leading / [04: Leading-part bound](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md)
