# Notes: combinatorics

## 2026-12-14 — Bushuev remainder bound for palindromic witnesses

- Source: `Research/sessions/2026-12-14T2313-palindromic-bushuev-zeros/examinations/03-conditional-finiteness.md`
- Summary: Every Bushuev tail block has length at most two, so the remainder is at most the digit length times `99!`. Together with the leading-zero condition, this bounds the members attached to each parameter once large zero runs are excluded by the unproved hypothesis.


## 2026-12-14 — Palindromic search from Bushuev ideas

- Source: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`
- Summary: Prescribed reversed ends and short-block covering can guide a search for palindromic block factorions. The Bushuev construction does not directly produce palindromic members.

## 2026-12-14 — Trailing placement of a large factorial

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`
- Summary: The formalized construction places `m` as the trailing block of a member near `m!`. The other blocks have length at most two, so the witness is trailing-largest for large `m`.

## 2026-12-14 — Bidirectional pivot construction

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/03-pivot-equation-maximal-classes.md`
- Summary: Ranking decides which blocks a factorial sum can afford. The leading interval and the trailing congruence constrain the digits of `n`. A chosen block is feasible only when the concatenation equals the factorial sum. The literature construction places the maximal value as the trailing block.

## 2026-12-14 — Leading-largest hierarchy constraints

- Source: `Research/sessions/2026-12-14T0218-leading-largest-hierarchy-constraints/examinations/01-leading-block-split.md`
- Summary: On a leading-largest witness, the leading multiplicity is one plus the later copies. The canonical leading block has padding `0`. These constraints do not bound the leading value.

## 2026-12-14 — Digit cost, padding, and side placement

- Source: `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/04-pivot-side-split.md`
- Summary: Recovered copies consume a minimum number of digits. Padding accounts for extra digits without changing the block value. A middle pivot splits each recovered multiplicity across the pivot block and its two sides. Digit positions remain free.

## 2026-12-14 — Side-sum subtraction and pivot-tree ranking

- Source: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/06-pivot-tree-link.md`
- Summary: Common block values cancel in the difference of two factorial sums. Ranking applies to leading-largest tails, trailing-largest prefixes, and middle-pivot sides. The hierarchy recovers dominated multiplicities and does not locate those blocks.


## 2026-12-13 — Middle-band large-remainder exclusions

- Source: `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/01-middle-band-discoveries.md`
- Summary: Written arguments exclude large remainders for leading values `8` through `12` and for `14`. The leading-value `13` argument compares digit counts of `1`. Leading values from `15` onward remain open. `LargeRemainderMiddleBandTight` is not claimed.


## 2026-12-13 — Finite members with block values at most 9

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`
- Summary: A witnessing truncation whose block values are all at most `9` satisfies `n ≤ digitLength n * 9!`, including padded blocks. Those members are finite. A member outside that class has a block of value at least `10` in every witnessing truncation. The intersections with the named categories and with each last-digit class of `seq` are finite.

## 2026-12-13 — Combination conjectures

- Source: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`
- Summary: Unverified combinations include even last digits for smallest-edge witnesses of value at least `2`, a palindromic leading-smallest value of at most `4`, a small-value reduction for maximal values at most `9`, equal block values when an edge is both largest and smallest, and the opposite mixed class.

## 2026-12-13 — Blocks of value less than 5

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/02-nonzero-last-digit.md`
- Summary: A witnessing truncation with no block of value less than `5` has small factorial sum `0`. A nonzero last digit therefore requires such a block. Last digit `0` does not by itself force such a block.

## 2026-12-13 — Leading-smallest and trailing-smallest witnesses

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`
- Summary: A smallest edge of value at least `2` forces every block value to be at least that edge value. On a two-block witness, leading-largest is equivalent to trailing-smallest, and leading-smallest is equivalent to trailing-largest. Mixed slices of fixed leading value are finite. Fixed smallest-value slices are not finite by the largest-slice argument.

## 2026-12-13 — Blocks below the survival threshold

- Source: `Research/sessions/2026-12-13T2134-prime-factorial-moduli/examinations/03-impossible-all-large.md`
- Summary: A trailing witness with trailing value at least `5` cannot have every block value at least the survival threshold for its digit length. Some block must stay below that threshold. The remaining trailing-value gap is a bound on witnesses that contain such a smaller block.

## 2026-12-13 — Leading-value bound assembly

- Source: `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/03-leading-value-downstream.md`
- Summary: A bound on the leading value of every leading-largest witness makes the leading-largest class finite. The same bound gives finiteness of the non-palindromic leading-largest class, the palindromic leading-largest subclass, and the longer leading-largest class. The bound itself remains open, pending `LeadingPartBounded` and `LargeRemainderMiddleBandTight`.

## 2026-12-13 — Pivot trees of middle-largest witnesses

- Source: `Research/sessions/2026-12-13T2047-pivot-tree/examinations/01-pivot-tree-definitions.md`
- Summary: A middle-pivot witness has at least three blocks, and both side sets are nonempty. A nonempty side set is leading-largest, trailing-largest, or middle-pivot. The children of a local pivot are strictly shorter than the parent, and the pivot-tree depth is at most the list length. `40585` does not branch at the root. `6402374184741226` branches, and its branches end at leading-largest, trailing-largest, or singleton sides. Depth and branching bounds remain named claims.

## 2026-12-13 — Non-palindromic trailing-largest boundedness

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/03-nonpalindromic-trailing-bound.md`
- Summary: A trailing block of length at most `L` has value less than `10 ^ L`, so the non-palindromic trailing-largest members with such a witness are finite. The one-digit trailing subclass is finite, and the subclass whose blocks all have length at most `L` is finite. Every block of a trailing-largest witness with trailing value at least `2` has value at most that trailing value. A uniform bound on the trailing value remains open.

## 2026-12-13 — Non-palindromic trailing-largest split

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md`
- Summary: Trailing-largest members split into palindromic and non-palindromic classes. A single-block trailing-largest witness forces the member to be `1` or `2`, so the non-palindromic single-block case is empty. Non-palindromic slices of trailing value at most `1` are empty. Non-palindromic finiteness follows from a bound on the non-palindromic trailing value, and that bound follows from the surviving-sum cases.

## 2026-12-13 — Non-palindromic leading-largest split

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md`
- Summary: Leading-largest members split into palindromic and non-palindromic classes. Equal-length non-palindromic leading-largest members are empty. Non-palindromic finiteness follows from a bound on the non-palindromic leading value, and that bound follows from the small-remainder and large-remainder bounds.

## 2026-12-13 — Bounded block length

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/22-bounded-block-length.md`
- Summary: A witness whose blocks all have length at most `L` satisfies `n ≤ digitLength n * (10 ^ L - 1)!`, so those members are finite. The palindromic subclass is finite, and the leading value of such a witness is less than `10 ^ L`.

## 2026-12-13 — Two-block palindromic witnesses

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md`
- Summary: A two-block palindromic leading-largest witness satisfies `n = M! + T!`. If the trailing block is at most as long as the leading block, then `M ≤ 6`, and those members are finite. Equal-length two-block witnesses have trailing value `digitReversal M` and the same bound.

## 2026-12-13 — Palindromic value-bound link

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/20-palindromic-value-bound-link.md`
- Summary: Symmetric digit-palindromic witnesses transfer a bound on the palindromic trailing value to a bound on the leading value, and conversely. Palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite.

## 2026-12-13 — Palindromic trailing length

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md`
- Summary: A trailing block of nonzero value is at least as long as the digit length of that value, and at most as long as the number. A palindromic leading-largest witness with leading value `M ≥ 1` has trailing block length at most `2 * M^2 + 2`. A single-block witness, and a witness whose leading block is the whole number, have leading value at most `2`.

## 2026-12-13 — Palindromic one-digit blocks

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md`
- Summary: Members with a one-digit-block witness satisfy `n ≤ digitLength n * 9!`, so they form a finite set. Palindromic one-digit-block witnesses transfer between the leading-largest and trailing-largest classes.

## 2026-12-13 — Palindromic members

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`
- Summary: Palindromic members of each fixed digit length are finite. Digit length `1` gives exactly `1` and `2`, and there is no two-digit palindromic member. Symmetric digit-palindromic blocks make the first and last blocks equal.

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

## 2026-12-13 — Two-block palindromic leading members

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/25-two-block-palindromic-finite.md`
- Summary: A short-trailing two-block palindromic leading-largest witness has leading value at most `6`. A longer-trailing witness has leading value at most `99`. Every two-block palindromic leading-largest member therefore has leading value at most `99`, and those members are finite. Witnesses with at least three blocks remain outside this bound.

## 2026-12-13 — Two-block emptiness and three-block subclasses

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md`
- Summary: Palindromic two-block leading-largest members are empty. A three-block palindromic leading-largest witness satisfies `n = M! + U! + T!`. Short middle and trailing blocks give leading value at most `11`. A middle value at most `4`, together with trailing length `digitLength M` and the corresponding divisibility when `M ≥ 100`, gives leading value at most `99`. A trailing block at least as long as the leading block, with both middle and trailing values at most `4`, also gives leading value at most `99`. The whole three-block class is finite if `PalindromicThreeBlockLeadingValueBounded` holds. Witnesses with at least four blocks remain outside this result.

## 2026-12-13 — N-block palindromic subclasses

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`
- Summary: An n-block palindromic leading-largest witness satisfies `n = M! + middleFactorialSum middle + T!`. For each fixed block count, short-length witnesses have bounded leading value and form a finite set. Small-middle witnesses with at most `41` middle blocks have leading value at most `99` and are finite. Long-trailing small-value witnesses with at most `40` middle blocks have leading value at most `99` and are finite. The whole n-block class is finite if `PalindromicNBlockLeadingValueBounded` holds.

## 2026-12-13 — Palindromic block counts

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md`
- Summary: If the block count of a witnessing truncation is bounded and each fixed block-count class is finite, then the palindromic members are finite. The same conclusion follows if only finitely many block counts occur and each occurring class is finite. Block count `0` is empty, and block count `1` is finite.

## 2026-12-13 — Palindrome links to the leading-value bound

- Source: `Research/sessions/2026-12-13T2104-palindrome-leading-bound/examinations/01-palindromic-nonpalindromic-split.md`
- Summary: A leading-largest witness is either a palindrome or not. The palindromic and non-palindromic leading-value bounds therefore imply `LeadingValueBounded`, with bound equal to the maximum of the two bounds. A palindromic small-remainder witness whose tail length equals the leading-block length has leading value at most `7`. The remaining non-palindromic half is `NonPalindromicLeadingValueBounded`. The global bound is not claimed.

## 2026-12-13 — Trailing values at most 9

- Source: `Research/sessions/2026-12-13T2110-trailing-surviving-sum/examinations/02-reduction-from-ten.md`
- Summary: A trailing value at most `9` is already bounded by `9`. The remaining surviving-sum bounds are the below-modulus sums for trailing values at least `10`, and the large-sum case for those same values. Those two bounds imply the trailing-value bound, which is not claimed.

## 2026-12-13 — Small-remainder leading part

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md`
- Summary: When the remainder is below the place value, the leading part of `m * M!` is `M` or `M - 1`, and the corresponding quotient intervals hold. Remainder zero implies leading value at most `4`. A small remainder with leading value at least `5` and tail length at most `M / 5` is impossible. The positive-remainder bound remains open, so `LeadingPartBounded` is not claimed.

## 2026-12-13 — Zeros and side-sum subtraction

- Source: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/03-side-sum-subtraction.md`
- Summary: A padding zero preserves the block value, as `02` does for value `2`. On `6402374184741226`, the two sides share `6` once, `4` twice, `7` once, and `2` once. After `3!` is removed from the left and `12!` is removed from the right, both side sums equal `5810`.

## 2026-12-13 — Count classes of surviving values

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`
- Summary: The counts of values `0` or `1`, `2`, `3`, `4`, and `5` are limited by the residue class of the member. The classes constrain those counts and do not bound them.

## 2026-12-14 — Class facts under Workspace

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/10-workspace-folder-layout.md`
- Summary: Facts used by several constructions sit in `Project/Workspace/Common`, `Pivot`, `Edge`, `Modular`, and `Intersections`. Facts for one construction sit in the matching class folder.

## 2026-12-14 — Named block-factorion constructions

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/09-named-constructions-remainder.md`
- Summary: The named constructions are factorion, single-block, small-value, leading-largest, trailing-largest, middle-pivot, centered-pivot, palindromic, bidirectional pivot, and Bushuev. Exclusion of the Bushuev family is by the absence of a Bushuev witness, because a member may have more than one witness.

## 2026-12-13 — Finite partitions for bounding

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/08-other-finite-partitions.md`
- Summary: Residue classes, last-two-digit classes, first-digit classes, and count-residue classes split a category into finitely many pieces. A partition helps bounding when its slices constrain a value, a length, or a count. Digit length modulo a fixed modulus gives finitely many classes that still contain members of unbounded size.
