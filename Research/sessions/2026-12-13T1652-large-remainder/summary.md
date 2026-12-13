# Session summary: 2026-12-13T1652-large-remainder

## Examinations

- [01: Tail-length remainder bound](examinations/01-tail-remainder-bound.md) — the remainder is at most the tail length times `(M - 1)!`, and large remainders are impossible for leading values `2` through `6`
- [02: Packed remainder bound and residual comparison](examinations/02-packed-remainder-residual.md) — digit packing bounds the remainder, and the remaining comparison is `LargeRemainderResidual`
- [03: Tighter packed bound and residual comparison](examinations/03-tight-packed-residual.md) — leftover-digit packing and the forced remainder comparison close leading value `7`, and the remaining cases are `LargeRemainderResidualTight`
- [04: Prefix-window bound on the leading value](examinations/04-prefix-window-bound.md) — the longer-than-block bound follows from the small-remainder and large-remainder bounds, and it is not established by the current proved facts
- [05: Uniform residual cutoffs](examinations/05-uniform-residual-cutoffs.md) — short-tail, long-tail, and multiplicity comparisons apply for every leading value, and the remaining claim is `LargeRemainderMiddleBand`
- [06: Uniform fallback for the leading-value bound](examinations/06-uniform-leading-value-fallback.md) — eventual exclusion of large remainders bounds the large-remainder side, and the leading-part bound follows from a bound on the leading part of `m * M!`
- [07: Middle-band hunt](examinations/07-middle-band-hunt.md) — the tail-length lower bound, the multiplicity bounds, and the remainder interval reduce the middle band to `LargeRemainderMiddleBandTight`
- [08: Tightness of the tighter packed remainder bound](examinations/08-remainder-tightness.md) — the tighter packed bound is attained by the packed configuration, and equality with the bound leaves the leftover term as the remaining slack
- [09: Remaining classes that could be infinite](examinations/09-remaining-infinite-class.md) — `RemainingAreMiddlePivot` is proved, and an infinite sequence forces one of the named remaining classes to be infinite
- [10: Trailing-largest finiteness reduction](examinations/10-trailing-largest-reduction.md) — each fixed trailing-value slice is finite, and `TrailingValueBounded` implies `TrailingLargestFinite`
- [11: Trailing digits and factorial modularity](examinations/11-trailing-modular-constraints.md) — the trailing value equals `n % 10^L`, and the surviving factorial sum determines the trailing residue
- [12: Trailing-value reconstruction from the surviving sum](examinations/12-trailing-modular-reconstruction.md) — for trailing value at least `5`, the trailing value is recovered from the surviving factorial sum
- [13: Remaining surviving-sum cases](examinations/13-trailing-surviving-sum-cases.md) — a bound on the surviving-sum cases implies `TrailingModularBound`
- [14: Reversal transfer between the edge classes](examinations/14-edge-reversal-transfer.md) — block reversal swaps the two largest-block predicates, and palindromic digit-palindrome witnesses transfer between the edge classes
- [15: Edge-finiteness equivalence](examinations/15-edge-finiteness-equivalence.md) — both edge classes share the last-digit and last-two-digit residues, and `EdgeFinitenessEquivalent` remains a named claim
- [16: Palindromic constraints and finite subclasses](examinations/16-palindromic-constraints.md) — palindromic members of each fixed digit length and each fixed edge value are finite
- [17: Palindromic finiteness reduction](examinations/17-palindromic-finiteness-reduction.md) — palindromic edge finiteness follows from a bound on the leading value or the trailing value
- [18: Palindromic leading-value constraints](examinations/18-palindromic-leading-constraints.md) — palindromic leading-largest members are finite if and only if the members with leading value at least `10` are finite
- [19: Palindromic one-digit-block witnesses](examinations/19-palindromic-one-digit-blocks.md) — one-digit-block members are finite, and palindromic one-digit-block witnesses transfer between the edge classes
- [20: Palindromic leading and trailing value-bound link](examinations/20-palindromic-value-bound-link.md) — the palindromic leading and trailing value bounds transfer on the symmetric subclass
- [21: Trailing constraints on a palindromic leading value](examinations/21-palindromic-trailing-constraints.md) — trailing length and modular constraints relate `T` to `digitReversal M`, and they do not bound `M ≥ 10`
- [22: Members with bounded block length](examinations/22-bounded-block-length.md) — members whose blocks have length at most `L` are finite
- [23: Two-block palindromic leading witnesses](examinations/23-two-block-palindromic.md) — short-trailing two-block palindromic witnesses have leading value at most `6` and form a finite set
- [24: Longer-trailing two-block palindromic witnesses](examinations/24-long-trailing-two-block.md) — longer-trailing two-block palindromic witnesses have leading value at most `99` and form a finite set
- [25: Two-block palindromic leading finiteness](examinations/25-two-block-palindromic-finite.md) — every two-block palindromic leading-largest member has leading value at most `99`, and those members are finite
- [26: Two-block palindromic leading emptiness](examinations/26-two-block-palindromic-empty.md) — palindromic two-block leading-largest members are empty
- [27: Three-block palindromic leading witnesses](examinations/27-three-block-palindromic.md) — three-block sum and residue constraints are proved, and several three-block subclasses are finite
- [28: Split of the palindromic module](examinations/28-palindromic-file-split.md) — the palindromic declarations are split into modules under 2500 lines
- [29: N-block induction from the three-block classes](examinations/29-nblock-palindromic-induction.md) — the three-block estimates extend by induction on the middle blocks, and several n-block subclasses are finite
- [30: Palindromic finiteness from finite block counts](examinations/30-palindromic-block-count-implication.md) — palindromic members are finite if the block count is bounded and each fixed block-count class is finite
- [31: Fixed palindromic block-count classes](examinations/31-palindromic-fixed-block-counts.md) — block count `0` is empty, block count `1` is finite, and each fixed-count leading-largest class is finite if its leading values are bounded
- [32: Two-block palindromic base](examinations/32-two-block-palindromic-base.md) — palindromic members with a two-block witness are empty, and the per-count leading-value bound holds for block counts `0`, `1`, and `2`
- [33: Three-block palindromic base](examinations/33-three-block-palindromic-base.md) — several three-block length classes have bounded leading value, and the remaining length classes stay named
- [34: Block-count induction from the two-block and three-block bases](examinations/34-block-count-induction-bases.md) — small-middle witnesses whose factorial sum stays below the modulus have leading value at most `99`

## Areas touched

- combinatorics
- factorials
- number-theory
- lean-formalization
- computation
- mathlib

## Ideas

- Large remainder impossible
- Large remainder residual
- Large remainder middle band
- Large remainder middle-band tight
- Remaining infinite class
- Trailing-largest members are finite
- Trailing value bounded
- Trailing modular bound
- Trailing surviving-sum cases
- Edge finiteness link
- Palindromic block-factorion finiteness
- Middle-pivot remainder
- Prefix window bound
- Prefix-window large remainder bound
- Leading part bounded

## Carry forward

- `LargeRemainderCannotChangeLeadingDigits` follows from `LargeRemainderMiddleBandTight`.
- A leading-value witness has tail length at least the digit length of `M!` minus the digit length of `M`.
- A large remainder bounds the multiplicity by the place value, the window, and the digit length.
- Multiplicity at least `2` requires the place value to exceed twice `(M - 1)!`.
- `LeadingValueBounded` and `LeadingLargestFinite` remain open.
- The tighter packed bound is attained by the packed configuration of blocks of value `M - 1` and leftover blocks of value `M - 2`.
- If `seq` is infinite, then the longer leading-largest members, the trailing-largest members that are not leading-largest, or the middle-pivot members outside both edge classes are infinite.
- `TrailingLargestFinite` follows from `TrailingValueBounded`. The trailing value equals `n % 10^L`, and the surviving factorial sum determines the trailing residue.
- `TrailingValueBounded` and `TrailingModularBound` remain open.
- For trailing value at least `5`, the trailing value equals the surviving sum when that sum is below `10^(digitLength T)`.
- `TrailingSurvivingSumBelowModulus`, `TrailingSurvivingSumBounded`, and `TrailingSurvivingSumLarge` remain open.
- Block-order reversal preserves the factorial sum and swaps leading-largest witnesses with trailing-largest witnesses. Digit reversal changes the number unless the digits form a palindrome.
- Palindromic witnesses whose blocks are digit palindromes transfer between the edge classes. Single-block members belong to both classes and equal `1` or `2`.
- Both edge classes share the last-digit residue from blocks of value less than `5`, and the last-two-digit residue from blocks of value less than `10`.
- `EdgeFinitenessEquivalent` and `PalindromicEdgeTransfer` remain open. `LeadingLargestFinite` and `TrailingLargestFinite` remain open.
- Palindromic members of each fixed digit length are finite. Digit length `1` gives exactly `1` and `2`, and there is no two-digit palindromic member.
- Palindromic leading-largest members are finite if `PalindromicLeadingValueBounded` holds. Palindromic trailing-largest members are finite if `PalindromicTrailingValueBounded` holds.
- `PalindromicMembersFinite` follows from `PalindromicDigitLengthBounded`. Both claims remain open.
- Palindromic leading-largest members are finite if and only if the members with leading value at least `10` are finite. The last digit equals the first digit of `M`.
- Members with a one-digit-block witness are finite. Palindromic one-digit-block witnesses transfer between the edge classes.
- On the symmetric palindromic subclass, a bound on either the leading value or the trailing value gives a bound on the other.
- Palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite.
- Trailing length and modular constraints relate the trailing value to `digitReversal M`. They do not bound palindromic leading values at least `10`.
- `PalindromicValueBoundsEquivalent`, `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, and `PalindromicMembersFinite` remain open.
- Members whose blocks have length at most `L` are finite, and the palindromic subclass is finite.
- A two-block palindromic leading-largest witness whose trailing block is at most as long as the leading block has leading value at most `6`, and those members are finite.
- Equal-length two-block palindromic leading-largest witnesses have trailing value `digitReversal M` and leading value at most `6`.
- A longer-trailing two-block palindromic leading-largest witness has leading value at most `99`, and those members are finite.
- Every two-block palindromic leading-largest member has leading value at most `99`, and `PalindromicTwoBlockLeadingMembers` is finite.
- Witnesses with at least three blocks remain outside this bound. `PalindromicMembersFinite` remains open.
- `PalindromicTwoBlockLeadingMembers` is empty, and the short-trailing, equal-length, and long-trailing subclasses are empty.
- A three-block palindromic leading-largest witness satisfies `n = M! + U! + T!`, has `M ≥ 2`, and satisfies `n ≤ 3 * M!`.
- Three-block palindromic leading-largest members with middle and trailing blocks at most as long as the leading block have leading value at most `11` and are finite.
- Three-block members with middle value at most `4`, trailing length `digitLength M`, and the corresponding middle-factorial divisibility when `M ≥ 100`, have leading value at most `99` and are finite.
- Three-block members whose trailing block is at least as long as the leading block and whose middle and trailing values are both at most `4` have leading value at most `99` and are finite.
- Finiteness of `PalindromicThreeBlockLeadingMembers` follows from `PalindromicThreeBlockLeadingValueBounded`, which remains unproved.
- Witnesses with at least four blocks remain outside the three-block result. The next step is the n-block case.
- The palindromic declarations are split into modules under `Project/A182478/Palindromic/`.
- The three-block theorems do not reduce a longer witness to a three-block witness. The same estimates extend by induction on the middle blocks.
- An n-block palindromic leading-largest witness satisfies `n = M! + middleFactorialSum middle + T!`.
- For each fixed block count, short-length palindromic leading-largest members are finite.
- Small-middle witnesses with at most `41` middle blocks have leading value at most `99` and are finite.
- Long-trailing small-value witnesses with at most `40` middle blocks have leading value at most `99` and are finite.
- Finiteness of `PalindromicNBlockLeadingMembers` follows from `PalindromicNBlockLeadingValueBounded`, which remains unproved.
- A finite bound for each fixed block count does not give finiteness of the union over all block counts.
- Palindromic members are finite if the block count is bounded and each fixed block-count class is finite.
- The same conclusion follows if only finitely many block counts occur and each occurring class is finite.
- `PalindromicMembersOfBlockCount 0` is empty, and `PalindromicMembersOfBlockCount 1` is finite.
- A two-block palindromic leading-largest witness is impossible. That does not empty `PalindromicMembersOfBlockCount 2`.
- If `PalindromicBlockCountLeadingValueBounded k` holds for every `k`, every fixed-count leading-largest palindromic class is finite.
- `PalindromicBlockCountBounded`, `PalindromicBlockCountFinite`, and `PalindromicMembersFinite` remain open.
- Palindromic members with a two-block witness are empty, and `PalindromicMembersOfBlockCount 2` is empty and finite.
- `PalindromicBlockCountLeadingValueBounded` holds for block counts `0`, `1`, and `2`.
- A three-block leading-largest witness whose trailing block is at least as long as the leading block and whose trailing value is at least `5` has leading value at most `9999`.
- `PalindromicThreeBlockLeadingValueBounded` follows from `PalindromicThreeBlockRemainingLengthValueBounded`, which remains unproved.
- Small-middle witnesses whose middle factorial sum stays below the modulus have leading value at most `99`.
- `PalindromicSmallMiddleManyBlocksValueBounded` and `PalindromicBlockCountLeadingFinite` remain unproved.
