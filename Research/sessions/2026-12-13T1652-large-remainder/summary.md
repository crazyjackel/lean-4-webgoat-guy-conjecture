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
