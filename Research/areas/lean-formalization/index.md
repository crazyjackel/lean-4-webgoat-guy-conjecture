# Area: lean-formalization

## Scope

Lean statements, definitions, proof structure, and formalization choices for A182478.

## Current understanding

- `Project/A182478.lean` defines membership, the set `seq`, and the finite-or-infinite statements.
- `finite_or_infinite` is proved.
- Unproved research claims are named `Prop`s.
- `Project/A182478/LeadingLargest.lean` proves fixed-leading-value finiteness and the implication from `LeadingValueBounded` to `LeadingLargestFinite`.
- `LeadingValueBounded` and `LargeRemainderImpossible` remain named `Prop`s.
- `Project/A182478/LeadingValue.lean` proves the prefix window and the quadratic digit-length bound.
- The remaining leading-value gap is recorded as `PrefixWindowBoundsLeadingValue`, `LargeRemainderCannotChangeLeadingDigits`, and `LeadingPartBounded`.
- `Project/A182478/LargeRemainder.lean` proves the tail-length remainder bound and the large-remainder exclusion for leading values `2` through `6`.
- `LargeRemainderCannotChangeLeadingDigits` follows from `LargeRemainderResidual`.
- Leading value `7` is excluded by `large_remainder_impossible_of_leading_seven`.
- `LargeRemainderResidualTight` implies `LargeRemainderResidual` and `LargeRemainderCannotChangeLeadingDigits`.
- `PrefixWindowBoundsLeadingValue` follows from `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded`. The bound itself is not proved.
- `LargeRemainderMiddleBand` implies `LargeRemainderResidualTight`.
- `LargeRemainderEventuallyImpossible` implies `PrefixWindowLargeRemainderBounded`.
- A bound on the leading part of `m * M!` implies `LeadingPartBounded`.
- `LargeRemainderMiddleBandTight` implies `LargeRemainderMiddleBand` and `LargeRemainderCannotChangeLeadingDigits`.
- `Project/A182478/PivotClass.lean` proves `RemainingAreMiddlePivot` and names the remaining infinite-construction classes.
- `Project/A182478/TrailingLargest.lean` proves fixed-trailing-value finiteness and the implication from `TrailingValueBounded` to `TrailingLargestFinite`.
- `TrailingValueBounded` and `TrailingModularBound` remain named `Prop`s.
- For trailing value at least `5`, the trailing value is recovered from the surviving factorial sum. The remaining claims are `TrailingSurvivingSumBelowModulus`, `TrailingSurvivingSumBounded`, and `TrailingSurvivingSumLarge`.
- `Project/A182478/EdgeLink.lean` proves the reversal transfer between the edge classes. `EdgeFinitenessEquivalent` and `PalindromicEdgeTransfer` remain named `Prop`s.
- `Project/A182478/Palindromic.lean` proves the finite palindromic subclasses. `PalindromicMembersFinite` remains a named `Prop`.
- The same module proves that palindromic leading-largest members are finite if and only if the members with leading value at least `10` are finite, and that one-digit-block members are finite.
- The same module links the palindromic value bounds on the symmetric subclass. `PalindromicValueBoundsEquivalent` remains a named `Prop`.
- The same module proves finiteness for bounded block length and for short-trailing two-block palindromic witnesses.
- The same module proves that `PalindromicTwoBlockLeadingMembers` is empty, and that several three-block palindromic subclasses are finite. `PalindromicThreeBlockLeadingValueBounded` remains a named `Prop`.
- The palindromic declarations now live under `Project/A182478/Palindromic/`. `Project/A182478/Palindromic/NBlock.lean` proves the n-block sum and residue lemmas, and proves finiteness of several n-block subclasses. `PalindromicNBlockLeadingValueBounded` remains a named `Prop`.
- `Project/A182478/Palindromic/BlockCount.lean` proves that a bounded block count and finite fixed-count classes imply palindromic finiteness. `PalindromicBlockCountBounded`, `PalindromicBlockCountFinite`, and `PalindromicBlockCountLeadingValueBounded` remain named `Prop`s.
- `Project/A182478/NonPalindromicLeading.lean` splits leading-largest members into palindromic and non-palindromic classes. If the palindromic class is finite, `LeadingLargestFinite` is equivalent to finiteness of the non-palindromic class. Non-palindromic finiteness follows from `NonPalindromicLeadingValueBounded`. `NonPalindromicLeadingPartBounded` and `NonPalindromicPrefixWindowLargeRemainderBounded` remain named `Prop`s.
- `Project/A182478/NonPalindromicTrailing.lean` splits trailing-largest members into palindromic and non-palindromic classes. If the palindromic class is finite, `TrailingLargestFinite` is equivalent to finiteness of the non-palindromic class. Non-palindromic finiteness follows from `NonPalindromicTrailingValueBounded`. `NonPalindromicTrailingModularBound` and the non-palindromic surviving-sum claims remain named `Prop`s.
- The same module proves finiteness of the non-palindromic trailing-largest subclasses with trailing-block length at most `L`, with a one-digit trailing block, and with every block of length at most `L`. `NonPalindromicTrailingValueBounded` remains unproved.
- `Project/A182478/PivotTree.lean` defines local pivots, children, pivot-tree depth, and the branching count. It proves that a middle-pivot witness has a tree step, that a next-highest pivot exists for lists of length at least two, and that the depth is at most the list length. `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain named `Prop`s.
- `Project/A182478/LeadingValueBound.lean` assembles `LeadingValueBounded` from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`. The assembly takes those inputs as hypotheses. From the bound it derives `LeadingLargestFinite`, the non-palindromic leading-largest claims, finiteness of the palindromic leading-largest subclass, and finiteness of the longer leading-largest class.
- The same module proves that `PalindromicLeadingValueBounded` and `NonPalindromicLeadingValueBounded` together imply `LeadingValueBounded`. It also bounds the palindromic small-remainder equal-tail case by `7`, and names `PalindromicLeadingPartBounded` and `PalindromicLeadingPartOtherTailBounded`.
- `Project/A182478/LeadingPart.lean` records the small-remainder leading-part intervals, proves that remainder zero implies leading value at most `4`, and proves that a short tail is impossible for leading value at least `5`. `LeadingPartPositiveRemainderBounded` remains a named `Prop`, and it implies `LeadingPartBounded`. The quotient-bound handoff lemmas apply the existing leading-value implications once a quotient bound is available. `LeadingPartBounded` is not claimed.
- `Project/A182478/TrailingSurvivingSum.lean` refutes `TrailingSurvivingSumBelowModulus` and the non-palindromic form with the witness `145`. It names the remaining bounds for trailing values at least `10`, and derives the trailing-value implications conditionally. `TrailingValueBounded` is not claimed.

## Examination links

- 2026-12-13T1054-skill-setup / [01: Current project state](../../sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md)
- 2026-12-13T1054-skill-setup / [02: Working mathematical target](../../sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md)
- 2026-12-13T1054-skill-verify / [01: Skill and Research layout](../../sessions/2026-12-13T1054-skill-verify/examinations/01-skill-layout.md)
- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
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
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T1652-large-remainder / [12: Trailing-value reconstruction from the surviving sum](../../sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md)
- 2026-12-13T1652-large-remainder / [13: Remaining surviving-sum cases](../../sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md)
- 2026-12-13T1652-large-remainder / [14: Reversal transfer between the edge classes](../../sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md)
- 2026-12-13T1652-large-remainder / [15: Edge-finiteness equivalence](../../sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md)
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
- 2026-12-13T1652-large-remainder / [28: Split of the palindromic module](../../sessions/2026-12-13T1652-large-remainder/examinations/28-palindromic-file-split.md)
- 2026-12-13T1652-large-remainder / [29: N-block induction from the three-block classes](../../sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md)
- 2026-12-13T1652-large-remainder / [30: Palindromic finiteness from finite block counts](../../sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md)
- 2026-12-13T1652-large-remainder / [31: Fixed palindromic block-count classes](../../sessions/2026-12-13T1652-large-remainder/examinations/31-palindromic-fixed-block-counts.md)
- 2026-12-13T2036-nonpalindromic-leading / [01: Non-palindromic leading-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md)
- 2026-12-13T2036-nonpalindromic-leading / [02: Non-palindromic trailing-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md)
- 2026-12-13T2036-nonpalindromic-leading / [03: Non-palindromic trailing-largest boundedness](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/03-nonpalindromic-trailing-bound.md)
- 2026-12-13T2047-pivot-tree / [01: Pivot-tree definitions](../../sessions/2026-12-13T2047-pivot-tree/examinations/01-pivot-tree-definitions.md)
- 2026-12-13T2047-pivot-tree / [02: Existence of a pivot-tree step](../../sessions/2026-12-13T2047-pivot-tree/examinations/02-pivot-tree-step.md)
- 2026-12-13T2054-leading-value-bound / [01: Inputs required for the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md)
- 2026-12-13T2054-leading-value-bound / [02: Assembly of the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/02-leading-value-assembly.md)
- 2026-12-13T2054-leading-value-bound / [03: Claims that follow from the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/03-leading-value-downstream.md)
- 2026-12-13T2110-trailing-surviving-sum / [01: Below-modulus counterexample](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/01-below-modulus-counterexample.md)
- 2026-12-13T2110-trailing-surviving-sum / [02: Reduction to trailing values at least 10](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/02-reduction-from-ten.md)
- 2026-12-13T2104-palindrome-leading-bound / [01: Split of the leading-value bound](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/01-palindromic-nonpalindromic-split.md)
- 2026-12-13T2104-palindrome-leading-bound / [02: Palindromic small-remainder leading values](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md)
- 2026-12-13T2104-palindrome-leading-bound / [03: Remaining non-palindromic half](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/03-nonpalindromic-half.md)
- 2026-12-13T2036-nonpalindromic-leading / [04: Leading-part bound](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md)
