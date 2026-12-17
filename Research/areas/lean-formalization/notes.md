# Notes: lean-formalization

## 2026-12-14 — Palindromic Bushuev zero-run module

- Source: `Research/sessions/2026-12-14T2313-palindromic-bushuev-zeros/examinations/03-conditional-finiteness.md`
- Summary: `Project/Workspace/Palindromic/BushuevZeros.lean` formalizes the trailing-zero count as `factorialTrailingZeros`, the leading-zero run, the approximation forms, the Bushuev remainder bound, and the conditional finiteness theorems. `FactorialLeadingZeroRunSublinear` is a named unproved hypothesis. The new theorems use only `propext`, `Classical.choice`, and `Quot.sound`.


## 2026-12-14 — Palindromic Bushuev last-digit condition

- Source: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`
- Summary: `Project/Workspace/Palindromic/Bushuev.lean` proves that the last digit of a Bushuev witness equals the last digit of its parameter, and that a palindromic Bushuev witness has parameter not ending in `0`. The proofs are sorry-free.

## 2026-12-14 — Trailing construction and infinitude

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`
- Summary: The trailing construction is formalized on Lean `v4.33.1`. `infiniteSequence` proves `InfiniteSequence`. The trailing-value bound and trailing-largest finiteness fail. The proofs are sorry-free.

## 2026-12-14 — Definition comparison for the trailing construction

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`
- Summary: This project stores digits most significant first. The external construction stores digits least significant first. Reversing each block and reversing the block list translates a valid external witness into `IsMember`. No Lean declaration was added in that session.

## 2026-12-14 — Leading-largest constraints in FactorialPositions

- Source: `Research/sessions/2026-12-14T0218-leading-largest-hierarchy-constraints/examinations/03-tail-digit-cost.md`
- Summary: `FactorialPositions.lean` specializes the hierarchy constraints to leading-largest witnesses and checks them on `1` and `2`. `LeadingValueBounded` and `LeadingLargestFinite` remain unproved.

## 2026-12-14 — Factorial positions module

- Source: `Research/sessions/2026-12-14T0208-hierarchy-digit-cost-side-placement/examinations/01-digit-cost.md`
- Summary: `FactorialPositions.lean` formalizes digit cost, padding, leftover sums, and the multiplicity split across a middle pivot. The proofs are sorry-free. Digit positions, depth bounds, and branching bounds remain unproved.

## 2026-12-14 — Factorial ranking modules

- Source: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/05-hierarchy-step.md`
- Summary: `FactorialRanking.lean`, `FactorialHierarchy.lean`, and `FactorialRankingPivot.lean` formalize subtraction, ranking, multiplicity recovery, hierarchy extraction, and the pivot-tree applications. The proofs are sorry-free. Depth and branching bounds remain unproved.


## 2026-12-13 — Middle-band modules left out of the project build

- Source: `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/02-build-cost-and-pause.md`
- Summary: The middle-band modules raise `maxRecDepth` to `100000` and evaluate large numerals. `Project.lean` currently leaves `Project.A182478.MiddleBandTight` commented out. `LargeRemainderMiddleBandTight` is not claimed.


## 2026-12-13 — Small-value members module

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`
- Summary: `Project/A182478/SmallValueMembers.lean` imports `Project.A182478.Palindromic.Leading` and `Project.A182478.LastDigitClasses`. It proves `smallValue_sum_le_nine`, `digitLength_lt_of_smallValue_nine`, `smallValueMembers_nine_finite`, `smallValueMembers_four_finite`, `oneDigitBlockMembers_subset_smallValue`, and `exists_blockValue_ge_ten_of_not_smallValue`. The category intersections are finite by subset of `SmallValueMembers 9`.

## 2026-12-13 — Combination conjectures and existing declarations

- Source: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`
- Summary: The combination conjectures name `blockValue_ge_of_trailing_smallest`, `blockValue_le_of_leading_largest`, `smallValueMembers_nine_finite`, `last_digit_zero_of_forall_blockValue_ge_five`, and `remainder_zero_leading_value_le_four`. The conjectures are unverified, and no Lean claim was added. The opposite mixed class is not yet defined.

## 2026-12-13 — Last-digit control lemmas

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/02-nonzero-last-digit.md`
- Summary: `Project/A182478/PrimeFactorialModuli.lean` records `last_digit_controlled_by_values_lt_five`, `smallFactorialSum_eq_zero_of_forall_ge_five`, `exists_blockValue_lt_five_of_last_digit_ne_zero`, and `smallFactorialSum_mod10_eq_zero_of_last_digit_zero`.

## 2026-12-13 — Edge-smallest module

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`
- Summary: `Project/A182478/EdgeSmallest.lean` defines the smallest-edge predicates and the mixed class. It proves `trailing_smallest_value_lt_five`, `mixed_trailing_value_le_four`, `leadingLargestTrailingSmallestWithValue_finite`, and `leadingLargestTrailingSmallestFinite_of_valueBounded`. Mixed finiteness and the smallest-class finiteness claims remain unclaimed.

## 2026-12-13 — Prime factorial moduli module

- Source: `Research/sessions/2026-12-13T2134-prime-factorial-moduli/examinations/03-impossible-all-large.md`
- Summary: `Project/A182478/PrimeFactorialModuli.lean` imports `Project.A182478.TrailingLargest`. It proves the lower-bound divisibility lemmas, the vanishing trailing residue, and `not_all_blocks_ge_survival_threshold`. `TrailingValueBounded`, `TrailingLargestFinite`, and `TrailingModularBound` remain unclaimed.

## 2026-12-13 — Leading-value assembly

- Source: `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/02-leading-value-assembly.md`
- Summary: `Project/A182478/LeadingValueBound.lean` records `LeadingPartBoundInput` and `LargeRemainderMiddleBandTightInput`, then derives `LeadingValueBounded` through `LargeRemainderCannotChangeLeadingDigits`, `PrefixWindowLargeRemainderBounded`, and `PrefixWindowBoundsLeadingValue`. The bound is not claimed unconditionally. From the bound, the module derives the leading-largest finiteness consequences.

## 2026-12-13 — Pivot-tree module

- Source: `Research/sessions/2026-12-13T2047-pivot-tree/examinations/01-pivot-tree-definitions.md`
- Summary: `Project/A182478/PivotTree.lean` imports `Project.A182478.PivotClass` and defines `localPivotIndex`, `leftChild`, `rightChild`, `pivotTreeDepth`, and `pivotTreeBranchCount`. It proves `pivotTreeStep_of_middlePivot`, `exists_nextHighestPivot`, and `pivotTreeDepth_le_length`. `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` remain named claims.

## 2026-12-13 — Non-palindromic trailing-largest partial bounds

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/03-nonpalindromic-trailing-bound.md`
- Summary: `Project/A182478/NonPalindromicTrailing.lean` proves the block-value bound for trailing value at least `2`, finiteness of the bounded trailing-length subclass, finiteness of the one-digit trailing subclass, the surviving-block constraints for trailing value at least `5`, and finiteness of the bounded block-length subclass. `NonPalindromicTrailingValueBounded` remains a named claim.

## 2026-12-13 — Non-palindromic trailing-largest module

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md`
- Summary: `Project/A182478/NonPalindromicTrailing.lean` defines the non-palindromic trailing-largest class and proves the split, the finite slices, emptiness of the single-block and small-value non-palindromic cases, and the implication from a non-palindromic trailing-value bound. `NonPalindromicTrailingValueBounded` remains a named claim.

## 2026-12-13 — Non-palindromic leading-largest module

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md`
- Summary: `Project/A182478/NonPalindromicLeading.lean` defines the non-palindromic leading-largest class and proves the split, the finite slices, and the implication from a non-palindromic leading-value bound. `NonPalindromicLeadingValueBounded` remains a named claim.

## 2026-12-13 — Palindromic finite subclasses

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md`
- Summary: `Project/A182478/Palindromic.lean` proves finiteness for bounded block length and for short-trailing two-block palindromic witnesses. `PalindromicMembersFinite` remains a named `Prop`.

## 2026-12-13 — Palindromic value-bound link

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md`
- Summary: `Project/A182478/Palindromic.lean` links the palindromic value bounds on the symmetric subclass and records the trailing constraints that relate `T` to `digitReversal M`. `PalindromicValueBoundsEquivalent`, `PalindromicLeadingValueBounded`, and `PalindromicTrailingValueBounded` remain named claims.

## 2026-12-13 — Palindromic value constraints

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md`
- Summary: `Project/A182478/Palindromic.lean` proves the leading-value split at `10` and finiteness of one-digit-block members. `PalindromicLeadingValueBounded` remains a named `Prop`.

## 2026-12-13 — Palindromic module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/17-palindromic-finiteness-reduction.md`
- Summary: `Project/A182478/Palindromic.lean` proves the finite palindromic subclasses and names `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite`.

## 2026-12-13 — Edge link module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`
- Summary: `Project/A182478/EdgeLink.lean` proves the reversal transfer and names `EdgeFinitenessEquivalent` and `PalindromicEdgeTransfer`.

## 2026-12-13 — Empty starting library

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md`
- Summary: Formalization started from an empty template. The first Lean artifact is the A182478 membership definition.

## 2026-12-13 — A182478 statements

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md`
- Summary: `Project/A182478.lean` states membership, proves `finite_or_infinite`, and records the pivot, bound, and modular claims as definitions or `Prop`s.

## 2026-12-13 — Leading-largest reduction

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`
- Summary: `Project/A182478/LeadingLargest.lean` proves that each `LeadingLargestWithValue M` is finite and that `LeadingValueBounded` implies `LeadingLargestFinite`. Remainder, weak dominance, digit-length, and leading-digit reconstruction claims are proved. The unproved gap stays as the named propositions `LeadingValueBounded` and `LargeRemainderImpossible`.

## 2026-12-13 — Leading-value prefix lemmas

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`
- Summary: `Project/A182478/LeadingValue.lean` proves that leading value `0` is impossible, that the leading block is canonical, and that the prefix window and quadratic digit-length bound hold. `LeadingValueBounded` is not proved. The remaining claims are `PrefixWindowBoundsLeadingValue`, `LargeRemainderCannotChangeLeadingDigits`, and `LeadingPartBounded`.

## 2026-12-13 — Large remainder split

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves that large remainders cannot occur for leading values `2` through `6`, and that `LargeRemainderResidual` implies `LargeRemainderCannotChangeLeadingDigits`. The residual claim remains unproved.

## 2026-12-13 — Tighter residual split

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves the tighter packed bound, the forced-remainder exclusion, and the leading-value `7` exclusion. `LargeRemainderResidualTight` implies `LargeRemainderCannotChangeLeadingDigits`. The tighter residual claim remains unproved.

## 2026-12-13 — Prefix-window implications

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md`
- Summary: The same file proves that `RemainderBelowPlace` and `LeadingPartBounded` imply `PrefixWindowBoundsLeadingValue`, and that `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded` imply the same bound. `PrefixWindowBoundsLeadingValue` is not proved.

## 2026-12-13 — Uniform residual cutoffs

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves the short-tail cutoff, the long-tail cutoff, and the multiplicity comparison. `LargeRemainderMiddleBand` implies `LargeRemainderResidualTight`. The middle-band claim remains unproved.

## 2026-12-13 — Eventual large-remainder implication

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/06-uniform-leading-value-fallback.md`
- Summary: The same file proves that `LargeRemainderEventuallyImpossible` implies `PrefixWindowLargeRemainderBounded`, and that a bound on the leading part of `m * M!` implies `LeadingPartBounded`. Neither bound is proved.

## 2026-12-13 — Middle-band split

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves the tail-length lower bound, the multiplicity bounds, and the remainder-interval comparison. `LargeRemainderMiddleBandTight` implies `LargeRemainderMiddleBand`. The tighter middle-band claim remains unproved.

## 2026-12-13 — Tightness and pivot classes

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`
- Summary: `Project/A182478/LargeRemainder.lean` proves that the tighter packed bound is attained by the packed configuration. `Project/A182478/PivotClass.lean` proves `RemainingAreMiddlePivot`, finiteness of the equal-length leading-largest members, and `remainingInfiniteClass_of_infinite_seq`.

## 2026-12-13 — Trailing-largest reduction

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`
- Summary: `Project/A182478/TrailingLargest.lean` proves that each `TrailingLargestWithValue T` is finite and that `TrailingValueBounded` implies `TrailingLargestFinite`. It also proves `InfiniteRemainder`.

## 2026-12-13 — Trailing modular lemmas

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: The same file proves that a trailing block value equals `n % 10^L`, and that the surviving factorial sum determines the trailing residue. `TrailingModularBound` implies `TrailingValueBounded`.

## 2026-12-13 — Trailing-value reconstruction

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: For trailing value at least `5`, the trailing value equals the surviving sum modulo `10^(digitLength T)`, and equals the surviving sum when that sum is below the modulus. A single-block trailing-largest witness has trailing value at most `2`.

## 2026-12-13 — Surviving-sum implications

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md`
- Summary: If the surviving sum is below the modulus and that sum is bounded, then `TrailingModularBound` holds. If the below-modulus sum is bounded and the large case has bounded trailing values, then `TrailingModularBound` holds. Those surviving-sum claims remain unproved.

## 2026-12-13 — Two-block palindromic finiteness

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/25-two-block-palindromic-finite.md`
- Summary: `Project/A182478/Palindromic.lean` proves that longer-trailing two-block palindromic leading-largest witnesses have leading value at most `99`, and that `PalindromicTwoBlockLeadingMembers` is finite. `PalindromicMembersFinite` remains a named claim.

## 2026-12-13 — Two-block emptiness and three-block witnesses

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md`
- Summary: `Project/A182478/Palindromic.lean` proves that `PalindromicTwoBlockLeadingMembers` is empty. It defines `PalindromicThreeBlockLeadingMembers` and `middleFactorialSum`, proves the three-block sum and residue constraints, and proves finiteness of the short-length subclass, the small-middle subclass, and the long-trailing small-value subclass. Finiteness of the whole three-block class follows from `PalindromicThreeBlockLeadingValueBounded`, which remains a named claim.

## 2026-12-13 — Palindromic module split and n-block subclasses

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`
- Summary: The palindromic declarations are split across `Project/A182478/Palindromic/`. `NBlock.lean` proves the n-block sum, length, and residue lemmas, finiteness of each fixed-count short-length class, finiteness of small-middle witnesses with at most `41` middle blocks, and finiteness of long-trailing small-value witnesses with at most `40` middle blocks. Finiteness of the whole n-block class follows from `PalindromicNBlockLeadingValueBounded`, which remains a named claim.

## 2026-12-13 — Palindromic block-count finiteness

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/31-palindromic-fixed-block-counts.md`
- Summary: `Project/A182478/Palindromic/BlockCount.lean` defines the fixed block-count classes and proves that a bounded block count, together with finiteness of each fixed-count class, implies `PalindromicMembersFinite`. Block count `0` is empty, and block count `1` is finite. `PalindromicBlockCountBounded`, `PalindromicBlockCountFinite`, and `PalindromicBlockCountLeadingValueBounded` remain named claims.

## 2026-12-13 — Two-block and three-block inductive bases

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/34-block-count-induction-bases.md`
- Summary: `Project/A182478/Palindromic/TwoBlockBase.lean` proves that palindromic members with a two-block witness are empty, and that the per-count leading-value bound holds for block counts `0`, `1`, and `2`. `ThreeBlockBase.lean` bounds several three-block length classes and names the remaining length bound. `BlockCountInduction.lean` proves finiteness of the small-middle many-block class whose factorial sum stays below the modulus. `PalindromicThreeBlockLeadingValueBounded`, `PalindromicSmallMiddleManyBlocksValueBounded`, and `PalindromicBlockCountLeadingFinite` remain unproved.

## 2026-12-13 — Palindromic split of the leading-value bound

- Source: `Research/sessions/2026-12-13T2104-palindrome-leading-bound/examinations/01-palindromic-nonpalindromic-split.md`
- Summary: `LeadingValueBound.lean` proves `leadingValueBounded_of_palindromic_and_nonPalindromic` and the corresponding equivalence. It also proves the equal-tail bound of `7`, the remainder identity with `digitReversal M`, and the reduction of `PalindromicLeadingPartBounded` to the other-tail bound. `LeadingValueBounded` remains unclaimed.

## 2026-12-13 — Trailing surviving-sum module

- Source: `Research/sessions/2026-12-13T2110-trailing-surviving-sum/examinations/02-reduction-from-ten.md`
- Summary: `TrailingSurvivingSum.lean` proves that `TrailingSurvivingSumBelowModulus` is false, names the remaining bounds for trailing values at least `10`, and derives the conditional trailing-value implications. `TrailingValueBounded` remains unclaimed.

## 2026-12-13 — Leading-part comparison module

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md`
- Summary: `Project/A182478/LeadingPart.lean` records the small-remainder leading-part intervals, proves that remainder zero implies leading value at most `4`, and proves that a short tail is impossible for leading value at least `5`. `LeadingPartPositiveRemainderBounded` remains a named `Prop` and implies `LeadingPartBounded`. The quotient-bound handoff lemmas apply the existing leading-value implications once a quotient bound is available. `LeadingPartBounded` is not claimed.

## 2026-12-13 — Modular classes of last-digit combinations

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`
- Summary: `PrimeFactorialModuli.lean` defines `valueLtFactorialSum` and proves the member congruences modulo `2`, `3`, `4`, `5`, `6`, `8`, `9`, and `10`. It records the last-digit class modulo `10` as `smallFactorialSum bs % 10`, and the last-digit classes modulo `2` and modulo `5`.

## 2026-12-14 — Workspace modules for class facts

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/10-workspace-folder-layout.md`
- Summary: Shared lemmas and class-specific facts are separate modules under `Project/Workspace/`. The BlockFactorion class modules import the matching Workspace folders. The previous module paths remain as umbrellas.

## 2026-12-14 — BlockFactorion construction layer

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/09-named-constructions-remainder.md`
- Summary: `Project/BlockFactorion` names the constructions that generate block factorions. `bushuevMembers_infinite` proves that the Bushuev set is infinite. The factorion, single-block, and small-value constructions are finite by existing theorems. The remaining candidates after Bushuev exclusion are recorded, and none of them is claimed finite or infinite.

## 2026-12-13 — Last-digit class module

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md`
- Summary: `LastDigitClasses.lean` defines the residue, last-digit, last-two-digit, first-digit, and count-residue classes, and proves the finite-union implications. The last-digit implication is applied to the leading, trailing, largest, smallest, palindromic, and non-palindromic categories. None of those classes is claimed to be finite.
