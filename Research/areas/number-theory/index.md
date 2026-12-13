# Area: number-theory

## Scope

A182478 membership, finiteness, infiniteness, modular constraints, and related factorion facts.

## Current understanding

- A182478 is the set of block-factorions in base 10.
- The main open claim is whether this set is finite or infinite.
- Ordinary factorions form a subsequence.
- Each fixed leading-value slice of the leading-largest class is finite. Boundedness of the leading block value would make that class finite.
- Leading value `0` cannot occur. If the whole digit string is the leading block, the leading value is `1` or `2`.
- The prefix window gives `n / 10^(D - L) = M` for a leading-largest witness with leading value `M`.
- A remainder at least as large as the trailing place value cannot occur for leading values `2` through `7`. The remaining large-remainder comparison is `LargeRemainderMiddleBandTight`.
- The prefix-window bound on the leading value follows from `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded`. The current proved facts do not establish that bound.
- `LeadingValueBounded` follows from `LeadingPartBounded` and `LargeRemainderMiddleBandTight` through the prefix-window chain. Both inputs remain open, so the leading-value bound is not claimed.
- If A182478 is infinite, one of the remaining construction classes is infinite: longer leading-largest members, trailing-largest members that are not leading-largest, or middle-pivot members outside both edge classes.
- Each fixed trailing-value slice is finite. The trailing value equals `n % 10^L`, and the surviving factorial sum determines the trailing residue.
- For trailing value at least `5`, the trailing value equals the surviving sum when that sum is below `10^(digitLength T)`. The witness `145` has surviving sum `25` at modulus `10`, so the sum need not stay below the modulus. Trailing values at most `9` are bounded by `9`. The remaining gap is a bound on the below-modulus sums for `T ≥ 10`, and a bound on the large-sum case for `T ≥ 10`.
- Both edge classes share the last-digit residue from blocks of value less than `5` and the last-two-digit residue from blocks of value less than `10`. `EdgeFinitenessEquivalent` remains open.
- Palindromic members have equal first and last digits. `PalindromicMembersFinite` follows from `PalindromicDigitLengthBounded`, and both claims remain open.
- The last digit of a palindromic leading-largest member equals the first digit of `M`. The remaining palindromic leading-largest case has `M ≥ 10`.
- On a palindrome, the trailing value is congruent to `digitReversal M` when the trailing block is at least as long as `digitLength M`. That relation does not bound `M`.
- Palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite.
- A two-block palindromic witness satisfies `n = M! + T!`. If the trailing block is at most as long as the leading block, then `M ≤ 6`.
- Two-block palindromic leading-largest members are empty. A three-block palindromic witness satisfies `n = M! + U! + T!`. For `M ≥ 100`, the low digits satisfy `U! + T! ≡ digitReversal M`.
- An n-block palindromic witness satisfies `n = M! + middleFactorialSum middle + T!`. For `M ≥ 100`, the low digits satisfy `middleFactorialSum middle + T! ≡ digitReversal M`.
- Palindromic members are finite if only finitely many block counts occur and each occurring class is finite. A one-block palindromic member equals `1` or `2`.
- If the palindromic leading-largest class is finite, `LeadingLargestFinite` holds exactly when the non-palindromic leading-largest class is finite. That class is finite if its leading values are bounded.
- If the palindromic trailing-largest class is finite, `TrailingLargestFinite` holds exactly when the non-palindromic trailing-largest class is finite. That class is finite if its trailing values are bounded.
- For trailing value at least `5`, the surviving sum at modulus `10 ^ digitLength T` is nonzero, and some earlier block has value less than `5 * digitLength T`. If that sum is below the modulus, the trailing value is at most the number of surviving blocks times `(5 * digitLength T - 1)!`.
- `LeadingValueBounded` holds exactly when both the palindromic and the non-palindromic leading-value bounds hold. When the tail length equals `digitLength M` and that place value divides `M!`, a palindromic small-remainder witness has remainder equal to `digitReversal M`. The global bound is not claimed.
- A small-remainder leading-largest witness with remainder zero has leading value at most `4`. If the place value divides `m * M!` and the leading value is at least `4`, a remainder below the place value cannot occur. `LeadingPartBounded` remains open and reduces to the positive-remainder case.

## Examination links

- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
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
- 2026-12-13T1652-large-remainder / [29: N-block induction from the three-block classes](../../sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md)
- 2026-12-13T1652-large-remainder / [30: Palindromic finiteness from finite block counts](../../sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md)
- 2026-12-13T1652-large-remainder / [31: Fixed palindromic block-count classes](../../sessions/2026-12-13T1652-large-remainder/examinations/31-palindromic-fixed-block-counts.md)
- 2026-12-13T2036-nonpalindromic-leading / [01: Non-palindromic leading-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md)
- 2026-12-13T2036-nonpalindromic-leading / [02: Non-palindromic trailing-largest split](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md)
- 2026-12-13T2036-nonpalindromic-leading / [03: Non-palindromic trailing-largest boundedness](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/03-nonpalindromic-trailing-bound.md)
- 2026-12-13T2054-leading-value-bound / [01: Inputs required for the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md)
- 2026-12-13T2054-leading-value-bound / [03: Claims that follow from the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/03-leading-value-downstream.md)
- 2026-12-13T2104-palindrome-leading-bound / [01: Split of the leading-value bound](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/01-palindromic-nonpalindromic-split.md)
- 2026-12-13T2104-palindrome-leading-bound / [02: Palindromic small-remainder leading values](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md)
- 2026-12-13T2104-palindrome-leading-bound / [03: Remaining non-palindromic half](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/03-nonpalindromic-half.md)
- 2026-12-13T2110-trailing-surviving-sum / [01: Below-modulus counterexample](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/01-below-modulus-counterexample.md)
- 2026-12-13T2110-trailing-surviving-sum / [02: Reduction to trailing values at least 10](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/02-reduction-from-ten.md)
- 2026-12-13T2110-trailing-surviving-sum / [03: Below-modulus constraints and the large-sum case](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/03-below-modulus-constraints.md)
- 2026-12-13T2036-nonpalindromic-leading / [04: Leading-part bound](../../sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md)
