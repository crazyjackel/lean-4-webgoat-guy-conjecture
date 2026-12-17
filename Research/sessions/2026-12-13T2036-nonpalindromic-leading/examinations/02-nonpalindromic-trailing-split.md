# Examination 02: Non-palindromic trailing-largest split

- Session: 2026-12-13T2036-nonpalindromic-leading
- Date: 2026-12-13T20:39:00+00:00
- Areas: combinatorics, number-theory, lean-formalization
- Request: Formalize non-palindromic trailing-largest members of A182478, in the same style as the leading-largest split.

## Question

Which parts of non-palindromic trailing-largest finiteness can be proved from the current definitions, and how does finiteness of the palindromic trailing-largest class enter that argument?

## Prior notes consulted

- `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md`: the leading-largest class splits into palindromic and non-palindromic parts, and non-palindromic finiteness follows from a bound on the non-palindromic leading value. A palindromic leading-value bound does not bound a non-palindromic witness.
- `Research/ideas/trailing-bounds/trailing-largest-finite.md`: each fixed trailing-value slice is finite, and a bound on the trailing value implies `TrailingLargestFinite`. A palindromic trailing-value bound does not bound a non-palindromic witness.
- `Research/ideas/trailing-bounds/trailing-value-bounded.md`: the remaining trailing-largest gap is a bound on the trailing block value.
- `Research/ideas/trailing-bounds/trailing-modular-bound.md`: modular constraints on the trailing digits are already proved for every trailing-largest witness.
- `Research/ideas/trailing-bounds/trailing-surviving-sum.md`: for trailing value at least `5`, the trailing value equals the surviving sum when that sum is below the modulus.
- `Research/ideas/membership-classes/palindromic-members-finite.md`: palindromic trailing-largest finiteness is a separate open claim.

## Evidence

- Sources inspected: `Project/A182478/TrailingLargest.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/Palindromic/Basic.lean`, `Project/A182478/NonPalindromicLeading.lean`, `Project/A182478/NonPalindromicTrailing.lean`
- Searches: local declarations for `TrailingLargestMembers`, `PalindromicTrailingLargestMembers`, `TrailingLargestWithValue`, `trailing_value_le_two_of_single_block`, `trailingLargestWithValue_le_one_subset`, `trailing_eq_surviving_of_lt`, and `singleBlock_eq_one_or_two`
- Commands: `just check-file Project/A182478/NonPalindromicTrailing.lean` succeeded; `just check` succeeded

## Findings

- Defined: `NonPalindromicTrailingLargestMembers` is the set of trailing-largest members with `digitReversal n ≠ n`.
- Defined: `NonPalindromicTrailingLargestWithValue T`, `NonPalindromicTrailingLargestFinite`, and `NonPalindromicTrailingValueBounded`.
- Verified: the palindromic and non-palindromic trailing-largest classes are disjoint, and their union is `TrailingLargestMembers`.
- Verified: `TrailingLargestFinite` holds if and only if both parts are finite.
- Verified: if both parts are finite, then `TrailingLargestFinite` holds.
- Verified: if `PalindromicTrailingLargestMembers` is finite, then `TrailingLargestFinite` holds if and only if the non-palindromic class is finite. This is `trailingLargestFinite_iff_nonPalindromic_of_palindromic`.
- Verified: each non-palindromic trailing-value slice is finite, as a subset of `TrailingLargestWithValue T`.
- Verified: `NonPalindromicTrailingValueBounded` implies `NonPalindromicTrailingLargestFinite`.
- Verified: `TrailingValueBounded` implies `NonPalindromicTrailingValueBounded`, and therefore implies non-palindromic trailing-largest finiteness.
- Verified: a single-block trailing-largest witness forces the member to be `1` or `2`, using `trailing_value_le_two_of_single_block` and the identity `n = T = T!`. Both numbers are palindromes.
- Verified: a non-palindromic trailing-largest member is not a single-block member, because single-block members equal `1` or `2`.
- Verified: every non-palindromic trailing-largest member has a trailing-largest witness whose trailing block is shorter than the whole digit string. The non-palindromic class equals `ShorterNonPalindromicTrailingLargestMembers`.
- Verified: trailing values `0` and `1` force `n ≤ 1`, by `trailingLargestWithValue_le_one_subset`. The only positive such member is `1`, which is a palindrome, so the non-palindromic slices of trailing value at most `1` are empty, hence finite.
- Verified: if the palindromic trailing-largest class is finite and `NonPalindromicTrailingValueBounded` holds, then `TrailingLargestFinite` holds.
- Named: `NonPalindromicTrailingModularBound`, `NonPalindromicTrailingSurvivingSumBelowModulus`, `NonPalindromicTrailingSurvivingSumBounded`, and `NonPalindromicTrailingSurvivingSumLarge`, each restricted by `digitReversal n ≠ n`.
- Verified: `TrailingModularBound` implies `NonPalindromicTrailingModularBound`.
- Verified: the global surviving-sum claims imply the corresponding non-palindromic claims.
- Verified: if the surviving sum is below the modulus and that sum is bounded, then `NonPalindromicTrailingValueBounded` holds, using `trailing_eq_surviving_of_lt` through `trailing_value_le_of_surviving_bounded`.
- Verified: if the below-modulus sum is bounded and the large surviving-sum case has bounded trailing values, then `NonPalindromicTrailingValueBounded` holds.
- Verified: those bounds imply `NonPalindromicTrailingLargestFinite`.
- Verified: `NonPalindromicTrailingModularBound` implies `NonPalindromicTrailingValueBounded`, because the modular hypotheses in `TrailingModularBound` are already proved for every trailing-largest witness.
- The assumption that the palindromic trailing-largest class is finite does not by itself prove that the non-palindromic class is finite. Palindromicity is a property of `n`, and a palindromic trailing-value bound does not bound a non-palindromic witness.
- `NonPalindromicTrailingValueBounded`, `NonPalindromicTrailingLargestFinite`, `NonPalindromicTrailingModularBound`, and the non-palindromic surviving-sum claims remain unproved as unconditional claims.
- `Project/A182478/NonPalindromicTrailing.lean` is 457 lines, under the 2500-line limit. The module uses no `sorry`, no new axioms, and no vacuous placeholders.

## Literature step map

Not applicable.

## Ideas generated

- Non-palindromic trailing-largest finiteness — `Research/ideas/membership-classes/nonpalindromic-trailing-largest-finite.md`

## Open points

- Bound the non-palindromic trailing values, through the surviving-sum cases, then apply `nonPalindromicTrailingLargestFinite_of_trailingValueBounded`.
- Prove `NonPalindromicTrailingSurvivingSumBelowModulus` and `NonPalindromicTrailingSurvivingSumBounded`, or prove the corresponding global claims.
- Prove `NonPalindromicTrailingSurvivingSumLarge` if the large surviving-sum case is used.
- If the palindromic trailing-largest class is finite and the non-palindromic trailing values are bounded, apply `trailingLargestFinite_of_palindromic_and_nonPalindromicBound`.
