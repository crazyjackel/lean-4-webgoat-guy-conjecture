# Examination 34: Block-count induction from the two-block and three-block bases

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Induct on the middle blocks from the two-block and three-block bases, and bound the small-middle class with many blocks if the comparison closes.

## Question

Which inductive bounds follow from the two-block and three-block bases, and does the small-middle comparison bound the leading value when there are many middle blocks?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`: the middle factorial sum of values at most `4` is at most `24` times the number of middle blocks.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/33-three-block-palindromic-base.md`: the three-block leading-value bound follows from the remaining length classes.

## Evidence

- Sources inspected: `Project/A182478/Palindromic/BlockCountInduction.lean`, `Project/A182478/Palindromic/NBlock.lean`, `Project/A182478/Palindromic/ThreeBlockBase.lean`
- Searches: local declarations for `middleFactorialSum_le_twentyfour_mul`, `short_length_leading_value_bounded`, and `palindromicBlockCountLeadingFinite_of_all_bounds`
- Commands: `just check-file Project/A182478/Palindromic/BlockCountInduction.lean` succeeded; `just check` succeeded

## Findings

- Verified: a witness with at least two blocks has the form `b :: middle ++ [c]`.
- Verified: removing a middle block changes the factorial sum, so a longer witness does not reduce to a three-block witness. The induction carries a bound.
- Verified: for each fixed block count, the short-length leading-largest witnesses have bounded leading value, by `short_length_leading_value_bounded`.
- Verified: each middle value at most `4` contributes at most `24`, and the middle factorial sum is at most `24` times the number of middle blocks, by the existing induction on that list.
- Verified: if `M ≥ 100` and `24 * middle.length < 10 ^ digitLength M`, a positive middle factorial sum cannot be divisible by `10 ^ digitLength M`. A small-middle witness whose middle list is empty is a two-block witness, which is impossible. Such a witness therefore has leading value at most `99`.
- Verified: `PalindromicSmallMiddleManyBlocksBelowModulus` is finite.
- If the middle factorial sum reaches the modulus, then `10 ^ digitLength M ≤ 24 * middle.length`. Comparing that length with the modulus and with `M!` does not bound the leading value, because the number of middle blocks can grow with the digit length.
- `PalindromicSmallMiddleManyBlocksReachModulusValueBounded` names the remaining bound for that case. If that claim holds, then `PalindromicSmallMiddleMembers` is finite.
- `PalindromicSmallMiddleManyBlocksValueBounded` is not claimed, because the modulus-reaching comparison does not bound the leading value.
- If the three-block leading-value bound holds, and if `PalindromicBlockCountLeadingValueBounded k` holds for every `k ≥ 4`, then every fixed-count leading-largest palindromic class is finite. The per-count bound does not follow for every `k` from the two-block base, the three-block base, and the inductive step alone.
- `PalindromicBlockCountLeadingFinite` is not claimed.
- `PalindromicBlockCountBounded`, `PalindromicBlockCountFinite`, and `PalindromicNBlockLeadingValueBounded` remain open.
- `PalindromicMembersFinite`, `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, and `PalindromicDigitLengthBounded` remain open.
- These results do not prove finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of the remaining three-block length classes.
- Bound the leading value of small-middle witnesses whose middle factorial sum reaches the modulus.
- Bound the leading value of each later fixed-count leading-largest class.
- Decide `PalindromicBlockCountBounded` and `PalindromicBlockCountFinite`.
