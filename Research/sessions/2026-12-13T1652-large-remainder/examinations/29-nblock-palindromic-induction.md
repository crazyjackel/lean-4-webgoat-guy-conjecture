# Examination 29: N-block induction from the three-block classes

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Use the known three-block classes to decide whether the equivalent n-block classes are finite or empty.

## Question

Can the known three-block palindromic classes be used inductively to show that the equivalent n-block classes are finite or empty?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md`: several three-block palindromic subclasses are finite, and the whole three-block class is finite if `PalindromicThreeBlockLeadingValueBounded` holds.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md`: palindromic two-block leading-largest members are empty.

## Evidence

- Sources inspected: `Project/A182478/Palindromic/NBlock.lean`, `Project/A182478/Palindromic/ThreeBlock.lean`
- Searches: local declarations for `middleFactorialSum`, `palindromicLeading_finite_of_value_le`, `trailing_mod_eq_digitReversal_of_length_ge`, and `ten_pow_dvd_factorial_of_ge_hundred`
- Commands: `just check-file Project/A182478/Palindromic.lean` succeeded; `just check-file Project/A182478/Palindromic/NBlock.lean` succeeded; `just check` succeeded

## Findings

- The three-block theorems do not serve as an inductive hypothesis that reduces a longer witness to a three-block witness. Removing or merging a middle block changes the factorial sum, and the remaining digits need not form a palindromic member.
- The two-block class is empty, but the finite three-block classes are not known to be empty, so emptiness does not start an induction.
- Verified: an n-block witness of the form `b :: middle ++ [c]` satisfies `n = M! + middleFactorialSum middle + T!`.
- Verified: when `M ≥ 2`, every block value is at most `M`, and `n ≤ (middle.length + 2) * M!`.
- Verified: if the trailing block is at least as long as the leading block and `M ≥ 2`, then `T = digitReversal M` for any number of middle blocks.
- Verified: when the block lengths are symmetric, the last block is the reverse of the first. Equal first and last lengths do not by themselves make the lengths symmetric once there are four or more blocks.
- Verified: if `M ≥ 100`, then `middleFactorialSum middle + T! ≡ digitReversal M (mod 10 ^ digitLength M)`.
- Verified: if `M ≥ 100`, the trailing block has length `digitLength M`, and `T! % 10 ^ digitLength M = T`, then `10 ^ digitLength M` divides `middleFactorialSum middle`.
- Verified: if every middle value is at most `4`, then `middleFactorialSum middle ≤ 24 * middle.length`.
- Verified: for each fixed block count `k`, a palindromic leading-largest witness whose blocks are each at most as long as the leading block has bounded leading value, and `PalindromicShortLengthOfCount k` is finite. The bound depends on `k`.
- Verified: a small-middle witness with at most `41` middle blocks has leading value at most `99`, and `PalindromicSmallMiddleShortListMembers` is finite. For more middle blocks, the sum of small factorials can reach the modulus. Finiteness of `PalindromicSmallMiddleMembers` follows from `PalindromicSmallMiddleManyBlocksValueBounded`, which remains unproved.
- Verified: a long-trailing small-value witness with at most `40` middle blocks has leading value at most `99`, and `PalindromicLongTrailingSmallValuesShortList` is finite.
- Verified: if the middle factorial sum plus the trailing factorial is below `10 ^ digitLength M` whenever `M ≥ 100`, then the leading value is at most `99`, and `PalindromicLongTrailingSmallValuesBelowModulus` is finite.
- These classes are finite under the stated restrictions. They are not shown empty.
- A finite bound for each fixed block count does not give finiteness of the union over all block counts.
- Finiteness of `PalindromicNBlockLeadingMembers` follows from `PalindromicNBlockLeadingValueBounded`, which remains unproved.
- These subclass results do not prove finiteness of all palindromic members, and do not prove finiteness of either full edge class.
- `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, `PalindromicMembersFinite`, `LeadingLargestFinite`, and `TrailingLargestFinite` remain unproved.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of small-middle witnesses with more than `41` middle blocks.
- Decide `PalindromicNBlockLeadingValueBounded`.
- Decide `PalindromicMembersFinite`.
