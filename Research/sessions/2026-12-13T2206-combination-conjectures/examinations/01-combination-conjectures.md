# Examination 01: Combination conjectures from existing ideas

- Session: 2026-12-13T2206-combination-conjectures
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Go through the listed ideas and record conjectures that combine ideas and are not already listed.

## Question

Which useful conjectures arise from combining two or more listed ideas, and which combinations are already recorded?

## Prior notes consulted

- `Research/ideas/inbox.md`: the current list of ideas.
- `Research/ideas/leading-bounds/leading-value-bounded.md`: `LeadingValueBounded` is assembled from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`.
- `Research/ideas/leading-bounds/palindrome-leading-value-links.md`: the global leading-value bound splits into palindromic and non-palindromic halves.
- `Research/ideas/membership-classes/edge-finiteness-link.md`: reversal and shared residues link the two largest-edge classes.
- `Research/ideas/local-constraints/last-digit-finite-classes.md`: finiteness of every last-digit class implies finiteness of the category.
- `Research/ideas/local-constraints/leading-smallest-members.md`, `trailing-smallest-members.md`, and `leading-largest-trailing-smallest.md`: the smallest-edge constraints.
- `Research/ideas/local-constraints/last-digit-under-five-factorial.md`: values less than `5` control the last digit.
- `Research/ideas/hierarchy/zero-counting-nearby-factorials.md`: padding zeros and nearby trailing-zero counts.
- `Research/ideas/hierarchy/side-sum-subtraction.md`: unmatched side values determine the side-sum difference.
- `Research/ideas/hierarchy/pivot-tree.md`: pivot-tree depth is at most the block count.
- `Research/ideas/hierarchy/prime-factorial-moduli.md`: a lower bound on every block value forces divisibility of the member.

## Evidence

- Sources inspected: `Research/ideas/*.md`, `Project/A182478.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/EdgeSmallest.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/LeadingPart.lean`, `Project/A182478/SmallValueMembers.lean`, `Project/A182478/LastDigitClasses.lean`, `Project/A182478/PrimeFactorialModuli.lean`, `Project/A182478/NonPalindromicTrailing.lean`, `Project/A182478/PivotTree.lean`.
- Searches: declaration names used by the combination sketches, including `blockValue_le_of_leading_largest`, `blockValue_ge_of_leading_smallest`, `blockValue_ge_of_trailing_smallest`, `blockValue_le_trailing_of_two_le`, `blockValue_le_one_of_trailing_le_one`, `smallValueMembers_nine_finite`, `last_digit_zero_of_forall_blockValue_ge_five`, `palindromic_lastDigitClass_zero_empty`, `palindromic_firstDigit_eq_lastDigit`, `member_mod10_eq_smallFactorialSum`, `remainder_zero_leading_value_le_four`, and `pivotTreeDepth_le_length`.
- Commands: none. This examination records conjectures and adds no Lean claim.

## Findings

Combinations already recorded, and left unchanged:

- `LeadingValueBounded` follows from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`.
- `LeadingValueBounded` is equivalent to the palindromic and non-palindromic leading-value bounds.
- Leading-largest and trailing-largest finiteness split into palindromic and non-palindromic classes.
- `EdgeFinitenessEquivalent` links the two largest-edge classes by reversal and shared residues.
- Finiteness of every last-digit class implies finiteness of the category.
- A mixed leading-largest trailing-smallest witness already combines a largest leading block with a smallest trailing block. Its trailing value is at most `4`, and mixed slices of fixed leading value are finite.

New combination conjectures, all unverified:

- A trailing-smallest witness with trailing value at least `2` has every block value at least `2`, by `blockValue_ge_of_trailing_smallest`. Factorials of values at least `2` are even, so such a member has even last digit. An odd last digit then forces trailing value `0` or `1` on every trailing-smallest witness. The same parity applies to a leading-smallest witness with leading value at least `2`, and to a mixed witness whose trailing value is at least `2`.
- A trailing-smallest witness with trailing value `4` has every block value at least `4`. Values `0` through `3` are then absent, and values at least `5` contribute `0` modulo `10`. The last digit is `4` times the number of blocks of value `4`, modulo `10`, so that count is determined modulo `5` by the last digit. This uses `member_mod10_eq_smallFactorialSum` and the count form `A + 2B + 6C + 4D`.
- A leading-smallest witness with leading value at least `5` has every block value at least `5`, so the member ends in `0`, by `last_digit_zero_of_forall_blockValue_ge_five`. A palindrome does not end in `0`, by `palindromic_lastDigitClass_zero_empty`. A palindromic leading-smallest witness therefore has leading value at most `4`.
- A palindromic mixed witness with trailing value at least `2` has even last digit, and that last digit equals the first digit, by `palindromic_firstDigit_eq_lastDigit`. A palindromic leading-smallest witness with leading value at least `2` likewise has even last digit and even first digit.
- A leading-largest witness with leading value at most `9` has every block value at most `9`: for leading value at least `2` this is `blockValue_le_of_leading_largest`, and for leading value `1` every block value is `0` or `1`. The member then lies in `SmallValueMembers 9`, which is finite by `smallValueMembers_nine_finite`. Mixed finiteness therefore reduces to mixed witnesses with leading value at least `10`.
- A trailing-largest witness with trailing value at most `9` has every block value at most `9`. For trailing value at least `2` this is `blockValue_le_trailing_of_two_le`. For trailing value at most `1`, `blockValue_le_one_of_trailing_le_one` gives block values at most `1`. Those members lie in `SmallValueMembers 9`. Trailing-largest finiteness therefore reduces to trailing value at least `10`.
- A middle-pivot witness whose maximal block value is at most `9` has every block value at most `9`. Those middle-pivot members lie in `SmallValueMembers 9` and are finite. An infinite middle-pivot family, if one exists, needs a maximal block value at least `10`.
- A witness that is both leading-largest and leading-smallest has every block factorial equal to the leading factorial. If the leading value is at least `2`, every block has that value, the remainder is zero, and `remainder_zero_leading_value_le_four` gives leading value at most `4`. The same conclusion holds for a witness that is both trailing-largest and trailing-smallest with trailing value at least `2`.
- A witness that is both leading-smallest and trailing-smallest has equal leading and trailing factorials. For edge values at least `2`, the edge values agree, and every block value is at least that common value.
- A witness that is leading-smallest and trailing-largest is the opposite mixed class. On two blocks this is the trailing-largest case, by `leadingIsSmallest_iff_trailingIsLargest_two_block`. For leading-smallest value at least `2` and trailing-largest value at least `2`, every block value lies between those two edge values. If that leading-smallest value is at least `5`, the member ends in `0`. A palindromic witness of this opposite mixed class therefore has leading-smallest value at most `4`.
- Block reversal swaps leading-smallest with trailing-smallest, and swaps the mixed class with the opposite mixed class. Reversal changes the number unless the digits form a palindrome, so finiteness does not transfer directly. The existing reversal lemmas `leadingIsLargest_reverse` and `trailingIsLargest_reverse` cover the largest-edge predicates.
- A member in `LeadingLargestMembers ∩ TrailingSmallestMembers` that is not in the mixed class has a leading-largest witness and a different trailing-smallest witness. The trailing-smallest witness has trailing value at most `4`, by `trailing_smallest_value_lt_five`. The open part of the intersection is a leading-largest witness of leading value at least `10` together with a separate trailing-smallest witness.
- If the pivot value of a middle-pivot witness is at least `5`, the pivot contributes `0` to the last digit, and the last digit is the sum of the side contributions from values less than `5`.
- A centered pivot whose side multisets agree after a bounded set of unmatched values is removed has side-sum difference equal to the unmatched factorial difference. A bounded unmatched set may limit the side patterns that a centered pivot can carry.
- Pivot-tree depth is at most the block count, by `pivotTreeDepth_le_length`. If the palindromic block count is bounded, palindromic pivot trees have bounded depth.
- A padding zero preserves the block value and the factorial sum, and it changes the number. A padded block pattern equals its factorial sum only for the digit strings whose value matches that sum.
- On a palindrome, a padding zero in the leading block is matched by a padding zero in the reversed trailing block when the blocks themselves are digit palindromes.
- Values in one range of length `5` have factorials with the same trailing-zero count. Surviving blocks of a trailing-largest witness with trailing value at least `10` can be grouped by that count when comparing the surviving sum with the modulus.
- For a leading-largest witness with leading value at least `10`, the leading factorial is divisible by `100`, so the last two digits are determined by the blocks of value less than `10`.
- An odd member has an odd number of blocks of value `0` or `1` in every witnessing truncation, because every factorial of a value at least `2` is even. This matches the recorded parity of the count `A` against the last digit.
- A positive small remainder with leading value at least `5` and nonzero last digit has a remainder block of value less than `5`, because the leading block contributes `0` to the last digit. This uses `exists_blockValue_lt_five_of_last_digit_ne_zero`.
- A large remainder still has its last digit equal to the small-factorial sum. A remainder that reaches the place value and a nonzero last digit therefore requires a block of value less than `5`.

None of these combination claims is proved in this examination. No finiteness claim is added.

## Literature step map

Not applicable.

## Ideas generated

- Combination conjectures — `Research/ideas/local-constraints/combination-conjectures.md`
- Trailing-smallest last-digit parity — `Research/ideas/local-constraints/trailing-smallest-last-digit-parity.md`
- Palindromic leading-smallest value at most `4` — `Research/ideas/local-constraints/palindromic-leading-smallest-value.md`
- Small-value reduction to values at least `10` — `Research/ideas/local-constraints/small-value-reduction-from-ten.md`
- Equal largest-and-smallest edges — `Research/ideas/local-constraints/equal-largest-smallest-edges.md`
- Leading-smallest trailing-largest class — `Research/ideas/local-constraints/leading-smallest-trailing-largest.md`
- Odd members and blocks of value `0` or `1` — `Research/ideas/local-constraints/odd-members-zero-one-blocks.md`

## Open points

- Prove or refute the last-digit parity of smallest-edge witnesses with edge value at least `2`.
- Prove or refute that a palindromic leading-smallest witness has leading value at most `4`.
- Formalize the inclusion of leading-largest, trailing-largest, mixed, and middle-pivot witnesses with maximal value at most `9` into `SmallValueMembers 9`.
- Define the opposite mixed class and check the reversal correspondence.
- Check the equal-edge remainder-zero conclusion for witnesses that are both largest and smallest.
