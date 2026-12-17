# Examination 32: Two-block palindromic base

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Prove the two-block palindromic base, including finiteness of block count `2` and the per-count leading-value bound for counts `0`, `1`, and `2`.

## Question

Are palindromic members with a two-block witness empty, including witnesses that are not leading-largest, and which per-count leading-value bounds follow from the two-block base?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md`: palindromic two-block leading-largest members are empty.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/31-palindromic-fixed-block-counts.md`: emptiness of two-block leading-largest witnesses does not empty `PalindromicMembersOfBlockCount 2`.

## Evidence

- Sources inspected: `Project/A182478/Palindromic/TwoBlockBase.lean`, `Project/A182478/Palindromic/TwoBlock.lean`, `Project/A182478/Palindromic/BlockCount.lean`
- Searches: local declarations for `two_block_leading_value_le_six_of_short_trailing`, `palindromicTwoBlockCountLeading_empty`, and `leading_value_le_two_of_single_block`
- Commands: `just check-file Project/A182478/Palindromic/TwoBlockBase.lean` succeeded; `just check` succeeded

## Findings

- Verified: `PalindromicTwoBlockMembers` is the set of palindromic members with a witnessing truncation of exactly two blocks.
- Verified: a two-block witness is leading-largest if and only if the trailing factorial is at most the leading factorial. A two-block witness that is not leading-largest has a strictly larger trailing factorial, so the witness is trailing-largest.
- Verified: an equal-length two-block witness has trailing length at most the leading length, so the short-trailing argument applies without a leading-largest hypothesis. The existing bound `M ≤ 6` does not use leading-largest. Such a witness then has leading digit length `1`, trailing length `1`, and digit length `2`, and there is no two-digit palindromic member.
- Verified: a two-block palindromic witness whose trailing block is at most as long as the leading block is impossible, including when the witness is not leading-largest.
- Verified: if the trailing block is longer and the leading value is at least `5`, a trailing value at least `5` makes the last digit `0`, which a palindrome cannot have. A trailing value less than `5` and a leading value less than `10` force the trailing value to equal the leading value, which is at least `5`. A trailing value less than `5` and a leading value at least `10` make the trailing factorial at most the leading factorial, so the witness is leading-largest and belongs to the empty leading-largest class.
- Verified: if the leading value is at most `4` and the trailing value is less than `10`, the last digit equals both values, so the factorials agree and the witness is leading-largest.
- Verified: a leading value `3` and a trailing value at least `10` give last digit `6`, while the first digit of `3` is `3`.
- Verified: a leading value `1`, `2`, or `4` and a trailing value at least `10` force the trailing value to be congruent to the leading factorial modulo `10 ^ (T / 5)`. The remaining candidate is trailing value `24` with leading value `4`, and that case makes a power of `10` divisible by `3`. A larger trailing value forces `T / 5` to be at least `2 * 10 ^ (T / 5 - 1)`, which is impossible for the resulting lower bound on `T / 5`.
- Verified: `PalindromicTwoBlockMembers` is empty, so `PalindromicMembersOfBlockCount 2` is empty and finite. The emptiness covers witnesses that are not leading-largest.
- Verified: `PalindromicBlockCountLeadingValueBounded 2` holds because the two-block leading-largest class is empty. The same bound holds for block count `0`, which is empty, and for block count `1`, whose leading value is at most `2`.
- Emptiness of the two-block palindromic class does not prove emptiness or finiteness of all palindromic members.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of the remaining three-block palindromic leading-largest witnesses.
- Decide `PalindromicThreeBlockLeadingValueBounded`.
