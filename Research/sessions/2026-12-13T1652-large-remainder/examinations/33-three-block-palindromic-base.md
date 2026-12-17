# Examination 33: Three-block palindromic base

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Prove the three-block leading-value bound by length structure, then derive the count-3 bound if the three-block bound is complete.

## Question

Which three-block palindromic leading-largest witnesses have a bounded leading value after the length split, and does that bound cover the whole three-block class?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md`: short-length three-block witnesses have leading value at most `11`, and long-trailing witnesses with both middle and trailing values at most `4` have leading value at most `99`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/32-two-block-palindromic-base.md`: two-block palindromic members are empty.

## Evidence

- Sources inspected: `Project/A182478/Palindromic/ThreeBlockBase.lean`, `Project/A182478/Palindromic/ThreeBlock.lean`, `Project/A182478/Palindromic/TwoBlock.lean`
- Searches: local declarations for `three_block_trailing_eq_digitReversal_of_length_ge`, `three_block_residue_of_ge_hundred`, and `eq_mul_pow_ten_of_digitReversal_le_four`
- Commands: `just check-file Project/A182478/Palindromic/ThreeBlockBase.lean` succeeded; `just check` succeeded

## Findings

- Verified: if the middle and trailing blocks are each at most as long as the leading block, the leading value is at most `11`.
- Verified: if the trailing block is at least as long as the leading block, then `T = digitReversal M`.
- Verified: if `M ≥ 10` and the trailing value is at least `5`, the middle value is at most `4`, because the middle value and the trailing value cannot both be at least `5`.
- Verified: if `M ≥ 100`, the trailing block is at least as long as the leading block, and the trailing value is at least `5`, then the trailing value is at least `15`. A trailing value from `5` to `9` forces the last digit to equal the middle factorial modulo `10`, and the only candidate is trailing value `6`, whose factorial sum is `726`. That sum is smaller than `10 ^ digitLength M` and cannot equal `6`. A trailing value from `10` to `14` forces the trailing value to equal the middle factorial, which is at most `24`, and none of those factorials lies between `10` and `14`.
- Verified: under the same hypotheses, the trailing value equals the middle factorial. For a trailing value at least `15`, `10 ^ (T / 5)` divides `T!`, and `T < 10 ^ (T / 5)`. The residue modulo the smaller of `10 ^ digitLength M` and `10 ^ (T / 5)` then identifies the trailing value with the middle factorial.
- Verified: the middle factorial is then `24`, and the trailing value is `24`. The residue forces `10 ^ digitLength M` to divide `24!`. Since `10 ^ 5` does not divide `24!`, the digit length of `M` is at most `4`, so `M ≤ 9999`.
- Verified: if `M ≥ 100`, the trailing block is at least as long as the leading block, the trailing value is `3`, and the middle value is at least `5`, then the last digit is `6`, while the trailing value `3` forces the last digit to be `3`.
- Verified: if `M ≥ 100`, the trailing block is at least as long as the leading block, the trailing value is `4`, and the middle value is at least `5`, then `n % 100 = 4`. A middle value at least `10` makes the last two digits `24`. A middle value from `5` to `8` makes the last two digits different from `4`. A middle value `9` makes the residue modulo `1000` equal to `904`, which is not `4`.
- Verified: if the trailing value is at most `4` and the middle value is at most `4`, the existing bound `M ≤ 99` applies.
- The remaining three-block witnesses are the long-trailing witnesses whose trailing value is `1` or `2` and whose middle value is at least `5`, together with the witnesses whose middle block is longer than the leading block and whose trailing block is shorter than the leading block. A longer middle block does not force `n` below a fixed multiple of a power of `M`, because a longer middle block can carry leading zeros and the short-length comparison then does not apply.
- `PalindromicThreeBlockRemainingLengthValueBounded` names the claim that those remaining witnesses have bounded leading value. If that claim holds, then `PalindromicThreeBlockLeadingValueBounded` holds, and `PalindromicThreeBlockLeadingFinite` follows.
- `PalindromicThreeBlockLeadingValueBounded` and `PalindromicThreeBlockLeadingFinite` are not claimed, because the remaining length classes are not bounded.
- If `PalindromicThreeBlockLeadingValueBounded` holds, then `PalindromicBlockCountLeadingValueBounded 3` holds. That count-3 bound is not claimed, because the three-block bound is not complete.
- These results do not prove finiteness of all palindromic members, and they do not prove finiteness of either full edge class.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`
- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Bound the leading value of the remaining three-block length classes.
- Decide `PalindromicThreeBlockLeadingValueBounded` and `PalindromicBlockCountLeadingValueBounded 3`.
