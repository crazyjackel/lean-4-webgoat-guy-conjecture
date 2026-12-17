# Idea: Palindromic block-factorion finiteness

- Status: active
- Areas: combinatorics, number-theory, factorials
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/17-palindromic-finiteness-reduction.md`

## Statement

Only finitely many A182478 members have decimal digits equal to their reversal. In Lean this is `PalindromicMembersFinite`.

## Motivation

Palindromic members are the case in which digit reversal keeps the same number, so they carry the transfer between leading-largest and trailing-largest witnesses. A bound on this subclass also constrains the edge classes.

## Current reduction

Palindromic members of each fixed digit length are finite. Digit length `1` gives exactly `1` and `2`. There is no two-digit palindromic member. Each fixed leading value and each fixed trailing value gives a finite palindromic slice. A bound on the leading value, the trailing value, or the digit length therefore gives the corresponding finiteness statement.

For a palindromic leading-largest witness with leading value `M`, the last `digitLength M` digits are the reverse of the digits of `M`. Symmetric digit-palindromic blocks make the first and last blocks equal, and a leading-largest witness of that form is also trailing-largest.

These constraints fix the end digits. They do not bound the leading value or the trailing value. `PalindromicLeadingValueBounded`, `PalindromicTrailingValueBounded`, `PalindromicDigitLengthBounded`, and `PalindromicMembersFinite` remain open.

Palindromic leading-largest members with leading value at most `9` are finite. The class is finite if and only if the members with leading value at least `10` are finite. The last digit of such a member equals the first digit of `M`, and that digit equals `smallFactorialSum % 10`. If `M ≥ 10`, the last two digits are the reverse of the first two digits of `M`.

Members with a one-digit-block witness satisfy `n ≤ digitLength n * 9!`, so they form a finite set. Palindromic one-digit-block witnesses transfer between the leading-largest and trailing-largest classes, and those palindromic subclasses are finite.

On the symmetric subclass, `PalindromicTrailingValueBounded` bounds the leading value, and `PalindromicLeadingValueBounded` bounds the trailing value of the reversed witness. A bound on either value therefore gives a bound on the other for those members. If the symmetric leading values are bounded, those members are finite. `PalindromicValueBoundsEquivalent` remains open for palindromic witnesses that are not symmetric digit palindromes.

Palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite.

A trailing block of nonzero value has length at least the digit length of that value, and at most `digitLength n`. A palindromic leading-largest witness with leading value `M ≥ 1` has trailing block length at most `2 * M^2 + 2`. If the leading block is the whole digit string, or if `digitLength M = digitLength n`, then `M ≤ 2`. A single-block witness also has `M ≤ 2`.

If a palindromic member has leading value `M` and trailing value `T`, then `T % 10` equals the first digit of `M`. The last `digitLength M` digits are the reverse of the digits of `M`, and their value is `digitReversal M`. If the trailing block length is at least `digitLength M`, then `T % 10^(digitLength M) = digitReversal M` and `T ≥ digitReversal M`. If `M` is a digit palindrome, then `T ≥ M`. If the trailing block length equals `digitLength M`, then `T = digitReversal M`. A symmetric digit-palindromic leading witness has `M = digitReversal M`.

These constraints relate `T` to `digitReversal M`. They do not bound `M`, because `digitReversal M` can stay small while `M` grows by trailing zeros, and the surviving factorial sum can grow with the number of blocks. The length bound `2 * M^2 + 2` grows with `M`. No uniform upper bound on palindromic leading values at least `10` follows from these constraints.

A witness whose blocks all have length at most `L` satisfies `n ≤ digitLength n * (10 ^ L - 1)!`, so those members are finite. The palindromic subclass is finite, and the leading value of such a witness is less than `10 ^ L`. This bounds the leading value only when the block length is bounded.

A two-block witness satisfies `n = M! + T!`. If the trailing block is at most as long as the leading block, then `digitLength n ≤ 2 * digitLength M` and `n < 100 * M ^ 2`. Since `100 * M ^ 2 ≤ M!` for `M ≥ 7`, such a witness has `M ≤ 6`, and those members are finite. If the two blocks have equal length, the last block is the reverse of the first, the trailing value equals `digitReversal M`, and `M ≤ 6`. Those members are finite.

If the trailing block is longer than the leading block, a two-block palindromic leading-largest witness has `M ≥ 2` and `T ≤ M`. The longer trailing block then forces `T = digitReversal M`. For `M ≥ 10`, the last digit forces `T ≤ 4`. For `M ≥ 100`, `10 ^ digitLength M` divides `M!`, so `T! = T` and `T` is `1` or `2`. Then `M` is `10 ^ k` or `2 * 10 ^ k`, and the palindromic digits force `M!` to be a power of `10` or twice a power of `10`. Both are impossible because `M ≥ 100` makes `M!` divisible by `3`. Such a witness therefore has `M ≤ 99`, and those members are finite.

Every two-block palindromic leading-largest member has leading value at most `99`, and `PalindromicTwoBlockLeadingMembers` is finite. This finiteness applies to the two-block palindromic leading-largest subclass. Witnesses with at least three blocks remain outside this bound.

`PalindromicTwoBlockLeadingMembers` is empty. A short-trailing two-block palindromic leading-largest witness would have digit length `2`, and there is no two-digit palindromic member. An equal-length witness is a short-trailing case. A long-trailing witness with `M ≤ 9` equates an even number with an odd number. A long-trailing witness with `M ≥ 10` forces the trailing value to be `1`, `2`, or `4`. The first two cases contradict divisibility by `3`, and the case `4` contradicts the last two digits. Emptiness of this two-block subclass does not prove emptiness or finiteness of all palindromic members.

A three-block witness satisfies `n = M! + U! + T!`. A three-block palindromic leading-largest witness has `M ≥ 2`, trailing value nonzero, middle and trailing values at most `M`, and `n ≤ 3 * M!`. If the trailing block is at least as long as the leading block, then `T = digitReversal M`. If the first and last blocks have equal length, the last block is the reverse of the first. If `M ≥ 10`, the middle value and the trailing value cannot both be at least `5`. If `M ≥ 100`, then `U! + T! ≡ digitReversal M (mod 10 ^ digitLength M)`. If both values are at least `5 * digitLength M`, then `digitReversal M = 0`, which is impossible.

If the middle value is at most `4`, the trailing block has length `digitLength M`, and `10 ^ digitLength M` divides the middle factorial when `M ≥ 100`, then `M ≤ 99`, and those members are finite. If the middle block and the trailing block are each at most as long as the leading block, then `M ≤ 11`, and those members are finite. If the trailing block is at least as long as the leading block and both the middle value and the trailing value are at most `4`, then `M ≤ 99`, and those members are finite.

The remaining three-block cases do not yet give a bound on `M`. Finiteness of `PalindromicThreeBlockLeadingMembers` follows from `PalindromicThreeBlockLeadingValueBounded`, which remains unproved.

The three-block theorems do not reduce a longer witness to a three-block witness. The same estimates extend by induction on the middle blocks. An n-block witness satisfies `n = M! + middleFactorialSum middle + T!`. When `M ≥ 2`, every block value is at most `M`, and `n ≤ (middle.length + 2) * M!`. If the trailing block is at least as long as the leading block, then `T = digitReversal M`.

For each fixed block count, palindromic leading-largest witnesses whose blocks are each at most as long as the leading block have bounded leading value and form a finite set. The bound depends on the block count, so this does not show that the union over all block counts is finite.

A small-middle witness with at most `41` middle blocks has leading value at most `99`, and those members are finite. Finiteness of the small-middle class with more middle blocks follows from `PalindromicSmallMiddleManyBlocksValueBounded`, which remains unproved.

A long-trailing small-value witness with at most `40` middle blocks has leading value at most `99`, and those members are finite. If the middle factorial sum plus the trailing factorial is below `10 ^ digitLength M` whenever `M ≥ 100`, the leading value is at most `99`, and those members are finite.

These n-block classes are finite under the stated restrictions. They are not shown empty. Finiteness of `PalindromicNBlockLeadingMembers` follows from `PalindromicNBlockLeadingValueBounded`, which remains unproved. These subclass results do not prove finiteness of all palindromic members.

If the block count of a witnessing truncation is bounded, and each fixed block-count class is finite, then the palindromic members are finite. The same conclusion follows if only finitely many block counts occur and each occurring class is finite. A bound on the digit length bounds the block count. A bound on the block count does not bound the digit length, because blocks may be long.

`PalindromicMembersOfBlockCount 0` is empty. A one-block palindromic member equals `1` or `2`, and `PalindromicMembersOfBlockCount 1` is finite. A two-block palindromic leading-largest witness is impossible. That does not empty `PalindromicMembersOfBlockCount 2`, because a two-block witness need not be leading-largest.

For each fixed block count, the leading-largest witnesses whose blocks are each at most as long as the leading block are finite. If `PalindromicBlockCountLeadingValueBounded k` holds, the leading-largest members with a `k`-block witness are finite. If that bound holds for every `k`, every fixed-count leading-largest palindromic class is finite. That does not give `PalindromicBlockCountFinite`, because a palindromic member may have a witness that is not leading-largest.

`PalindromicBlockCountBounded` and `PalindromicBlockCountFinite` remain open. `PalindromicMembersFinite` remains open.

`PalindromicTwoBlockMembers` is empty, including witnesses that are not leading-largest. A two-block witness that is not leading-largest is trailing-largest. An equal-length two-block witness is a short-trailing case, and the short-trailing bound does not use leading-largest. A longer trailing block is impossible by the last-digit constraint and by divisibility. Therefore `PalindromicMembersOfBlockCount 2` is empty and finite.

`PalindromicBlockCountLeadingValueBounded 2` holds because the two-block leading-largest class is empty. The same bound holds for block count `0`, which is empty, and for block count `1`, whose leading value is at most `2`.

A three-block leading-largest witness whose middle and trailing blocks are each at most as long as the leading block has leading value at most `11`. If the trailing block is at least as long as the leading block and the trailing value is at least `5`, the middle value is at most `4`, and the leading value is at most `9999`. If the trailing value is `3` or `4` and the middle value is at least `5`, the witness is impossible for `M ≥ 100`. If both the middle value and the trailing value are at most `4`, the leading value is at most `99`.

The remaining three-block witnesses are the long-trailing witnesses whose trailing value is `1` or `2` and whose middle value is at least `5`, together with the witnesses whose middle block is longer than the leading block and whose trailing block is shorter than the leading block. `PalindromicThreeBlockRemainingLengthValueBounded` names the claim that those witnesses have bounded leading value. If that claim holds, then `PalindromicThreeBlockLeadingValueBounded` holds. That three-block bound remains unproved, and `PalindromicBlockCountLeadingValueBounded 3` is not claimed.

A witness with at least two blocks has the form `b :: middle ++ [c]`. Removing a middle block changes the factorial sum, so the induction carries a bound. For each fixed block count, the short-length leading-largest witnesses have bounded leading value. If `24` times the number of middle blocks is below `10 ^ digitLength M` whenever `M ≥ 100`, a small-middle witness has leading value at most `99`, and `PalindromicSmallMiddleManyBlocksBelowModulus` is finite. If the middle factorial sum reaches the modulus, comparing `24` times the number of middle blocks with the modulus and with `M!` does not bound the leading value. `PalindromicSmallMiddleManyBlocksReachModulusValueBounded` names that remaining bound. If it holds, then `PalindromicSmallMiddleMembers` is finite. `PalindromicSmallMiddleManyBlocksValueBounded` remains unproved.

If the three-block leading-value bound holds, and if the per-count leading-value bound holds for every block count at least `4`, then every fixed-count leading-largest palindromic class is finite. That per-count bound does not follow for every block count from the two-block base, the three-block base, and the inductive step alone. `PalindromicBlockCountLeadingFinite` remains unproved.

A palindromic small-remainder witness whose tail length equals `digitLength M` has leading value at most `7`. The remaining palindromic small-remainder tails are named by `PalindromicLeadingPartOtherTailBounded`. This subclass bound does not prove `PalindromicLeadingValueBounded` or `PalindromicMembersFinite`.

A palindromic Bushuev witness has parameter not ending in `0`. The Bushuev construction does not directly produce palindromic members. A search can start from candidates whose leading digits are `M` and whose trailing digits are the reverse of `M`. Decimal palindromes of length `1` through `14` include only the members `1` and `2`. That search is computational evidence only. Emptiness of the Bushuev-palindromic intersection remains open. `PalindromicMembersFinite` remains open.

A palindromic number `M! + r` with `r < 10^t` has a leading zero run of length `t - digitLength r` in `M!` when `2 * t ≤ digitLength (M!)`. Under the unproved hypothesis `FactorialLeadingZeroRunSublinear`, palindromic Bushuev members are finite, and for each fixed exponent the palindromic shifts with `r ≤ M^k` and `r < 10^t` are finite. These conditional statements do not prove `PalindromicMembersFinite`.

## Next check

Decide whether the palindromic placement class inside `S(factorial, +, 10)` is finite. The last-digit classes `1` through `9` of the palindromic members are the relevant subclasses.
