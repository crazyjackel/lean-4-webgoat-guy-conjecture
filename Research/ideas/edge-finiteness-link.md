# Idea: Edge finiteness link

- Status: active
- Areas: combinatorics, number-theory, factorials
- Origin: `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`

## Statement

`LeadingLargestFinite` and `TrailingLargestFinite` are linked by block reversal, digit reversal, and the shared last-digit constraints. The claim that the two finiteness statements are equivalent is `EdgeFinitenessEquivalent`.

## Motivation

If one edge class is finite exactly when the other is finite, a bound on one side would settle the other side.

## Current reduction

Reversing the block order preserves the factorial sum and swaps a leading-largest witness with a trailing-largest witness. Digit-reversed blocks truncate the number written by the reversed digits when the original number does not end in `0`.

If the digits form a palindrome and every block is a digit palindrome, a leading-largest witness transfers to a trailing-largest witness, and conversely. Those palindromic block-edge members are finite if either full edge class is finite. Single-block members belong to both classes and equal `1` or `2`.

The last digit of either edge class equals the small-factorial sum modulo `10`. The last two digits equal the factorial sum of blocks with value less than `10`, modulo `100`. That shared residue constrains both classes and does not bound either block value.

Reversal changes the number unless the digits form a palindrome, so an infinite family in one class need not produce an infinite family in the other. `EdgeFinitenessEquivalent` and `PalindromicEdgeTransfer` remain named claims.

## Next check

Decide `PalindromicEdgeTransfer` for palindromic witnesses whose blocks are not digit palindromes, then decide `EdgeFinitenessEquivalent`.

Palindromic leading-largest members are finite if `PalindromicLeadingValueBounded` holds, and palindromic trailing-largest members are finite if `PalindromicTrailingValueBounded` holds. Those palindromic bounds do not by themselves prove finiteness of either full edge class.

Palindromic one-digit-block witnesses transfer between the two edge classes, and those subclasses are finite.

On the symmetric palindromic subclass, a bound on the leading value gives a bound on the trailing value of the reversed witness, and a bound on the trailing value gives a bound on the leading value. The claim that `PalindromicLeadingValueBounded` and `PalindromicTrailingValueBounded` are equivalent is `PalindromicValueBoundsEquivalent`. That claim remains open when a palindromic edge witness need not preserve the value. Palindromic trailing-largest members are finite if and only if the members with trailing value at least `10` are finite.

Palindromic members with a witness of bounded block length are finite. Two-block palindromic leading-largest members are empty. That emptiness does not prove finiteness of either full edge class, and it does not prove finiteness of all palindromic members.

Three-block palindromic leading-largest members whose middle and trailing blocks are at most as long as the leading block have leading value at most `11` and are finite. Those whose middle value is at most `4`, whose trailing block has length `digitLength M`, and whose middle factorial is divisible by `10 ^ digitLength M` when `M ≥ 100`, have leading value at most `99` and are finite. Those whose trailing block is at least as long as the leading block and whose middle and trailing values are both at most `4` have leading value at most `99` and are finite. Finiteness of the whole three-block class follows from `PalindromicThreeBlockLeadingValueBounded`, which remains unproved. These subclass results do not prove finiteness of either full edge class, and they do not prove finiteness of all palindromic members.

For each fixed block count, short-length palindromic leading-largest members are finite. Small-middle witnesses with at most `41` middle blocks are finite, and long-trailing small-value witnesses with at most `40` middle blocks are finite. Finiteness of `PalindromicNBlockLeadingMembers` follows from `PalindromicNBlockLeadingValueBounded`, which remains unproved. These n-block subclass results do not prove finiteness of either full edge class, and they do not prove finiteness of all palindromic members.

If the block count of a witnessing truncation is bounded and each fixed block-count class is finite, then the palindromic members are finite. Block count `0` is empty, and block count `1` is finite. A two-block palindromic leading-largest witness is impossible, and that does not empty the two-block palindromic class. These block-count results do not prove finiteness of either full edge class, and they do not prove finiteness of all palindromic members.

Palindromic members with a two-block witness are empty, including witnesses that are not leading-largest. A three-block leading-largest witness whose trailing block is at least as long as the leading block and whose trailing value is at least `5` has leading value at most `9999`. The remaining three-block length classes are not bounded. These results do not prove finiteness of either full edge class.
