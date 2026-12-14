# Idea: Leading-largest members are finite

- Status: active
- Areas: combinatorics, factorials, number-theory
- Origin: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`

## Statement

Only finitely many A182478 members have a witnessing truncation whose leading block is largest.

## Motivation

If this class is finite, an infinite family would have to come from later pivots.

## Current reduction

Each fixed leading value gives a finite slice. If the leading block value is bounded, the class is a finite union of those slices.

The single-block case has leading value at most `2`. The equal-length leading-largest members form a finite set. The remaining leading-largest candidates are witnesses longer than the leading block, split into the small-remainder case and the large-remainder case. The large-remainder case for leading values at least `8` is the middle-band class recorded by `LargeRemainderMiddleBandTight`.

Single-block members belong to both edge classes and equal `1` or `2`. A palindromic leading-largest witness whose blocks are digit palindromes transfers to a trailing-largest witness. The claim that leading-largest finiteness is equivalent to trailing-largest finiteness is `EdgeFinitenessEquivalent`.

Palindromic leading-largest members of each fixed leading value are finite. They are finite as a class if `PalindromicLeadingValueBounded` holds. That palindromic bound does not bound the leading value of a non-palindromic witness.

Palindromic leading-largest members with leading value at most `9` are finite, and the remaining palindromic case has leading value at least `10`. Palindromic leading-largest members with a one-digit-block witness are finite.

On the symmetric palindromic subclass, a trailing value bound bounds the leading value. A single-block palindromic leading-largest witness has leading value at most `2`, and a witness whose leading block is the whole number has leading value at most `2`. The trailing constraints relate the trailing value to `digitReversal M` and do not bound `M` when `M ≥ 10`. That palindromic bound does not bound the leading value of a non-palindromic witness.

A leading-largest witness whose blocks have length at most `L` has leading value less than `10 ^ L`, and members with such a witness are finite. Two-block palindromic leading-largest members are empty. A three-block palindromic leading-largest witness whose middle and trailing blocks are at most as long as the leading block has leading value at most `11`. A three-block witness whose middle value is at most `4`, whose trailing block has length `digitLength M`, and whose middle factorial is divisible by `10 ^ digitLength M` when `M ≥ 100`, has leading value at most `99`. A three-block witness whose trailing block is at least as long as the leading block and whose middle and trailing values are both at most `4` has leading value at most `99`. These bounds do not bound the leading value of a non-palindromic witness, and they do not bound every palindromic witness with three or more blocks.

For each fixed block count, a short-length palindromic leading-largest witness has bounded leading value. A small-middle witness with at most `41` middle blocks has leading value at most `99`. A long-trailing small-value witness with at most `40` middle blocks has leading value at most `99`. These bounds do not bound the leading value of a non-palindromic witness, and they do not bound every palindromic leading-largest witness.

A one-block palindromic member equals `1` or `2`. A two-block palindromic leading-largest witness is impossible. If `PalindromicBlockCountLeadingValueBounded k` holds, the leading-largest palindromic members with a `k`-block witness are finite. That per-count bound does not bound the leading value of a non-palindromic witness.

The per-count leading-value bound holds for block counts `0`, `1`, and `2`. A three-block leading-largest witness whose trailing value is at least `5` and whose trailing block is at least as long as the leading block has leading value at most `9999`. The remaining three-block length classes are not bounded, so the count-3 leading-value bound is not claimed. A small-middle witness whose middle factorial sum stays below the modulus has leading value at most `99`. These bounds do not bound the leading value of a non-palindromic witness.

If the palindromic leading-largest class is finite, `LeadingLargestFinite` holds exactly when the non-palindromic leading-largest class is finite. Non-palindromic finiteness follows from `NonPalindromicLeadingValueBounded`.

Once `LeadingValueBounded` holds, `leadingLargestFinite_of_leadingValueBounded` gives `LeadingLargestFinite`, and the palindromic leading-largest subclass is finite. The longer leading-largest class is then finite as well. `LeadingLargestFinite` is not claimed, because `LeadingValueBounded` is not proved.

`LeadingValueBounded` is equivalent to the conjunction of the palindromic and non-palindromic leading-value bounds. A palindromic small-remainder witness whose tail length equals the leading-block length has leading value at most `7`. That subclass bound does not give `LeadingLargestFinite`.

The hierarchy constraints apply to a leading-largest witness. The leading multiplicity is one plus the later copies of the leading value. If that multiplicity is `1`, the tail contains no block of that value. The canonical leading block has padding `0`. Later copies occupy at least `digitLength M` tail digits each, and the multiplicity cost is at most `2 * M^2 + 2`. When the remainder is below `M!`, the leftover equals `n % M!` and is at most the remaining digit budget times `(M - 1)!` for leading value at least `2`. These constraints bound repetition, digit cost, and the leftover. They do not bound the leading value, and `LeadingLargestFinite` is not claimed.

## Next check

Bound the leading value in the longer-than-block case, then apply `leadingLargestFinite_of_leadingValueBounded`. For the non-palindromic class, bound the non-palindromic leading value and apply `nonPalindromicLeadingLargestFinite_of_leadingValueBounded`.
