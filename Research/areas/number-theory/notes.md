# Notes: number-theory

## 2026-12-14 — Palindromic factorial-shift zero runs

- Source: `Research/sessions/2026-12-14T2313-palindromic-bushuev-zeros/examinations/01-zero-run.md`
- Summary: A palindromic `M! + r` with `r` smaller than `10^t` begins with the reversed digits of `r` followed by `t - digitLength r` zeros. The same leading digits occur in `M!` when the leading window stays inside the unchanged prefix. The leading-zero-run hypothesis is unproved.

## 2026-12-14 — Conditional finiteness of palindromic Bushuev members

- Source: `Research/sessions/2026-12-14T2313-palindromic-bushuev-zeros/examinations/03-conditional-finiteness.md`
- Summary: Under `FactorialLeadingZeroRunSublinear`, palindromic Bushuev members, the subclass with a palindromic parameter, and polynomial palindromic factorial shifts are finite. The hypothesis, `PalindromicMembersFinite`, and emptiness of the Bushuev-palindromic intersection are not claimed.


## 2026-12-14 — Palindromic members from Bushuev ideas

- Source: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`
- Summary: The last digit of a Bushuev witness equals the last digit of its parameter. A palindromic Bushuev witness therefore has parameter not ending in `0`. Emptiness of the intersection is not proved. `PalindromicMembersFinite` remains open.

## 2026-12-14 — Infinitude from the trailing construction

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`
- Summary: `infiniteSequence` proves `InfiniteSequence`. The constructed members are trailing-largest for large trailing values, so `TrailingValueBounded` and `TrailingLargestFinite` fail.

## 2026-12-14 — Maximal-value classes and trailing congruences

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/02-leading-intervals-trailing-congruences.md`
- Summary: Small block values constrain a congruence of the member. Fixed maximal-value classes are finite by the small-value bound. The literature construction is a trailing placement of a large value. Neither `FiniteSequence` nor `InfiniteSequence` is claimed.

## 2026-12-14 — Multiplicity as a factorial quotient

- Source: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/03-multiplicity-recovery.md`
- Summary: When the remainder of the non-maximal blocks is below `M!`, the multiplicity of `M` is the quotient of the member by `M!`. This does not decide finiteness of A182478.


## 2026-12-13 — Middle-band large remainders

- Source: `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/01-middle-band-discoveries.md`
- Summary: Written arguments exclude large remainders for leading values `8` through `12` and for `14`. `LargeRemainderMiddleBandTight` remains open. `LeadingValueBounded` is not claimed, and `LeadingPartBounded` is unchanged.


## 2026-12-13 — Finite members with block values at most 9

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`
- Summary: Members with a witness whose block values are all at most `9` are finite, because the digit length is bounded. `SmallValueMembers 4` is finite and is contained in that class. A member outside the class has a block of value at least `10` in every witnessing truncation. The intersections with the named categories and with each last-digit class of `seq` are finite. Finiteness of the sequence and of those categories is not claimed.

## 2026-12-13 — Combination conjectures from last digits and palindromes

- Source: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`
- Summary: A palindromic leading-smallest witness is conjectured to have leading value at most `4`, because leading value at least `5` forces last digit `0`. An odd last digit is conjectured to force an odd count of blocks of value `0` or `1`. These claims are unverified.

## 2026-12-13 — Last-digit combinations underneath 5!

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/04-last-digit-combinations.md`
- Summary: For last digit `L`, the counts of blocks of value `0` or `1`, `2`, `3`, and `4` satisfy `A + 2B + 6C + 4D ≡ L (mod 10)`. The count of values `0` or `1` has the same parity as `L`. Each last digit is produced by `125` residue classes, so the combinations are limited by that congruence.

## 2026-12-13 — Last-digit control by values underneath 5!

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md`
- Summary: Values less than `5` control the last digit completely. A nonzero last digit requires a block of value less than `5`. A last digit of `0` means those values contribute a multiple of `10`, and that control does not by itself force such a block.

## 2026-12-13 — Trailing-smallest value bound

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/05-edge-smallest.md`
- Summary: A trailing-smallest witness has trailing value at most `4`, and a mixed leading-largest trailing-smallest witness has the same trailing-value bound. A leading-smallest witness with leading value at least `5` has `10 ^ (S / 5)` dividing the member. Mixed finiteness follows from a bound on the mixed leading value, and that bound is not claimed.

## 2026-12-13 — Prime factorial moduli

- Source: `Research/sessions/2026-12-13T2134-prime-factorial-moduli/examinations/02-vanishing-trailing-residue.md`
- Summary: A lower bound on every block value forces the corresponding divisibility of the member. When every block value reaches the survival threshold, the trailing residue is `0`. A trailing value at least `5` cannot have every block value at least `5 * digitLength T`. This does not prove a uniform trailing-value bound, because a witness can contain a block below the threshold.

## 2026-12-13 — Leading-value bound route

- Source: `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/01-leading-value-inputs.md`
- Summary: `LeadingValueBounded` needs a small-remainder bound on every leading-largest witness, and a middle-band exclusion of large remainders for leading values at least `8`. A palindromic bound, or a non-palindromic-only bound, does not supply the global leading-value bound.

## 2026-12-13 — Non-palindromic trailing surviving-block constraints

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/03-nonpalindromic-trailing-bound.md`
- Summary: For trailing value at least `5`, the trailing block does not contribute to the surviving sum at modulus `10 ^ digitLength T`, that sum is nonzero, and some earlier block has value less than `5 * digitLength T`. If the sum is below the modulus, the trailing value is at most the number of surviving blocks times `(5 * digitLength T - 1)!`. That estimate does not bound the trailing value independently of the number of surviving blocks.

## 2026-12-13 — Non-palindromic trailing-largest finiteness

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/02-nonpalindromic-trailing-split.md`
- Summary: If the palindromic trailing-largest class is finite, trailing-largest finiteness is equivalent to finiteness of the non-palindromic trailing-largest class. The palindromic assumption does not by itself bound non-palindromic trailing values. A bound follows from the surviving-sum cases, and the modular hypotheses are already proved for every trailing-largest witness.

## 2026-12-13 — Non-palindromic leading-largest finiteness

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/01-nonpalindromic-leading-split.md`
- Summary: If the palindromic leading-largest class is finite, leading-largest finiteness is equivalent to finiteness of the non-palindromic leading-largest class. The palindromic assumption does not by itself bound non-palindromic leading values.

## 2026-12-13 — Palindromic leading-value constraints

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md`
- Summary: The last digit of a palindromic leading-largest member equals the first digit of `M`, and that digit equals `smallFactorialSum % 10`. If `M ≥ 10`, the last two digits are the reverse of the first two digits of `M`.

## 2026-12-13 — Palindromic finiteness reduction

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/17-palindromic-finiteness-reduction.md`
- Summary: Palindromic leading-largest members are finite if their leading values are bounded. Palindromic trailing-largest members are finite if their trailing values are bounded. `PalindromicMembersFinite` follows from a bound on the digit length.

## 2026-12-13 — Edge finiteness link

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md`
- Summary: Both edge classes share the last-digit residue from blocks of value less than `5` and the last-two-digit residue from blocks of value less than `10`. `EdgeFinitenessEquivalent` names the claim that the two finiteness statements are equivalent, and that claim remains open.

## 2026-12-13 — Finite or infinite

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md`
- Summary: The set of A182478 members is finite or infinite. Deciding which side holds remains the main research target.

## 2026-12-13 — Leading-largest slices

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`
- Summary: Members with a fixed leading block value and a leading-largest witness form a finite set, because digit length is bounded by comparing `D * M!` with `10^(D-1)`. The leading-largest class is finite if those leading values are bounded.

## 2026-12-13 — Leading-value prefix window

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`
- Summary: The leading digits of a positive leading-largest witness are the canonical digits of the leading value, and `n / 10^(D - L) = M`. The single-block case has leading value at most `2`. The leading value is still unbounded by the current argument when the number is longer than its leading block.

## 2026-12-13 — Large remainder comparison

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md`
- Summary: For leading values `2` through `6`, a remainder at least as large as the trailing place value cannot occur. If the prefix window lies entirely below `M!`, no such witness exists. The remaining comparison is `LargeRemainderResidual`.

## 2026-12-13 — Leading value seven

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: For leading value `7`, a remainder at least as large as the place value cannot occur. Tail lengths other than `3` are excluded by the tail bound or by the prefix window. Tail length `3` forces multiplicity `1` and three blocks of value `6`, whose sum `7200` does not match the four-digit number `7666`.

## 2026-12-13 — Prefix-window reductions

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md`
- Summary: The longer-than-block leading-value bound follows from a bound on the small-remainder case and a bound on the large-remainder case. The prefix identity does not by itself bound the leading value.

## 2026-12-13 — Middle tail band

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: A leading-value witness has tail length above the short-tail cutoff determined by the digit length of `M!`. A large remainder has tail length below the long-tail cutoff determined by the digit length of `(M - 1)!`. The remaining comparison is `LargeRemainderMiddleBand`.

## 2026-12-13 — Eventual exclusion and leading part

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/06-uniform-leading-value-fallback.md`
- Summary: If large remainders cannot occur from some leading value onward, the large-remainder side is bounded. If the leading part of `m * M!` is bounded on the small-remainder side, then `LeadingPartBounded` holds. Neither bound is proved.

## 2026-12-13 — Middle-band interval

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: A middle-band remainder lies between the place value and the tighter packed bound, and also above the forced window difference. If the lower end of that interval exceeds the packed bound, no such witness exists. The remaining comparison is `LargeRemainderMiddleBandTight`.

## 2026-12-13 — Remaining infinite class

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`
- Summary: If A182478 is infinite, then the longer leading-largest members, the trailing-largest members that are not leading-largest, or the middle-pivot members outside both edge classes are infinite. The equal-length leading-largest members are finite.

## 2026-12-13 — Trailing-largest slices

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md`
- Summary: Members with a fixed trailing block value and a trailing-largest witness form a finite set. The trailing-largest class is finite if those trailing values are bounded.

## 2026-12-13 — Trailing modular constraints

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: A trailing block of length `L` has value `n % 10^L`. The last digit of a member equals the sum of the factorials of blocks with value less than `5`, modulo `10`. The surviving factorial sum determines the trailing residue modulo `10^m`.

## 2026-12-13 — Trailing-value reconstruction

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: For trailing value at least `5`, `10^(digitLength T)` divides `T!`, and the trailing value equals the surviving factorial sum modulo that power of `10`. If the surviving sum is smaller than the modulus, the trailing value equals that sum.

## 2026-12-13 — Surviving-sum bound

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md`
- Summary: A bound on the surviving sum below the modulus, together with a bound on the large surviving-sum case, implies `TrailingModularBound`. Those bounds remain open.

## 2026-12-13 — Digit reversal equal to one or two

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md`
- Summary: If `digitReversal M = 1`, then `M = 10 ^ k` for some `k`. If `digitReversal M = 2`, then `M = 2 * 10 ^ k` for some `k`. A power of `10` is congruent to `1` modulo `3`, and twice a power of `10` is congruent to `2` modulo `3`, so neither is divisible by `3`.

## 2026-12-13 — Two-block emptiness and three-block residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md`
- Summary: A long-trailing two-block palindromic leading-largest witness with `M ≤ 9` equates an even number with an odd number. For `M ≥ 10`, the trailing value is `1`, `2`, or `4`. The cases `1` and `2` contradict divisibility by `3`, and the case `4` gives `n % 100 = 24` while the digits force `n % 100 = 4`. A three-block witness with `M ≥ 100` satisfies `U! + T! ≡ digitReversal M (mod 10 ^ digitLength M)`.

## 2026-12-13 — N-block palindromic residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`
- Summary: For `M ≥ 100`, an n-block palindromic leading-largest witness satisfies `middleFactorialSum middle + T! ≡ digitReversal M (mod 10 ^ digitLength M)`. If the trailing block has length `digitLength M` and `T!` is congruent to `T`, then `10 ^ digitLength M` divides the middle factorial sum.

## 2026-12-13 — Two-block palindromic emptiness and three-block residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/32-two-block-palindromic-base.md`
- Summary: A two-block palindromic witness is impossible, including when it is not leading-largest. A longer trailing block with leading value `1`, `2`, or `4` leaves the candidate trailing value `24`, and that case makes a power of `10` divisible by `3`. A three-block long-trailing residue with trailing value at least `5` forces the trailing value to equal the middle factorial, and the remaining value `24` forces `10 ^ digitLength M` to divide `24!`.

## 2026-12-13 — Palindromic suffix and the small remainder

- Source: `Research/sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md`
- Summary: The last digit of a palindromic leading-largest witness equals the first digit of `M`. When the tail length equals `digitLength M`, the remainder is below that place value, and `10 ^ digitLength M` divides `M!`, the remainder equals `digitReversal M`. The global leading-value bound remains unclaimed.

## 2026-12-13 — Surviving sum of 145

- Source: `Research/sessions/2026-12-13T2110-trailing-surviving-sum/examinations/01-below-modulus-counterexample.md`
- Summary: The witness `145` with blocks `1`, `4`, and `5` has trailing value `5`. At modulus `10`, the surviving sum is `25`, which is at least the modulus. The digits reverse to `541`, so the witness is not a palindrome. The claim that every surviving sum stays below the modulus is false.

## 2026-12-13 — Small-remainder leading values

- Source: `Research/sessions/2026-12-13T2036-nonpalindromic-leading/examinations/04-leading-part-bounded.md`
- Summary: A small-remainder leading-largest witness with remainder zero has leading value at most `4`. If the place value divides `m * M!` and the leading value is at least `4`, a remainder below the place value cannot occur. `LeadingPartBounded` remains open and reduces to the positive-remainder case.

## 2026-12-13 — Prime valuations of block factorials

- Source: `Research/sessions/2026-12-13T2126-zero-prime-factorial-ranking/examinations/02-prime-factorial-moduli.md`
- Summary: If every block value is at least a prime `p`, then `p` divides every block factorial and divides the member. The condition depends on size relative to `p`, not on whether the value is prime. A block survives modulus `10^m` only when its value is less than `5m`.

## 2026-12-13 — Modular classes of surviving values

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`
- Summary: A block whose value is at least a positive modulus contributes `0` modulo that modulus. The member is congruent to the factorials of the surviving values. The counts occupy a residue class modulo `2`, `3`, `4`, `5`, `6`, `8`, `9`, and `10`, and those classes limit the counts.

## 2026-12-13 — Last-digit classes modulo 10, 2, and 5

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/06-last-digit-classes.md`
- Summary: The last digit is the class modulo `10`. It determines the class modulo `2`, which is the parity of the count of values `0` or `1`, and the class modulo `5`, which is `A + 2B + C + 4D` modulo `5`.

## 2026-12-14 — Characterization after infinitude

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/07-blockfactorion-questions.md`
- Summary: Infinitude is proved. The next number-theoretic goal is to characterize the constructions that generate block factorions, and to decide which remaining constructions are infinite after the Bushuev members are excluded.

## 2026-12-13 — Last-digit classes and finite partitions

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md`
- Summary: If every last-digit class of a category is finite, then the category is finite. A palindrome does not end in `0`, so palindromic finiteness follows from the classes of last digits `1` through `9`. The classes themselves are not claimed to be finite.
