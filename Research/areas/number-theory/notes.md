# Notes: number-theory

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
