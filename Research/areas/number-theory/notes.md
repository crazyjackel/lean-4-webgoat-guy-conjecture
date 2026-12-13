# Notes: number-theory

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
