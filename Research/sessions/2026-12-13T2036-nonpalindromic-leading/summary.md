# Session summary: 2026-12-13T2036-nonpalindromic-leading

## Examinations

- [01: Non-palindromic leading-largest split](examinations/01-nonpalindromic-leading-split.md) — the leading-largest class splits into palindromic and non-palindromic parts, and non-palindromic finiteness follows from a bound on the non-palindromic leading value
- [02: Non-palindromic trailing-largest split](examinations/02-nonpalindromic-trailing-split.md) — the trailing-largest class splits into palindromic and non-palindromic parts, and non-palindromic finiteness follows from a bound on the non-palindromic trailing value
- [03: Non-palindromic trailing-largest boundedness](examinations/03-nonpalindromic-trailing-bound.md) — bounded trailing-block length, one-digit trailing blocks, and bounded block length give finite subclasses, and the uniform trailing-value bound remains open
- [04: Leading-part bound](examinations/04-leading-part-bounded.md) — remainder zero implies leading value at most `4`, a short tail is impossible for leading value at least `5`, and the positive-remainder bound remains open
- [05: Leading-smallest and trailing-smallest witnesses](examinations/05-edge-smallest.md) — a trailing-smallest witness has trailing value at most `4`, mixed slices of fixed leading value are finite, and mixed finiteness follows from a bound on the mixed leading value

## Areas touched

- combinatorics
- number-theory
- lean-formalization
- computation
- factorials

## Ideas

- Non-palindromic leading-largest finiteness
- Non-palindromic trailing-largest finiteness
- Leading part bounded
- Leading-smallest members
- Trailing-smallest members
- Leading-largest trailing-smallest class

## Carry forward

- If the palindromic leading-largest class is finite, `LeadingLargestFinite` holds exactly when the non-palindromic leading-largest class is finite.
- Non-palindromic leading-largest finiteness follows from `NonPalindromicLeadingValueBounded`.
- Equal-length non-palindromic leading-largest members are empty, and every non-palindromic leading-largest member has a witness longer than its leading block.
- The remaining non-palindromic gap is `NonPalindromicLeadingPartBounded` together with `NonPalindromicPrefixWindowLargeRemainderBounded`.
- Palindromic leading-largest finiteness does not by itself prove non-palindromic leading-largest finiteness.
- If the palindromic trailing-largest class is finite, `TrailingLargestFinite` holds exactly when the non-palindromic trailing-largest class is finite.
- Non-palindromic trailing-largest finiteness follows from `NonPalindromicTrailingValueBounded`.
- Single-block non-palindromic trailing-largest members are empty, and every non-palindromic trailing-largest member has a witness whose trailing block is shorter than the whole digit string.
- Non-palindromic slices of trailing value at most `1` are empty.
- The remaining non-palindromic trailing gap is a bound on non-palindromic trailing values, through `NonPalindromicTrailingSurvivingSumBelowModulus`, `NonPalindromicTrailingSurvivingSumBounded`, and `NonPalindromicTrailingSurvivingSumLarge`.
- Palindromic trailing-largest finiteness does not by itself prove non-palindromic trailing-largest finiteness.
- Every block of a trailing-largest witness with trailing value at least `2` has value at most that trailing value.
- Non-palindromic trailing-largest members with a trailing block of length at most `L` are finite, and the one-digit trailing subclass is finite.
- For trailing value at least `5`, the surviving sum is nonzero, and some earlier block has value less than `5 * digitLength T`.
- If the surviving sum is below the modulus, the trailing value is at most the number of surviving blocks times `(5 * digitLength T - 1)!`.
- Non-palindromic trailing-largest members with a witness whose blocks all have length at most `L` are finite.
- A uniform bound on the non-palindromic trailing value remains open, including witnesses whose trailing block is arbitrarily long.
- Remainder zero forces every block to have the leading value, and that case has leading value at most `4`.
- A small remainder with leading value at least `5` and tail length at most `M / 5` is impossible.
- `LeadingPartBounded` follows from a bound on the positive-remainder case. That bound is named `LeadingPartPositiveRemainderBounded` and remains open.
- `LeadingPartBounded` is not proved. A quotient bound, once available, hands off to the existing leading-value lemmas.
- A trailing-smallest witness has trailing value at most `4`. A mixed leading-largest trailing-smallest witness therefore has trailing value at most `4`.
- Each mixed slice of fixed leading value is finite. A bound on the mixed leading value implies finiteness of the mixed class. That value bound is not claimed.
- Fixed smallest-value slices are not finite by the largest-slice argument. Finiteness of the leading-smallest and trailing-smallest classes is not claimed.
- A leading-smallest witness with leading value at least `5` has `10 ^ (S / 5)` dividing the member. That divisibility does not yet bound the leading-smallest value.
