# Session summary: 2026-12-13T2036-nonpalindromic-leading

## Examinations

- [01: Non-palindromic leading-largest split](examinations/01-nonpalindromic-leading-split.md) — the leading-largest class splits into palindromic and non-palindromic parts, and non-palindromic finiteness follows from a bound on the non-palindromic leading value
- [02: Non-palindromic trailing-largest split](examinations/02-nonpalindromic-trailing-split.md) — the trailing-largest class splits into palindromic and non-palindromic parts, and non-palindromic finiteness follows from a bound on the non-palindromic trailing value

## Areas touched

- combinatorics
- number-theory
- lean-formalization
- computation

## Ideas

- Non-palindromic leading-largest finiteness
- Non-palindromic trailing-largest finiteness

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
