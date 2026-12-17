# Examination 02: Placement decision axes

- Session: 2026-12-15T2120-concatenation-theory-layout
- Date: 2026-12-16T19:14:00-05:00
- Areas: combinatorics, lean-formalization
- Request: Add palindromic, largest-count, largest-position, smallest-position, and single-digit placement decisions for a general concatenation witness.

## Question

Which placement facts follow from the concatenation equation alone, and which of them recover the existing A182478 predicates?

## Prior notes consulted

- `Research/sessions/2026-12-15T2120-concatenation-theory-layout/examinations/01-concatenation-layout.md`: membership is `Concatenation.Problem`, and A182478 is `factorialAddition`.
- `Project/Workspace/Common/Membership.lean`: `LeadingIsLargest`, `TrailingIsLargest`, and `HasMiddlePivot` compare block factorials.
- `Project/Workspace/Edge/Smallest.lean`: leading and trailing smallest compare block factorials. Middle smallest was not defined.
- `Project/Workspace/Factorion/OneDigit.lean`: `OneDigitBlocks` says every block has length `1`.

## Evidence

- Sources inspected: `Project/Generalization/Concatenation/Basic.lean`, `Placement.lean`, `FactorialPlacement.lean`, `Project/Workspace/Palindromic/Basic.lean`.
- Commands: `lake build Project.Generalization.Concatenation.Placement` and `lake build Project.Generalization.Concatenation.FactorialPlacement` succeeded.

## Findings

- Blocks are compared by `weight P b = P.unary (blockValue P b)`. For `factorialAddition` this equals `A182478.blockFactorial`. Verified by `weight_factorial`.
- Palindromic and non-palindromic digit strings partition the membership set. A factorial-addition member is palindromic in this sense exactly when `decimalDigits n` equals its reverse, and that agrees with `digitReversal n = n` by `palindromicMembers_iff_digitReversal`, using `palindrome_digits`.
- A nonempty block list is single-largest or many-largest, and not both. Single-largest means one index attains the maximum unary image.
- Every nonempty block list has a largest block in leading, trailing, or middle position. The three predicates overlap when several blocks attain the maximum. A one-block list is both edges. When the maximum is unique and the list has length at least `2`, exactly one position holds. The same facts hold for the minimum. Middle smallest is new.
- For a witness, either every block has length `1` or some block has length at least `2`.
- `leadingLargest_factorial`, `trailingLargest_factorial`, `middleLargest_factorial`, `leadingSmallest_factorial`, `trailingSmallest_factorial`, and `singleDigitBlocks_factorial` identify the general predicates with `LeadingIsLargest`, `TrailingIsLargest`, `HasMiddlePivot`, `LeadingIsSmallest`, `TrailingIsSmallest`, and `OneDigitBlocks`. The corresponding membership sets agree as well.

## Literature step map

Not applicable.

## Ideas generated

- Concatenation theory — `Research/ideas/radix-factorions/concatenation-theory.md`

## Open points

- Finiteness or infinitude of these placement sets inside `S(factorial, +, 10)` remains the placement question. The numeric bounds that decide the factorial case stay in `Project/Workspace`.
