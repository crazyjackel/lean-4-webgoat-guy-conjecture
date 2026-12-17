# Idea: Combination conjectures

- Status: inbox
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2206-combination-conjectures/examinations/01-combination-conjectures.md`

## Statement

The listed ideas combine into further conjectures. Each claim below is unverified.

Smallest edges and last digits:

- A trailing-smallest witness with trailing value at least `2` has every block value at least `2`, so the member has even last digit. An odd last digit forces trailing value `0` or `1`.
- The same parity applies to a leading-smallest witness with leading value at least `2`, and to a mixed witness whose trailing value is at least `2`.
- A trailing-smallest witness with trailing value `4` has last digit equal to `4` times the number of blocks of value `4`, modulo `10`, so that count is determined modulo `5` by the last digit.

Smallest edges and palindromes:

- A palindromic leading-smallest witness has leading value at most `4`, because leading value at least `5` forces last digit `0`.
- A palindromic mixed witness with trailing value at least `2` has even last digit, hence even first digit.
- A palindromic leading-smallest witness with leading value at least `2` has even first digit.

Small values:

- Mixed finiteness reduces to mixed witnesses with leading value at least `10`, because leading value at most `9` puts the member in `SmallValueMembers 9`.
- Trailing-largest finiteness reduces to trailing value at least `10`, because trailing value at most `9` puts the member in `SmallValueMembers 9`.
- A middle-pivot witness whose maximal block value is at most `9` lies in `SmallValueMembers 9`. An infinite middle-pivot family needs a maximal block value at least `10`.

Equal edges and the opposite mixed class:

- A witness that is both leading-largest and leading-smallest, with leading value at least `2`, has every block equal to that value, remainder zero, and leading value at most `4`. The same holds for a witness that is both trailing-largest and trailing-smallest with trailing value at least `2`.
- A witness that is both leading-smallest and trailing-smallest has equal edge factorials. For edge values at least `2`, the edge values agree.
- The opposite mixed class is leading-smallest and trailing-largest. Its block values lie between the two edge values when both are at least `2`. A palindromic witness of this class has leading-smallest value at most `4`.
- Block reversal swaps the mixed class with the opposite mixed class, and changes the number unless the digits form a palindrome.
- A member in the leading-largest and trailing-smallest intersection, outside the mixed class, has a separate trailing-smallest witness of trailing value at most `4`. The open part has leading value at least `10`.

Pivot trees, padding, and residues:

- A middle pivot of value at least `5` contributes `0` to the last digit, which is then the sum of the side contributions from values less than `5`.
- A bounded unmatched set on a centered pivot may limit the side patterns.
- A bounded palindromic block count bounds palindromic pivot-tree depth.
- A padding zero preserves the factorial sum and changes the number, so only matching digit strings can be members.
- Palindromic digit-palindrome blocks match a leading padding zero with a trailing padding zero.
- Surviving blocks for trailing value at least `10` can be grouped by trailing-zero count.
- A leading-largest witness with leading value at least `10` has last two digits determined by blocks of value less than `10`.
- An odd member has an odd number of blocks of value `0` or `1` in every witnessing truncation.
- A positive small remainder with leading value at least `5` and nonzero last digit has a remainder block of value less than `5`.
- A large remainder with nonzero last digit requires a block of value less than `5`.

## Motivation

A combination can constrain a value, a last digit, or a class that neither idea constrains alone. The combinations already recorded are the leading-value assembly, the palindromic and non-palindromic splits, the edge-finiteness link, and the last-digit finite-union pattern.

## Next check

Keep each combination conjecture attached to one placement inside `S(factorial, +, 10)`: a smallest edge, a last digit, a palindrome, a small value, or a pivot.
