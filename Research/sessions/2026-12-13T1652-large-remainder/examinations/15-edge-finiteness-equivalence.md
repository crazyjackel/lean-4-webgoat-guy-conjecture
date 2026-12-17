# Examination 15: Edge-finiteness equivalence

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: number-theory, factorials, combinatorics, lean-formalization, mathlib
- Request: Link leading-largest and trailing-largest finiteness.

## Question

Does finiteness of one edge class imply finiteness of the other?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md`: block-order reversal preserves the factorial sum and swaps the two largest-block predicates. Digit reversal changes the number unless the digits form a palindrome.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`: the last digit of a member equals the small-factorial sum modulo `10`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md`: the infinite-class split does not say that the two edge classes are finite together.

## Evidence

- Sources inspected: `Project/A182478/EdgeLink.lean`, `Project/A182478/TrailingLargest.lean`
- Searches: local declarations for `smallFactorialSum`, `hundred_dvd_factorial_of_ten_le`, `LeadingLargestFinite`, and `TrailingLargestFinite`
- Mathlib: `Nat.add_mod`, `Nat.mod_eq_zero_of_dvd`
- Commands: `just check-file Project/A182478/EdgeLink.lean` succeeded; `just check` succeeded

## Findings

- Verified: the last digit of a leading-largest member equals `smallFactorialSum` modulo `10`. The same residue holds for a trailing-largest member, and it equals the last digit of the trailing value.
- Verified: blocks of value at least `10` have factorials divisible by `100`. The last two digits of any member equal `lowFactorialSum` modulo `100`, the sum of factorials of blocks with value less than `10`.
- Verified: `sharedResidueConstrainsEdges` records that this residue constrains both edge classes. The residue does not bound the leading value or the trailing value, because the number of small blocks can grow.
- Named: `EdgeFinitenessEquivalent` is the claim that `LeadingLargestFinite` and `TrailingLargestFinite` are equivalent.
- Verified: `EdgeFinitenessEquivalent` implies each finiteness statement from the other.
- Verified: if `PalindromicEdgeTransfer` holds, then the palindromic members of either edge class are finite whenever either full edge class is finite.
- The reversal argument preserves the factorial sum and changes the number unless the digits are a palindrome. The shared residue applies to both classes and does not transfer infiniteness from one class to the other.
- `EdgeFinitenessEquivalent` remains unproved. `LeadingLargestFinite`, `TrailingLargestFinite`, `LeadingValueBounded`, `TrailingValueBounded`, `FiniteSequence`, and `InfiniteSequence` remain unproved.
- The infinite-class split is a different statement: if `seq` is infinite, one of the remaining classes is infinite.

## Literature step map

Not applicable.

## Ideas generated

- Edge finiteness link — `Research/ideas/membership-classes/edge-finiteness-link.md`

## Open points

- Prove or refute `EdgeFinitenessEquivalent`.
- Prove or refute `PalindromicEdgeTransfer`.
- Bound the leading value and the trailing value.
