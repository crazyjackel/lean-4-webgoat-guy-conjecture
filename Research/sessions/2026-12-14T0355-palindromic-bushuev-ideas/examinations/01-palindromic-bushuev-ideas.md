# Examination 01: Palindromic members from Bushuev ideas

- Session: 2026-12-14T0355-palindromic-bushuev-ideas
- Date: 2026-12-14T04:01:00+00:00
- Areas: number-theory, combinatorics, factorials, computation, literature, lean-formalization
- Request: From the Bushuev construction, can some ideas be used to find palindromic block factorions?

## Question

Can the Bushuev construction, or the ideas used in it, produce or locate palindromic block factorions?

## Prior notes consulted

- `Research/ideas/constructions/bushuev-construction.md`: a Bushuev member is `m! + r` for `m` at least `factorialConstructionThreshold`, with trailing-block value `m` and other blocks of length at most two.
- `Research/ideas/membership-classes/palindromic-members-finite.md`: palindromic members have equal first and last digits, and a palindromic leading block of value `M` forces the last `digitLength M` digits to be the reverse of the digits of `M`.
- `Research/ideas/constructions/remaining-constructions-after-bushuev.md`: palindromic members outside the Bushuev construction remain a candidate after the Bushuev family is excluded.
- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/08-bushuev-construction.md`: `bushuevMembers_infinite` proves that the Bushuev members are infinite, and each of them is trailing-largest.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`: palindromic members of digit length `1` are `1` and `2`, and there is no two-digit palindromic member.
- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`: the literature construction reserves a trailing suffix, chooses `r` congruent to `M` modulo `10 ^ digitLength M`, and partitions the preceding digits into blocks of length at most two.

## Evidence

- Sources inspected: `Project/BlockFactorion/Bushuev.lean`, `Project/Workspace/Bushuev/SuffixConstruction.lean`, `Project/Workspace/Bushuev/IntervalCover.lean`, `Project/Workspace/Bushuev/InfiniteFromFactorials.lean`, `Project/Workspace/Palindromic/Basic.lean`, `Project/Workspace/Palindromic/Suffix.lean`, `Project/Workspace/Edge/Link.lean`, `Project/BlockFactorion/Classes/Palindromic.lean`, `Project/BlockFactorion/Remainder.lean`, `Project/Workspace/Palindromic/Bushuev.lean`
- Literature: Lev Bushuev, *Extended Factorions Near Every Sufficiently Large Factorial*, 9 December 2026. The paper constructs a number near `M!` whose final block is `M`. It does not discuss palindromic members.
- OEIS: [A182478](https://oeis.org/A182478) and the table of 53 listed terms at `https://oeis.org/A182478/a182478_1.txt`.
- Searches: `IsBushuevWitness`, `BushuevMembers`, `digitReversal`, `mod_ne_zero_of_digitReversal_eq`, `palindromic_suffix_eq_reverse_leading`, `pair_values`, `zeros_cover`, `cover_pairs`
- Commands: `just check-file Project/Workspace/Palindromic/Bushuev.lean` succeeded. `lake build Project` succeeded. `#print axioms` for `bushuevWitness_mod10_eq_parameter`, `palindromic_bushuevWitness_parameter_mod_ne_zero`, and `palindromic_bushuevMember_parameter_mod_ne_zero` reports `propext`, `Classical.choice`, and `Quot.sound`.
- Computation: an exhaustive partition check of decimal palindromes of length `1` through `14`, and a palindrome check of the 53 listed OEIS terms. These checks are computational evidence only.

## Findings

- The Bushuev construction does not directly produce palindromic members. Its ideas can still guide a search for them.
- A Bushuev witness satisfies `IsBushuevWitness`: the parameter `m` is at least `factorialConstructionThreshold`, the least-significant digits begin with `Nat.digits 10 m`, the other blocks have length at most two, and the number is `m! + r` for some `r`. Verified by the definition in `Project/BlockFactorion/Bushuev.lean`.
- The last digit of a Bushuev witness equals the last digit of its parameter. `bushuevWitness_mod10_eq_parameter` proves `n % 10 = m % 10`. Verified by the build.
- A palindrome does not end in `0`. This is `mod_ne_zero_of_digitReversal_eq` in `Project/Workspace/Edge/Link.lean`. Verified by the existing theorem.
- A palindromic Bushuev witness has parameter not ending in `0`. `palindromic_bushuevWitness_parameter_mod_ne_zero` proves `m % 10 ≠ 0`. `palindromic_bushuevMember_parameter_mod_ne_zero` records the same condition for every Bushuev witness of a palindromic member. Verified by the build. This condition does not prove that the intersection is empty.
- For a constructed number, the digit identity in `construct` is `Nat.digits 10 m ++ suffix ++ (List.replicate (2 * k) 0 ++ xs) = Nat.digits 10 (m! + r)`, with `k = 99!`. Adding `r` changes only the reserved trailing digits, so the leading digits remain those of `m!`. This is a written reading of `Project/Workspace/Bushuev/SuffixConstruction.lean`. It is not a new Lean theorem.
- If such a constructed number is a palindrome, the following are necessary. These conditions are written arguments, not formalized theorems.
  - The first `digitLength m` digits of `m!` are the reverse of the digits of `m`.
  - The reserved suffix is mirrored by the next leading digits.
  - The constructed zero run of length `2 * 99!` is mirrored by a zero run of the same length near the leading side.
- These necessary conditions are not a proof that `BushuevMembers ∩ PalindromicMembers` is empty. An accidental palindrome would be a palindromic member. The construction does not force that coincidence, and one coincidence would not give an infinite palindromic family.
- Digit reversal of a Bushuev member does not preserve membership in general, because reversing digits changes block values unless the blocks are digit palindromes. The existing transfer theorems require digit-palindromic blocks.
- A palindromic leading block of value `M` forces the last `digitLength M` digits to be the reverse of the digits of `M`. This is `palindromic_suffix_eq_reverse_leading`. A search can start from candidates whose leading digits are `M` and whose trailing digits are the reverse of `M`, then test the factorial-sum condition.
- Pair splitting and merging, as in `pair_values`, `zeros_cover`, and `cover_pairs`, can tune the factorial sum of a candidate digit string. The partition need not itself be symmetric, because palindromicity constrains the digits.
- If a construction is required to keep a symmetric partition, mirrored zero pairs change the sum in tandem. That analogue has less freedom than the one-sided Bushuev reservoir.
- A correction can rewrite low digits, but a palindrome then requires the leading digits to be the reverse of those rewritten digits. The leading digits of a number near a large factorial are fixed by that factorial, so the Bushuev parameter cannot be varied freely inside the palindromic class.
- A direct analogue near `M!` is obstructed for large `M`: the number would have to begin with the digits of `M` and end with their reverse, while also staying close to a factorial whose leading digits are fixed.
- Among the 53 terms listed by OEIS A182478, the only palindromes are `1` and `2`. This is computational evidence only.
- An exhaustive partition check of decimal palindromes of length `1` through `14` found block-factorion membership only for `1` and `2`, with witnesses `[1]` and `[2]`. The candidate counts are `9`, `9`, `90`, `90`, `900`, `900`, `9000`, `9000`, `90000`, `90000`, `900000`, `900000`, `9000000`, and `9000000`. This is computational evidence only. It does not prove finiteness, emptiness beyond length `14`, or `PalindromicMembersFinite`.
- `PalindromicMembersFinite`, infinitude of palindromic members, and emptiness of the Bushuev-palindromic intersection are not claimed.

## Literature step map

1. Pair digits so a split and a merge give different factorial sums — `pair_values`.
2. A run of zero pairs realizes every sum from half the run length through the run length — `zeros_cover`.
3. Switching prefix pairs one at a time produces overlapping intervals — `cover_pairs`.
4. Reserve a suffix, choose `r` congruent to `M` modulo `10 ^ digitLength M`, and keep `r` inside that suffix — `construct`.
5. The last digits of `r` spell `M`. Use them as the final block — `construct`.
6. The constructed numbers are unbounded — `bushuevMembers_infinite`.
7. The paper does not impose palindromicity. The palindrome conditions above are a comparison with that construction, not a step of the paper.

## Ideas generated

- Palindromic search from Bushuev ideas — `Research/ideas/membership-classes/palindromic-bushuev-search.md`

## Open points

- Decide whether `BushuevMembers ∩ PalindromicMembers` is empty.
- Formalize the leading-digit and mirrored zero-run conditions for constructed witnesses, if a later argument needs them.
- Search palindromic candidates whose leading digits are `M` and whose trailing digits are the reverse of `M`, without treating a bounded search as a proof.
- `PalindromicMembersFinite` remains open.
