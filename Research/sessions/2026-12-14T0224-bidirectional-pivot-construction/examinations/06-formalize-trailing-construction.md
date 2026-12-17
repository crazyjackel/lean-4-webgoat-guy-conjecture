# Examination 06: Formalization of the trailing construction

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:32:00+00:00
- Areas: lean-formalization, literature, combinatorics, number-theory, mathlib, project-infrastructure
- Request: Formalize the trailing construction near large factorials and prove infinitude.

## Question

Can the trailing construction be checked on this project's toolchain, and does that proof establish `InfiniteSequence`?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/05-construction-and-infinitude.md`: the source argument works, and infinitude follows after a proof for `IsMember`.
- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`: reversing each block and reversing the block list translates a least-significant witness into `IsMember`.

## Evidence

- Sources inspected: `Project/A182478/LeastSignificantWitness.lean`, `Project/A182478/FactorialIntervalCover.lean`, `Project/A182478/FactorialSuffixConstruction.lean`, `Project/A182478/InfiniteFromFactorials.lean`, `Project.lean`
- Searches: `length_digitsAppend`, `isMember_of_leastSignificant`, `infiniteSequence`, `not_trailingValueBounded`, `not_trailingLargestFinite`
- Commands: `lake build Project` succeeded. `#print axioms` reports that `infiniteSequence`, `not_trailingValueBounded`, and `not_trailingLargestFinite` depend on `propext`, `Classical.choice`, and `Quot.sound`.

## Findings

- `isMember_of_leastSignificant` proves that a positive number with a least-significant witness is an `IsMember`, after each block is reversed and the block list is reversed.
- `cover_pairs`, `zeros_cover`, and `pair_values` formalize the short-block covering argument.
- `construct` and `exists_final_block` produce, for every `m` at least `factorialConstructionThreshold`, a number `m! + r` with a least-significant witness whose first block is `Nat.digits 10 m`.
- `member_of_final_block` translates that witness into `IsMember`.
- `exists_member_above` produces a member above any bound. `infiniteSequence` proves `InfiniteSequence`.
- `constructed_trailing_largest` proves that the translated witness is trailing-largest for `m` above the threshold. `not_trailingValueBounded` and `not_trailingLargestFinite` follow.
- The proofs are sorry-free. The toolchain and Mathlib remain `v4.33.1`.
- Compilation of the external file remains unchecked. The theorem in this project is the checked proof.
- The general rule for distributing later pivots remains open. This construction is the trailing placement used for the infinitude proof.

## Literature step map

1. Pair digits so a split and a merge give different factorial sums, with difference at most `99!`. — `pair_values`
2. A run of zero pairs realizes every sum from half the run length through the run length. — `zeros_cover`
3. Switching prefix pairs one at a time produces overlapping intervals. — `cover_pairs`
4. `M!` has enough trailing zeros, and its digit count grows faster than the reserved suffix. — `ten_pow_dvd_factorial`, `factorial_length_lower`, `digit_bounds`
5. Reserve a suffix, choose `r` congruent to `M` modulo `10 ^ digitLength M`, and keep `r` inside that suffix. — `construct`
6. The last digits of `r` spell `M`. Use them as the final block, and split the preceding reserved digits into singletons. — `construct`
7. Choose a prefix partition whose factorial sum is the correction minus the singleton cost. — `construct`
8. The constructed numbers are unbounded, so the set is infinite. — `exists_member_above`, `infiniteSequence`

## Ideas generated

- Literature construction near factorials — `Research/ideas/constructions/literature-construction-near-factorials.md`
- Prove A182478 finite or infinite — `Research/ideas/constructions/prove-a182478-finite-or-infinite.md`

## Open points

- The general distribution rule for later pivots remains open.
- Leading-largest finiteness remains a separate question. The infinitude proof uses trailing-largest witnesses.
