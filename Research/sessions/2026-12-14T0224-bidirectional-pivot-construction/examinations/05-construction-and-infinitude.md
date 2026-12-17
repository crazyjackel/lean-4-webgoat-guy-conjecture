# Examination 05: Construction and infinitude

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:32:00+00:00
- Areas: literature, lean-formalization, combinatorics, number-theory
- Request: Decide whether the trailing construction works and whether it can prove infinitude, then formalize it for `IsMember`.

## Question

Does the trailing construction near large factorials work, and can it prove that A182478 is infinite?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`: the external witness translates to `IsMember` by reversing blocks and the block list. Compilation of the external file was unchecked.
- `Research/ideas/constructions/literature-construction-near-factorials.md`: formalizing the construction in this project is the next step.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/TrailingLargest.lean`, `/tmp/extended_factorions/ExtendedFactorions.lean`, Mathlib `Data/Nat/Digits/Lemmas.lean`, `Data/Nat/Factorial/Basic.lean`, `Data/Set/Finite/Lattice.lean`
- Searches: `length_digitsAppend`, `factorial_le_pow`, `factorial_mul_pow_sub_le_factorial`, `infinite_of_not_bddAbove`, `TrailingLargestWithValue`, `TrailingValueBounded`
- Commands: none at the time of this note. The formalization is checked separately.

## Findings

- The trailing construction works as a mathematical argument. For every `M` at least `max (10 ^ 11) (max (40 * 99!) (2 * 10 ^ 200))`, the source constructs `r` and a least-significant-first witness of `M! + r` whose first block is `Nat.digits 10 M` and whose other blocks have length at most two.
- The written steps cover the pair covering, the zero-pair interval, the trailing-zero reserve, the choice of `r` congruent to `M` modulo `10 ^ (Nat.digits 10 M).length`, the absence of a carry into the nonzero prefix, the interval membership of `r - S`, and the factorial sum `M! + r`.
- Reversing each block and reversing the block list turns that witness into an `IsMember` witness. The trailing block then has value `M`.
- The constructed numbers are unbounded, because `M! + r ≥ M! ≥ M` and `M` can be chosen above any bound. After the translation, that argument proves `InfiniteSequence`.
- For `M > 99`, every other constructed block has value at most `99`, so the translated witness is trailing-largest. Unbounded trailing values then refute `TrailingValueBounded` and `TrailingLargestFinite`.
- These conclusions are not yet theorems of this project. The external file targets Lean `v4.35.0`, and compilation of that file remains unchecked. The proof in this project has to be checked by the kernel on Lean `v4.33.1`.
- `InfiniteSequence` is claimed only after that theorem compiles.

## Literature step map

1. Pair digits so a split and a merge give different factorial sums, with difference at most `99!`. — `pair_values`
2. A run of zero pairs realizes every sum from half the run length through the run length. — `zeros_cover`
3. Switching prefix pairs one at a time produces overlapping intervals. — `cover_pairs`
4. `M!` has enough trailing zeros, and its digit count grows faster than the reserved suffix. — `ten_pow_dvd_factorial`, `factorial_length_lower`, `digit_bounds`
5. Reserve a suffix, choose `r` congruent to `M` modulo `10 ^ digitLength M`, and keep `r` inside that suffix. — `construct`
6. The last digits of `r` spell `M`. Use them as the final block, and split the preceding reserved digits into singletons. — `construct`
7. Choose a prefix partition whose factorial sum is the correction minus the singleton cost. — `construct`
8. The constructed numbers are unbounded, so the set is infinite. — `unbounded`, `infinite`

## Ideas generated

- Literature construction near factorials — `Research/ideas/constructions/literature-construction-near-factorials.md`
- Prove A182478 finite or infinite — `Research/ideas/constructions/prove-a182478-finite-or-infinite.md`

## Open points

- Formalize the translation, the covering lemmas, the construction, and `InfiniteSequence`.
- Claim `InfiniteSequence` only after the theorem compiles.
