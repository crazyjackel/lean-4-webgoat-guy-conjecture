# Examination 04: Literature construction and definition check

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:24:33+00:00
- Areas: literature, lean-formalization, combinatorics, number-theory, mathlib, project-infrastructure
- Request: Check the December 2026 construction that starts from a maximal value `M` against this project's definition of A182478.

## Question

Does the construction of extended factorions near large factorials produce witnesses of `IsMember`, and does the digit-order encoding translate to this project's definition?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/03-pivot-equation-maximal-classes.md`: a construction for unbounded maximal values would produce unbounded members.
- `Research/ideas/trailing-bounds/trailing-value-bounded.md`: `TrailingValueBounded` bounds the trailing block value of a trailing-largest witness.
- `Research/ideas/trailing-bounds/trailing-largest-finite.md`: `TrailingLargestFinite` follows from a bound on the trailing value.
- `Research/areas/literature/index.md`: earlier literature notes record the OEIS definition.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/FactorialHierarchy.lean`, `.lake/packages/mathlib/Mathlib/Data/Nat/Digits/Defs.lean`, `.lake/packages/mathlib/Mathlib/Data/Nat/Digits/Lemmas.lean`, `lean-toolchain`, `lakefile.toml`
- Literature: *Extended Factorions Near Every Sufficiently Large Factorial*, TeX source `extended-factorions.tex`, and the accompanying file `ExtendedFactorions.lean`, from `https://github.com/levbush-math/extended_factorions`. The research request attributes the paper to Lev Bushuev and dates it 9 December 2026. The TeX source has an empty author field and no date. The repository owner is `levbush-math`, and the repository was created on 2026-12-10.
- Local copies used for the line-level check: `/tmp/extended_factorions/ExtendedFactorions.lean`, SHA-256 `dc2d41a616ff7dc037a31e42f1280bb662885faf255118e9ed8e5685c4c19031`; `/tmp/extended_factorions/extended-factorions.tex`, SHA-256 `4ec734406281fdff448486969ce4c536c522f30d7d0acea505a53412f3438874`.
- Searches: `IsMember`, `IsTruncation`, `blockValue`, `decimalDigits`, `TrailingIsLargest`, `TrailingValueBounded`, `ofDigits_append`, `ofDigits_digits`, `digits_base_pow_mul`, `digitsAppend`, `digits_append_zeroes_append_digits`
- Commands: `elan toolchain list` reports only `leanprover/lean4:v4.33.1`. `lean --version` reports Lean 4.33.1. The external `lean-toolchain` is `leanprover/lean4:v4.35.0`, and the external `lakefile.toml` requires Mathlib `v4.35.0`. Compilation of the external file is unchecked, because that toolchain is not installed. This project's toolchain and Mathlib were left unchanged.
- A threshold illustration computed the written inequalities at `m = 2 * 10^200`. That computation is computational evidence only. It does not replace the uniform argument, and it does not compile the external proof.

## Findings

### Claimed result

- The paper states that for every sufficiently large integer `M`, some `r` with `0 ≤ r ≤ 9! * D + 10 * M` makes `M! + r` an extended factorion whose final block is `M` and whose other blocks have length at most two. Here `D` is the number of decimal digits of `M!`.
- The accompanying Lean file proves `exists_final_block` with the weaker bound `r ≤ 9! * D + 20 * M`, and it states `infinite` for the set of extended factorions.
- `exists_final_block` uses the explicit threshold `max (10 ^ 11) (max (40 * 99!) (2 * 10 ^ 200))`.

### Definition comparison

- This project stores digits and blocks most significant first. `decimalDigits n = (Nat.digits 10 n).reverse`, `blockValue b = Nat.ofDigits 10 b.reverse`, and `IsTruncation n bs` requires nonempty blocks, digits less than `10`, and `bs.flatten = decimalDigits n`.
- The external definition stores digits and blocks least significant first. `cost` uses `Nat.ofDigits 10 block`, and the blocks flatten to `Nat.digits 10 n`. `IsExtendedFactorion n` also requires `0 < n`.
- Members of this project are positive, because `decimalDigits 0` is empty and a nonempty list of nonempty blocks cannot flatten to the empty list. The positivity requirement therefore matches membership here.
- The external definition does not state the digit bound separately. The flatten condition equates every block digit with a digit of `n`, and `Nat.digits 10 n` produces digits less than `10`. The translated blocks therefore satisfy the digit bound of `IsBlock`.
- Reversing each external block and reversing the block list translates an external witness into a project witness. The flatten of the reversed list of reversed blocks equals the reverse of the original flatten. If the original flatten equals `Nat.digits 10 n`, the translated flatten equals `decimalDigits n`.
- The translated block value equals the external block value. Reversing a least-significant-first block produces the most-significant-first block, and `blockValue` reverses that list again before applying `Nat.ofDigits 10`. The factorial sums therefore agree.
- Each translated block is nonempty when the original block is nonempty. The translated list is a truncation of `n`, and equal factorial sums give `IsMember n`.
- This translation is a source comparison. It is not yet a Lean theorem in this project.
- No mismatch was found that would prevent a valid external witness from becoming an `IsMember` witness after this translation, provided the external construction is correct.

### Constructed witness

- In the external list, the first block is the least significant block. The constructed witness is `Nat.digits 10 m :: tail`.
- After translation, the trailing block is `(Nat.digits 10 m).reverse`. Its value is `Nat.ofDigits 10 (Nat.digits 10 m) = m`, by `Nat.ofDigits_digits`. The trailing block of the project encoding therefore has value `m`.
- The other constructed blocks have length at most `2`, so each has value at most `99` and factorial at most `99!`.
- For `m` at or above the threshold, `m > 99`. Every other block then has smaller factorial than the trailing block, so the translated witness satisfies `TrailingIsLargest`.
- The same comparison shows that this witness does not satisfy `LeadingIsLargest`, because the leading block of the project encoding is one of the short blocks. A different witness of the same number could still be leading-largest. That possibility is unverified.
- The largest block value of the constructed witness is `m`, so the constructed number belongs to the class of members that have a witness whose largest block value is `m`, if the construction is accepted for this definition.
- If the construction holds for this project's definition, trailing-largest witnesses occur with unbounded trailing values. Then `TrailingValueBounded` and `TrailingLargestFinite` fail, and `InfiniteSequence` holds. These consequences are conditional on a proof accepted for `IsMember`. They are not theorems of this project.

### Gap checks from the source

- Adding `r` must not carry into the nonzero prefix of `M!`. The source writes `m! = x * 10 ^ z` with `z = 2 * d + 2 * k`, and it proves `r < B * B = 10 ^ (2 * d)`. Since `2 * d ≤ z`, one has `r < 10 ^ z`. Adding `r` therefore changes only the trailing zero digits. The written bound `r < B * B` depends on `d * 362880 + 2 < B` and on `D ≤ d * m`. Those steps are present in the source. Their compilation is unchecked.
- The reserved suffix must lie inside the trailing zeros, so the last digits of `M! + r` are the digits of `r`. The digit identity in `construct` is `Nat.digits 10 m ++ suffix ++ (replicate (2 * k) 0 ++ xs) = Nat.digits 10 (m! + r)`. The low `z` digits are the reserved region. Because `r < 10 ^ z`, the last `d` digits of `m! + r` are the last `d` digits of `r`. Since `r = m + B * a` and `m < B`, those digits spell `m`.
- The chosen `r - S` must lie in the prefix interval. The source applies `hcover` to `r - S` and discharges the interval bounds by `omega` from `hr₁`, `hr₂`, `hSbound`, and `hwide`. From the written bounds, `cutoff ≤ r` and `S ≤ d * 362880` give `r - S ≥ L`. The upper bound uses `r ≤ cutoff + 2 * B` and `S ≥ 0`, together with `hwide`. Singleton costs are nonnegative, and `0! = 1` makes each singleton cost at least `1`. The interval membership is therefore supported by the written inequalities. The `omega` discharge itself is unchecked by compilation.
- `r` is congruent to `m` modulo `B`, because `r = m + B * a`. The paper chooses the least such `r` above its cutoff. The Lean file chooses `a = cutoff / B + 1`, which stays inside `[cutoff, cutoff + 2 * B]`.
- The suffix is `Nat.digitsAppend 10 d a`, of length `d` when `a < B`. It is split into singletons with cost `S ≤ d * 362880`.
- The prefix partition realizes `r - S`. The factorial sum is then `(r - S) + S + m! = m! + r`.
- The constructed numbers are unbounded: `unbounded` takes `m = threshold + bound + 1`, so `m! + r > bound`. `infinite` uses `Set.infinite_of_not_bddAbove`.

### Paper and Lean deviations

- The paper pairs the digits of `x` from the left, in written order. The Lean file pairs from the least significant side, which is the opposite end of the same digit string. Both pairings produce blocks of length at most two.
- The paper uses the actual trailing-zero count and reserves `t = 2d` digits. The Lean file uses the coarser supply `10 ^ z ∣ m!` with `z = 2d + 2 * 99!`, and it reserves `99!` zero pairs together with `2d` correction digits.
- The paper bound is `9! * D + 10 * M`. The Lean bound is `9! * D + 20 * M`, using `2 * B ≤ 20 * m` from `10 ^ d ≤ 10 * m`.
- The paper says that `M` is sufficiently large. The Lean file gives the explicit threshold recorded above.
- The paper chooses the least `r ≥ L + t * 9!` congruent to `M` modulo `B`. The Lean file chooses `a = cutoff / B + 1` and `r = m + B * a`.

### Status for this project

- The construction is a trailing placement of `M`. It starts from a maximal value, places that value as the trailing block, and partitions the preceding digits into blocks of length at most two.
- The definition comparison found no mismatch that blocks translation into `IsMember`.
- Compilation of the external file remains unchecked on this project's toolchain.
- Formalizing the construction in this project is the next step. This session adds no Lean declarations.
- `FiniteSequence` and `InfiniteSequence` are not claimed here.

## Literature step map

1. Pair digits so a split and a merge give different factorial sums, with difference at most `99!`. — `pair_values` in `ExtendedFactorions.lean`; Lemma `lem:pairs` in the TeX source.
2. A run of zero pairs realizes every sum from half the run length through the run length. — `zeros_cover`.
3. Switching prefix pairs one at a time produces overlapping intervals, so the prefix realizes every sum in an interval of width `floor(|x| / 2)`. — `cover_pairs`, together with `Covers.append_choice`. The Lean width is `k + xs.length / 2`.
4. `M!` has enough trailing zeros, and its digit count grows faster than the reserved suffix. — `ten_pow_dvd_factorial`, `factorial_length_lower`, `digit_bounds`, and `hwide`.
5. Reserve a suffix, choose `r` congruent to `M` modulo `10 ^ digitLength M`, and keep `r` inside that suffix. — `cutoff`, `a`, `r`, and `hrB`.
6. The last digits of `r` spell `M`. Use them as the final block, and split the preceding reserved digits into singletons. — `suffix`, `singleton_partition`, and the digit identity.
7. Choose a prefix partition whose factorial sum is the correction minus the singleton cost. The total is then `M! + r`. — `hprefix`, `hS.append hprefix`, and the cost calculation.
8. The constructed numbers are unbounded, so the set is infinite. — `unbounded` and `infinite`.

## Ideas generated

- Bidirectional pivot construction — `Research/ideas/constructions/bidirectional-pivot-construction.md`
- Literature construction near factorials — `Research/ideas/constructions/literature-construction-near-factorials.md`
- Prove A182478 finite or infinite — `Research/ideas/constructions/prove-a182478-finite-or-infinite.md`

## Open points

- Formalize the trailing construction in this project, including the digit-order translation into `IsMember`.
- Compilation of `ExtendedFactorions.lean` remains unchecked, because Lean `v4.35.0` is not installed.
- The general rule for distributing later pivots remains open. The literature construction is one trailing placement.
