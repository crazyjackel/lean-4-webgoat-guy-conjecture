# Notes: mathlib

## 2026-12-14 — Digits of a Bushuev parameter

- Source: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`
- Summary: The last-digit comparison for a Bushuev witness uses `Nat.digits_def'` and `List.cons.inj`.

## 2026-12-14 — Lemmas used by the trailing construction

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`
- Summary: The formalized construction uses `Nat.digits_base_pow_mul`, `Nat.digitsAppend`, `Nat.length_digitsAppend`, `Nat.factorial_mul_pow_sub_le_factorial`, `Nat.factorial_le_pow`, and `Set.infinite_of_not_bddAbove`.

## 2026-12-14 — Digit concatenation and padded digits

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`
- Summary: `Nat.ofDigits_append` separates a concatenation into a low part and a high part. `Nat.digits_base_pow_mul` writes the trailing zeros of a multiple of a power of ten. `Nat.digitsAppend` pads a least-significant digit list to a fixed length. These names are present in Mathlib `v4.33.1`.

## 2026-12-14 — Digit-length estimate for large maximal values

- Source: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/04-large-m-comparison.md`
- Summary: `Stirling.le_log_factorial_stirling` is a lower bound on `log (n!)`. The digit-length upper bound uses `2^M * M! ≤ (M + 1)^M`, together with `Real.log_le_log`, `Real.log_sqrt`, and the exponential bounds from `ExponentialBounds`.


## 2026-12-13 — Factorial comparison for small block values

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`
- Summary: `Nat.factorial_le` bounds the factorial of a block value at most `9` by `9!`, and the factorial of a block value at most `4` by `4!`. `Set.finite_le_nat` supplies the finite set of naturals at most the digit-length bound, and `Set.Finite.subset` places the small-value members inside that set.

## 2026-12-13 — Factorial comparison with 5!

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md`
- Summary: `Nat.factorial_le` compares factorials of values below `5` with `4!`, and compares `5!` with the factorial of a larger value. `List.filter_eq_nil_iff` shows that the small factorial sum is `0` when every block value is at least `5`.

## 2026-12-13 — Factorial divisibility for a lower bound

- Source: `Research/sessions/2026-12-13T2134-prime-factorial-moduli/examinations/01-divisibility-from-lower-bound.md`
- Summary: `Nat.dvd_factorial` supplies the divisibility of `k!` by a positive `d` at most `k`. `List.filter_eq_nil_iff` shows that the surviving factorial sum is `0` when every block factorial is divisible by the modulus. `Nat.mod_eq_zero_of_dvd` and `Nat.mod_eq_of_lt` turn a vanishing residue into a zero trailing value when that value is below the modulus.

## 2026-12-13 — Finite unions for leading-value slices

- Source: `Research/sessions/2026-12-13T2054-leading-value-bound/examinations/03-leading-value-downstream.md`
- Summary: A bound on the leading value makes `LeadingLargestMembers` a finite union of the finite slices `LeadingLargestWithValue M`, using `Set.Finite.subset` and a finite union over `Finset.range`. The assembly itself uses the existing prefix-window implications and does not add a Mathlib declaration.

## 2026-12-13 — Finite maxima for next-highest pivots

- Source: `Research/sessions/2026-12-13T2047-pivot-tree/examinations/02-pivot-tree-step.md`
- Summary: `Finset.exists_max_image` selects a maximal factorial among the indices other than a chosen maximal index. `List.range`, `List.all_eq_true`, and `List.getD` check factorial comparisons on the fixed example witnesses. `Classical.choose` selects a maximal index for the local pivot and for the depth recursion.

## 2026-12-13 — Dependency pin

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md`
- Summary: Mathlib is pinned at `v4.33.1`. A182478 uses digit, factorial, and finite-set declarations from Mathlib.

## 2026-12-13 — Digit length of a block value

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: `Nat.ofDigits_lt_base_pow_length` and `Nat.digits_length_le_iff` show that a decimal block is at least as long as the digit length of its value. `Nat.le_div_iff_mul_le` then bounds the number of blocks of value `M - 1`.

## 2026-12-13 — Division and leftover digits

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: `Nat.div_add_mod` splits the tail length into full blocks of value `M - 1` and leftover digits. `Nat.mul_factorial_pred` compares `digitLength (M - 1) * (M - 2)!` with `(M - 1)!`.

## 2026-12-13 — Digit length and powers of ten

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md`
- Summary: `Nat.mul_lt_mul_of_lt_of_le` compares a product with a product of powers of `10`. `Nat.pow_le_pow_right` then compares those powers when the exponents are ordered.

## 2026-12-13 — Division bounds for multiplicity

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`
- Summary: `Nat.le_div_iff_mul_le` turns a product bound into a quotient bound. `Nat.le_sub_one_of_lt` turns a strict upper bound into a bound by the predecessor. `max_le` compares the larger of two lower bounds with the remainder.

## 2026-12-13 — Canonical digits and finite differences

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md`
- Summary: `Nat.ofDigits_digits` shows that the canonical decimal digits of `k` recover `k`. `List.replicate` then builds the packed configuration whose factorial sum equals the tighter packed bound. `Set.Finite.subset` and finite unions show that an infinite set minus a finite set stays infinite.

## 2026-12-13 — Trailing digits and factorial divisibility

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: `Nat.self_mod_pow_eq_ofDigits_take` identifies `n % 10^L` with the least significant `L` digits. `Nat.dvd_factorial` and `Nat.factorial_dvd_factorial` show that factorials of large enough values are divisible by powers of `10`. `Nat.mod_mod_of_dvd` compares residues modulo a divisor of a power of `10`.

## 2026-12-13 — Factorial as a product

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md`
- Summary: `Nat.factorial_eq_prod_range_add_one` writes `T!` as the product of `1` through `T`. `Finset.prod_image` and `Finset.prod_dvd_prod_of_subset` then show that the product of the first `d` multiples of `p` divides `T!` when `p * d ≤ T`. `Nat.Coprime.pow` combines the powers of `2` and `5`.

## 2026-12-13 — Digit reversal and reversed blocks

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md`
- Summary: `Nat.digits_ofDigits` recovers the digits of a reversed representation when the last digit is nonzero. `Nat.digits_def'` identifies the last digit with the residue modulo `10`. `Nat.ofDigits_append_zero` and `Nat.ofDigits_lt_base_pow_length` show that a trailing zero makes the reversed value smaller than the original number. `List.map_reverse` and `List.dropLast_append_getLast` describe the reversed blocks.

## 2026-12-13 — Palindromic digit suffixes

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`
- Summary: `List.reverse_take` identifies the reverse of a prefix with a suffix of the reversed list. `List.head?_reverse` compares the first and last digits of a palindrome. `Nat.lt_factorial_self` excludes a one-block two-digit palindrome, and `Nat.lt_base_pow_length_digits` bounds a number by a power of `10` given its digit length.

## 2026-12-13 — Leading digits and one-digit factorials

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md`
- Summary: `List.head_take` identifies the first digit of a prefix with the first digit of the number. `List.reverse_drop` turns the reverse of a suffix into a prefix of the little-endian digits. `Nat.self_mod_pow_eq_ofDigits_take` then recovers `n % 10^L`, and `Nat.ofDigits_digits` recovers `M`. `Nat.factorial_le` bounds the factorial of a one-digit block by `9!`.

## 2026-12-13 — Palindromic trailing residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md`
- Summary: `Nat.self_mod_pow_eq_ofDigits_take` identifies the suffix value of a palindromic leading-largest member with `digitReversal M`. `Nat.mod_mod_of_dvd` compares the trailing value with that suffix when the trailing block is long enough. `Nat.mod_le` then gives `T ≥ digitReversal M`, and `Nat.mod_eq_of_lt` recovers `T` when the trailing block has length `digitLength M`. `List.dropLast_append_getLast` writes a symmetric witness in trailing form.

## 2026-12-13 — Bounded block values and factorial growth

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md`
- Summary: `Nat.ofDigits_lt_base_pow_length` bounds a block of length at most `L` by `10 ^ L`, and `Nat.factorial_le` then bounds its factorial by `(10 ^ L - 1)!`. `Nat.pow_succ` and `Nat.pow_mul` compare `10 ^ digitLength M` with `10 * M`. `Nat.le_induction` proves `100 * M ^ 2 ≤ M!` for `M ≥ 7`.

## 2026-12-13 — Padded digits and powers of ten in factorials

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md`
- Summary: `Nat.digits_ofDigits` recovers a block from its value when the first digit is nonzero. `Nat.digits_zero_of_eq_zero` shows that a zero block value consists of zero digits. `Finset.prod_image` and `Finset.prod_dvd_prod_of_subset` show that the product of the first `k` multiples of `5`, and of `2`, divides `M!` when those multiples are at most `M`. `Nat.Coprime.pow` and `Nat.Coprime.mul_dvd_of_dvd_of_dvd` then give divisibility by `10 ^ k`. `Nat.digits_def'` identifies the digits of `10 ^ k` and of `2 * 10 ^ k`.

## 2026-12-13 — Palindromic two-block digits and three-block residues

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md`
- Summary: `Nat.digits_def'` identifies the digits of `d * 10 ^ k` when `1 ≤ d ≤ 9`. `Nat.digits_zero_of_eq_zero` shows that a digit reversal at most `4` leaves only trailing zeros after the first digit. `Nat.eq_of_mul_eq_mul_left` cancels a positive leading value. `Nat.mod_eq_of_lt` recovers a residue smaller than the modulus. `Nat.pow_mul` and `Nat.mul_pow` compare `10 ^ (3 * digitLength M)` with `1000 * M ^ 3`. `Nat.le_induction` proves `1000 * M ^ 3 ≤ M!` for `M ≥ 12`. `Nat.self_le_factorial` compares a trailing value at most `4` with its factorial.

## 2026-12-13 — Factorial growth against a fixed power

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md`
- Summary: `Nat.factorial_succ` and `Nat.le_mul_of_pos_right` show that `M ≤ M!`. Induction on the exponent then gives, for each `k` and coefficient `C`, a bound `B` such that `C * M ^ k ≤ M!` whenever `B ≤ M`. `Nat.pow_mul` and `Nat.mul_pow` compare `10 ^ (k * digitLength M)` with `10 ^ k * M ^ k`. `List.sum_append` writes the factorial sum of a leading block, the middle blocks, and a trailing block.

## 2026-12-13 — Finite unions of block-count classes

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md`
- Summary: `Set.Finite.biUnion` shows that a finite union of finite sets is finite. `Finset.range` indexes the block counts at most `K`. `List.length_eq_zero_iff` identifies a list of length `0` with the empty list.

## 2026-12-13 — Two-block residues and three-block factorial divisibility

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/33-three-block-palindromic-base.md`
- Summary: `Nat.mod_mod_of_dvd` reduces a residue modulo `10 ^ digitLength M` to a residue modulo `10`, `100`, or `1000`. `Nat.div_add_mod` and `Nat.mul_div_le` compare a trailing value with `10 ^ (T / 5)`. `Nat.pow_dvd_pow` transfers divisibility from `10 ^ 5` to a higher power of `10`. `List.dropLast_append_getLast` writes a list of length at least `2` as a leading block, a middle list, and a trailing block.

## 2026-12-13 — Factorial induction and modular remainder

- Source: `Research/sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md`
- Summary: `Nat.le_induction` proves the factorial comparison for `M ≥ 8`. `Nat.mul_factorial_pred` rewrites `M!` as `M * (M - 1)!`. `Nat.add_mod` and `Nat.mod_eq_of_lt` identify a small remainder with the residue of the member when the factorial multiple vanishes modulo the place value.

## 2026-12-13 — Decidable surviving sums

- Source: `Research/sessions/2026-12-13T2110-trailing-surviving-sum/examinations/01-below-modulus-counterexample.md`
- Summary: `decide` evaluates `digitLength 5`, `digitReversal 145`, and the surviving factorial sum of the blocks of `145`. `Nat.factorial_pos` shows that every surviving term is at least `1`.

## 2026-12-13 — Factorial divisibility and residue reduction

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`
- Summary: `Nat.dvd_factorial` shows that a positive modulus divides a factorial once the value reaches the modulus. `Nat.mod_mod_of_dvd` reduces a last digit modulo `10` to the classes modulo `2` and modulo `5`.

## 2026-12-13 — Finite unions of residue classes

- Source: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md`
- Summary: `Set.Finite.biUnion` over `Finset.range m` turns finiteness of every residue class into finiteness of the set. `Nat.ofDigits_append` and `Nat.ofDigits_lt_base_pow_length` identify the leading digit with the quotient by the remaining place value.
