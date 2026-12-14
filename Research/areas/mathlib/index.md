# Area: mathlib

## Scope

Mathlib declarations, missing library support, and upstreaming candidates under `Project/Mathlib/`.

## Current understanding

- The project depends on Mathlib `v4.33.1`.
- Concatenation of least-significant-first digit lists uses `Nat.ofDigits_append`. Recovery of a number from its digits uses `Nat.ofDigits_digits`. Trailing zeros of a multiple of a power of the base use `Nat.digits_base_pow_mul`. Fixed-width least-significant digits use `Nat.digitsAppend`.
- The external construction file targets Mathlib `v4.35.0`. This project keeps Mathlib `v4.33.1`.
- `Project/Mathlib/` is reserved for declarations missing from current Mathlib.
- A182478 uses `Nat.digits`, `Nat.ofDigits`, `Nat.factorial`, `Set.Finite`, and `Set.Infinite`.
- The large-remainder comparison uses `Nat.ofDigits_lt_base_pow_length`, `Nat.digits_length_le_iff`, `Nat.le_div_iff_mul_le`, and `List.length_filter_le`.
- The tighter packed bound uses `Nat.div_add_mod`, `Nat.div_mul_le_self`, `Nat.add_sub_of_le`, and `Nat.mul_factorial_pred`. The leading-value `7` argument uses `List.filter_eq_self`.
- The uniform tail cutoffs use `Nat.mul_lt_mul_of_lt_of_le`, `Nat.mul_lt_mul_of_pos_right`, and `Nat.pow_le_pow_right`.
- The middle-band bounds use `Nat.le_div_iff_mul_le`, `Nat.le_sub_one_of_lt`, and `max_le`.
- The packed configuration uses `Nat.ofDigits_digits`. The infinite-class split uses finite unions and `Set.Finite.subset`.
- Trailing digits use `Nat.self_mod_pow_eq_ofDigits_take` and `Nat.mod_mod_of_dvd`. Factorial modularity uses `Nat.dvd_factorial` and `Nat.factorial_dvd_factorial`.
- The divisibility of `T!` by `10^d` uses `Nat.factorial_eq_prod_range_add_one`, `Finset.prod_image`, and `Finset.prod_dvd_prod_of_subset`.
- Digit reversal uses `Nat.digits_ofDigits`, `Nat.digits_def'`, `Nat.ofDigits_append_zero`, and `Nat.ofDigits_lt_base_pow_length`.
- Palindromic suffixes use `List.reverse_take` and `List.head?_reverse`. Fixed digit lengths use `Nat.lt_base_pow_length_digits`.
- Leading digits use `List.head_take`. A palindromic leading suffix uses `List.reverse_drop`, `Nat.self_mod_pow_eq_ofDigits_take`, and `Nat.ofDigits_digits`. One-digit blocks use `Nat.factorial_le`.
- Palindromic trailing residues use `Nat.mod_mod_of_dvd`, `Nat.mod_le`, and `Nat.mod_eq_of_lt`. Symmetric witnesses use `List.dropLast_append_getLast`.
- Bounded block values use `Nat.ofDigits_lt_base_pow_length` and `Nat.factorial_le`. The two-block bound uses `Nat.pow_mul`, `Nat.mul_pow`, and `Nat.le_induction`.
- Two-block emptiness uses `Nat.digits_def'` and `Nat.eq_of_mul_eq_mul_left`. The three-block short-length bound uses `Nat.pow_mul`, `Nat.mul_pow`, and `Nat.le_induction`.
- The fixed-count short-length bound uses `Nat.factorial_succ`, `Nat.pow_mul`, and `Nat.mul_pow`. The n-block sum uses `List.sum_append`.
- The block-count union uses `Set.Finite.biUnion` and `Finset.range`. Empty truncations use `List.length_eq_zero_iff`.
- Next-highest pivots use `Finset.exists_max_image`. Fixed-example factorial checks use `List.range`, `List.all_eq_true`, and `List.getD`. Local pivots and pivot-tree depth use `Classical.choose`.
- A bounded leading value uses a finite union of finite slices over `Finset.range`, together with `Set.Finite.subset`.
- The equal-tail leading-value bound uses `Nat.pow_succ`, `Nat.mul_factorial_pred`, `Nat.le_induction`, `Nat.add_mod`, and `Nat.mod_eq_of_lt`.
- The surviving-sum counterexample uses `decide` on `digitLength`, `digitReversal`, and the filtered factorial sum. The count bound uses `Nat.factorial_pos`.
- The lower-bound divisibility uses `Nat.dvd_factorial`. The vanishing surviving sum uses `List.filter_eq_nil_iff`. The vanishing residue uses `Nat.mod_eq_zero_of_dvd` and `Nat.mod_eq_of_lt`.
- The comparison of a factorial with `5!` uses `Nat.factorial_le`. The empty small-value filter uses `List.filter_eq_nil_iff`.
- The surviving-value congruences use `Nat.dvd_factorial`, `Nat.mod_eq_zero_of_dvd`, `Nat.add_mod`, and `Nat.mod_mod_of_dvd`. The small-value cases use `interval_cases`.
- The finite residue partitions use `Set.Finite.biUnion`, `Finset.range`, and `Nat.mod_lt`. The leading-digit identity uses `Nat.ofDigits_append` and `Nat.ofDigits_lt_base_pow_length`.
- The small-value bound uses `Nat.factorial_le`. Finiteness of the small-value class uses `Set.finite_le_nat`, `Set.Finite.subset`, and `Nat.pow_le_pow_right`.
- Side-sum subtraction uses `Finset.sum_subset`, `Finset.sum_pair`, and `add_pow`. The large-maximal-value comparison uses `Real.log_le_log`, `Real.log_mul`, `Real.log_sqrt`, and the exponential bounds `Real.exp_one_lt_three`, `Real.exp_one_gt_two`, and `Real.exp_one_gt_d9`. `Stirling.le_log_factorial_stirling` is a lower bound on `log (n!)`, so the digit-length upper bound uses the elementary estimate `2^M * M! ≤ (M + 1)^M`.

## Examination links

- 2026-12-14T0355-palindromic-bushuev-ideas / [01: Palindromic members from Bushuev ideas](../../sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md)

- 2026-12-13T1054-skill-setup / [01: Current project state](../../sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md)
- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [03: Tighter packed bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md)
- 2026-12-13T1652-large-remainder / [05: Uniform residual cutoffs](../../sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md)
- 2026-12-13T1652-large-remainder / [07: Middle-band hunt](../../sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md)
- 2026-12-13T1652-large-remainder / [08: Tightness of the tighter packed remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md)
- 2026-12-13T1652-large-remainder / [09: Remaining classes that could be infinite](../../sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md)
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T1652-large-remainder / [12: Trailing-value reconstruction from the surviving sum](../../sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md)
- 2026-12-13T1652-large-remainder / [14: Reversal transfer between the edge classes](../../sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md)
- 2026-12-13T1652-large-remainder / [16: Palindromic constraints and finite subclasses](../../sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md)
- 2026-12-13T1652-large-remainder / [18: Palindromic leading-value constraints](../../sessions/2026-12-13T1652-large-remainder/examinations/18-palindromic-leading-constraints.md)
- 2026-12-13T1652-large-remainder / [19: Palindromic one-digit-block witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md)
- 2026-12-13T1652-large-remainder / [20: Palindromic leading and trailing value-bound link](../../sessions/2026-12-13T1652-large-remainder/examinations/20-palindromic-value-bound-link.md)
- 2026-12-13T1652-large-remainder / [21: Trailing constraints on a palindromic leading value](../../sessions/2026-12-13T1652-large-remainder/examinations/21-palindromic-trailing-constraints.md)
- 2026-12-13T1652-large-remainder / [22: Members with bounded block length](../../sessions/2026-12-13T1652-large-remainder/examinations/22-bounded-block-length.md)
- 2026-12-13T1652-large-remainder / [23: Two-block palindromic leading witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/23-two-block-palindromic.md)
- 2026-12-13T1652-large-remainder / [24: Longer-trailing two-block palindromic witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/24-long-trailing-two-block.md)
- 2026-12-13T1652-large-remainder / [25: Two-block palindromic leading finiteness](../../sessions/2026-12-13T1652-large-remainder/examinations/25-two-block-palindromic-finite.md)
- 2026-12-13T1652-large-remainder / [26: Two-block palindromic leading emptiness](../../sessions/2026-12-13T1652-large-remainder/examinations/26-two-block-palindromic-empty.md)
- 2026-12-13T1652-large-remainder / [27: Three-block palindromic leading witnesses](../../sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md)
- 2026-12-13T1652-large-remainder / [29: N-block induction from the three-block classes](../../sessions/2026-12-13T1652-large-remainder/examinations/29-nblock-palindromic-induction.md)
- 2026-12-13T1652-large-remainder / [30: Palindromic finiteness from finite block counts](../../sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md)
- 2026-12-13T1652-large-remainder / [31: Fixed palindromic block-count classes](../../sessions/2026-12-13T1652-large-remainder/examinations/31-palindromic-fixed-block-counts.md)
- 2026-12-13T1652-large-remainder / [32: Two-block palindromic base](../../sessions/2026-12-13T1652-large-remainder/examinations/32-two-block-palindromic-base.md)
- 2026-12-13T1652-large-remainder / [33: Three-block palindromic base](../../sessions/2026-12-13T1652-large-remainder/examinations/33-three-block-palindromic-base.md)
- 2026-12-13T1652-large-remainder / [34: Block-count induction from the two-block and three-block bases](../../sessions/2026-12-13T1652-large-remainder/examinations/34-block-count-induction-bases.md)
- 2026-12-13T2047-pivot-tree / [02: Existence of a pivot-tree step](../../sessions/2026-12-13T2047-pivot-tree/examinations/02-pivot-tree-step.md)
- 2026-12-13T2054-leading-value-bound / [03: Claims that follow from the leading-value bound](../../sessions/2026-12-13T2054-leading-value-bound/examinations/03-leading-value-downstream.md)
- 2026-12-13T2104-palindrome-leading-bound / [02: Palindromic small-remainder leading values](../../sessions/2026-12-13T2104-palindrome-leading-bound/examinations/02-palindromic-small-remainder.md)
- 2026-12-13T2110-trailing-surviving-sum / [01: Below-modulus counterexample](../../sessions/2026-12-13T2110-trailing-surviving-sum/examinations/01-below-modulus-counterexample.md)
- 2026-12-13T2134-prime-factorial-moduli / [01: Divisibility from a block-value lower bound](../../sessions/2026-12-13T2134-prime-factorial-moduli/examinations/01-divisibility-from-lower-bound.md)
- 2026-12-13T2144-last-digit-under-five-factorial / [01: Last-digit control by values underneath 5!](../../sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md)
- 2026-12-13T2144-last-digit-under-five-factorial / [05: Modular classes for last-digit combinations](../../sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md)
- 2026-12-13T2144-last-digit-under-five-factorial / [07: Last-digit classes and finite partitions](../../sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md)
- 2026-12-13T2144-last-digit-under-five-factorial / [09: Finite members with block values at most 9](../../sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md)
- 2026-12-14T0137-factorial-ranking-side-sum / [04: Large maximal values](../../sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/04-large-m-comparison.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [02: Leading intervals and trailing congruences](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/02-leading-intervals-trailing-congruences.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [03: Pivot equation and maximal-value classes](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/03-pivot-equation-maximal-classes.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [04: Literature construction and definition check](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [06: Formalization of the trailing construction](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md)
