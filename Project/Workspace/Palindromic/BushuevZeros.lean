import Project.Generalization.BlockFactorion.Bushuev
import Project.Workspace.Palindromic.Bushuev
import Project.Workspace.Palindromic.Basic
import Project.Workspace.Common.Hierarchy
import Project.Workspace.Common.LeastSignificant
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.MaxPowDiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Palindromic factorial shifts and leading zeros

A palindromic number `M! + r` with `r` smaller than `10 ^ t`, where `t` is the
decimal trailing-zero count of `M!`, begins with the reversed digits of `r`
followed by `t - digitLength r` zeros. The same leading digits occur in `M!`
when the leading window stays inside the unchanged prefix.

The sublinear leading-zero-run hypothesis is named and left unproved. Under
that hypothesis, palindromic Bushuev members are finite.
-/

namespace A182478

open Nat

/-- Decimal trailing-zero count of `M!`. -/
def factorialTrailingZeros (M : ℕ) : ℕ :=
  padicValNat 5 (Nat.factorial M)

theorem factorialTrailingZeros_eq_factorization (M : ℕ) :
    factorialTrailingZeros M = (Nat.factorial M).factorization 5 := by
  have hp : Nat.Prime 5 := by decide
  simp [factorialTrailingZeros, Nat.factorization_def (Nat.factorial M) hp]

theorem factorialTrailingZeros_eq_sum (M : ℕ) :
    factorialTrailingZeros M =
      ∑ i ∈ Finset.Ico 1 (Nat.log 5 M + 1), M / 5 ^ i := by
  have hp : Nat.Prime 5 := by decide
  have := Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log 5 M))
  simpa [factorialTrailingZeros_eq_factorization] using this

theorem four_mul_factorialTrailingZeros (M : ℕ) :
    4 * factorialTrailingZeros M = M - (Nat.digits 5 M).sum := by
  have hp : Nat.Prime 5 := by decide
  have := Nat.sub_one_mul_factorization_factorial (n := M) hp
  simpa [factorialTrailingZeros_eq_factorization] using this

theorem four_mul_factorialTrailingZeros_le (M : ℕ) :
    4 * factorialTrailingZeros M ≤ M := by
  rw [four_mul_factorialTrailingZeros]
  exact Nat.sub_le _ _

theorem factorialTrailingZeros_ge_div_five (M : ℕ) :
    M / 5 ≤ factorialTrailingZeros M := by
  rw [factorialTrailingZeros_eq_sum]
  by_cases hM : M < 5
  · have : M / 5 = 0 := Nat.div_eq_of_lt hM
    simp [this]
  · have hlog : 1 ≤ Nat.log 5 M :=
      Nat.log_pos (by decide : 1 < 5) (Nat.le_of_not_gt hM)
    have hmem : 1 ∈ Finset.Ico 1 (Nat.log 5 M + 1) := by
      simp [Finset.mem_Ico]
      omega
    have hle :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (M / 5 ^ i)) hmem
    simpa using hle

theorem padicValNat_two_factorial_eq_sum (M : ℕ) :
    padicValNat 2 (Nat.factorial M) =
      ∑ i ∈ Finset.Ico 1 (Nat.log 2 M + 1), M / 2 ^ i := by
  have hp : Nat.Prime 2 := by decide
  have := Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log 2 M))
  simpa [Nat.factorization_def (Nat.factorial M) hp] using this

theorem log_two_ge_log_five' (M : ℕ) : Nat.log 5 M ≤ Nat.log 2 M := by
  by_cases hM : M = 0
  · simp [hM]
  · refine Nat.le_log_of_pow_le (by decide) ?_
    have hpow : 2 ^ Nat.log 5 M ≤ 5 ^ Nat.log 5 M :=
      Nat.pow_le_pow_left (by decide) _
    have h5 : 5 ^ Nat.log 5 M ≤ M := Nat.pow_log_le_self 5 hM
    exact le_trans hpow h5

theorem factorialTrailingZeros_le_padicValNat_two (M : ℕ) :
    factorialTrailingZeros M ≤ padicValNat 2 (Nat.factorial M) := by
  have h5 := factorialTrailingZeros_eq_sum M
  have h2 := padicValNat_two_factorial_eq_sum M
  have hlog := log_two_ge_log_five' M
  have hsub :
      Finset.Ico 1 (Nat.log 5 M + 1) ⊆ Finset.Ico 1 (Nat.log 2 M + 1) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  have hsumle :
      ∑ i ∈ Finset.Ico 1 (Nat.log 5 M + 1), M / 5 ^ i ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log 5 M + 1), M / 2 ^ i :=
    Finset.sum_le_sum fun i _ =>
      Nat.div_le_div_left (Nat.pow_le_pow_left (by decide) i) (Nat.pow_pos (by decide))
  have hsumle' :
      ∑ i ∈ Finset.Ico 1 (Nat.log 5 M + 1), M / 2 ^ i ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log 2 M + 1), M / 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  simpa [h5, h2] using le_trans hsumle hsumle'

theorem five_pow_factorialTrailingZeros_dvd (M : ℕ) :
    5 ^ factorialTrailingZeros M ∣ Nat.factorial M :=
  pow_padicValNat_dvd

theorem two_pow_factorialTrailingZeros_dvd (M : ℕ) :
    2 ^ factorialTrailingZeros M ∣ Nat.factorial M := by
  have hle := factorialTrailingZeros_le_padicValNat_two M
  have hne : Nat.factorial M ≠ 0 := Nat.factorial_ne_zero M
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) hne).mpr hle

/-- `10 ^ t` divides `M!`, where `t` is the decimal trailing-zero count. -/
theorem ten_pow_factorialTrailingZeros_dvd (M : ℕ) :
    10 ^ factorialTrailingZeros M ∣ Nat.factorial M := by
  have h2 := two_pow_factorialTrailingZeros_dvd M
  have h5 := five_pow_factorialTrailingZeros_dvd M
  have hcop : Nat.Coprime (2 ^ factorialTrailingZeros M) (5 ^ factorialTrailingZeros M) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have hdvd :
      2 ^ factorialTrailingZeros M * 5 ^ factorialTrailingZeros M ∣ Nat.factorial M :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 h5
  have hpow : 10 ^ factorialTrailingZeros M =
      2 ^ factorialTrailingZeros M * 5 ^ factorialTrailingZeros M := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.mul_pow]
  rwa [hpow]

theorem factorialTrailingZeros_pos {M : ℕ} (hM : 5 ≤ M) :
    1 ≤ factorialTrailingZeros M := by
  have : M / 5 ≥ 1 := Nat.div_pos hM (by decide)
  exact le_trans this (factorialTrailingZeros_ge_div_five M)

theorem factorial_div_trailing_pos (M : ℕ) :
    0 < Nat.factorial M / 10 ^ factorialTrailingZeros M := by
  have hdiv := ten_pow_factorialTrailingZeros_dvd M
  have hpos : 0 < Nat.factorial M := Nat.factorial_pos M
  have hle : 10 ^ factorialTrailingZeros M ≤ Nat.factorial M :=
    Nat.le_of_dvd hpos hdiv
  exact Nat.div_pos hle (Nat.pow_pos (by decide))

theorem digitLength_le_of_lt_pow {r t : ℕ} (h : r < 10 ^ t) :
    digitLength r ≤ t := by
  by_cases hr : r = 0
  · subst hr
    simp [digitLength, decimalDigits]
  · have hpos := digitLength_pos_of_ne_zero hr
    have hpow := pow_digitLength_le hr
    have hlt : 10 ^ (digitLength r - 1) < 10 ^ t :=
      lt_of_le_of_lt hpow h
    have : digitLength r - 1 < t :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt
    omega

theorem digits_factorial_eq (M : ℕ) :
    Nat.digits 10 (Nat.factorial M) =
      List.replicate (factorialTrailingZeros M) 0 ++
        Nat.digits 10 (Nat.factorial M / 10 ^ factorialTrailingZeros M) := by
  let t := factorialTrailingZeros M
  let q := Nat.factorial M / 10 ^ t
  have hq : 0 < q := factorial_div_trailing_pos M
  have hmul : Nat.factorial M = 10 ^ t * q := by
    have hdiv := ten_pow_factorialTrailingZeros_dvd M
    exact (Nat.mul_div_cancel' hdiv).symm
  change Nat.digits 10 (Nat.factorial M) = List.replicate t 0 ++ Nat.digits 10 q
  rw [hmul, Nat.digits_base_pow_mul (by decide : 1 < 10) hq]

theorem digitLength_factorial_eq (M : ℕ) :
    digitLength (Nat.factorial M) =
      factorialTrailingZeros M +
        digitLength (Nat.factorial M / 10 ^ factorialTrailingZeros M) := by
  have h := digits_factorial_eq M
  simp [digitLength_eq_digits_length, h, List.length_append, List.length_replicate]

/-- Digits of `M! + r` when `r` is smaller than the trailing-zero place value. -/
theorem digits_factorial_add {M r : ℕ}
    (hr : r < 10 ^ factorialTrailingZeros M) :
    Nat.digits 10 (Nat.factorial M + r) =
      if r = 0 then
        List.replicate (factorialTrailingZeros M) 0 ++
          Nat.digits 10 (Nat.factorial M / 10 ^ factorialTrailingZeros M)
      else
        Nat.digits 10 r ++
          List.replicate (factorialTrailingZeros M - digitLength r) 0 ++
          Nat.digits 10 (Nat.factorial M / 10 ^ factorialTrailingZeros M) := by
  let t := factorialTrailingZeros M
  let q := Nat.factorial M / 10 ^ t
  have hq : 0 < q := factorial_div_trailing_pos M
  have hmul : Nat.factorial M = 10 ^ t * q :=
    (Nat.mul_div_cancel' (ten_pow_factorialTrailingZeros_dvd M)).symm
  have hlen : digitLength r ≤ t := digitLength_le_of_lt_pow hr
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, Nat.add_zero]
    exact digits_factorial_eq M
  · simp only [hr0, ↓reduceIte]
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hsum : Nat.factorial M + r = r + 10 ^ t * q := by
      rw [hmul, Nat.add_comm]
    have hdig : digitLength r = (Nat.digits 10 r).length :=
      digitLength_eq_digits_length r
    have happ :=
      Nat.digits_append_zeroes_append_digits (b := 10) (k := t - digitLength r)
        (m := q) (n := r) (by decide : 1 < 10) hq
    have hpow : (Nat.digits 10 r).length + (t - digitLength r) = t := by
      rw [← hdig]
      omega
    rw [hsum]
    have happ' :
        Nat.digits 10 r ++ List.replicate (t - digitLength r) 0 ++ Nat.digits 10 q =
          Nat.digits 10 (r + 10 ^ t * q) := by
      simpa [hpow] using happ
    rw [← happ']

theorem digitLength_factorial_add {M r : ℕ}
    (hr : r < 10 ^ factorialTrailingZeros M) :
    digitLength (Nat.factorial M + r) = digitLength (Nat.factorial M) := by
  have h := digits_factorial_add (M := M) (r := r) hr
  have hf := digitLength_factorial_eq M
  have hlen : digitLength r ≤ factorialTrailingZeros M := digitLength_le_of_lt_pow hr
  by_cases hr0 : r = 0
  · subst hr0
    simp
  · simp only [digitLength_eq_digits_length, h, hr0, ↓reduceIte, List.length_append,
      List.length_replicate]
    have hf' : (Nat.digits 10 (Nat.factorial M)).length =
        factorialTrailingZeros M +
          (Nat.digits 10 (Nat.factorial M / 10 ^ factorialTrailingZeros M)).length := by
      simpa [digitLength_eq_digits_length] using hf
    have hlenr : (Nat.digits 10 r).length = digitLength r :=
      (digitLength_eq_digits_length r).symm
    rw [hf', hlenr]
    omega

/-- Last `t` decimal digits of `M! + r`, most significant first. -/
theorem last_digits_factorial_add {M r : ℕ}
    (hr : r < 10 ^ factorialTrailingZeros M) :
    (decimalDigits (Nat.factorial M + r)).drop
        (digitLength (Nat.factorial M + r) - factorialTrailingZeros M) =
      if r = 0 then
        List.replicate (factorialTrailingZeros M) 0
      else
        List.replicate (factorialTrailingZeros M - digitLength r) 0 ++
          decimalDigits r := by
  let t := factorialTrailingZeros M
  let q := Nat.factorial M / 10 ^ t
  have hdig := digits_factorial_add (M := M) (r := r) hr
  have hlenq : (Nat.digits 10 q).length =
      digitLength (Nat.factorial M) - t := by
    have hf := digitLength_factorial_eq M
    simp [digitLength_eq_digits_length, q, t] at hf ⊢
    omega
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte] at hdig ⊢
    have hlen : digitLength (Nat.factorial M + 0) =
        t + (Nat.digits 10 q).length := by
      have hf := digitLength_factorial_eq M
      have heq : digitLength (Nat.factorial M + 0) = digitLength (Nat.factorial M) := by
        simp
      rw [heq, hf]
      simp [digitLength_eq_digits_length, q, t]
    simp only [decimalDigits, hdig, List.reverse_append, List.reverse_replicate]
    rw [hlen]
    have hdrop : t + (Nat.digits 10 q).length - t = (Nat.digits 10 q).length := by omega
    rw [hdrop]
    have hrev : (Nat.digits 10 (Nat.factorial M / 10 ^ factorialTrailingZeros M)).reverse.length =
        (Nat.digits 10 q).length := by
      simp [q, t]
    rw [← hrev, List.drop_left]
  · simp only [hr0, ↓reduceIte] at hdig ⊢
    have hlenr : digitLength r ≤ t := digitLength_le_of_lt_pow hr
    have hlen : digitLength (Nat.factorial M + r) =
        digitLength r + (t - digitLength r) + (Nat.digits 10 q).length := by
      simp [digitLength_eq_digits_length, hdig, t]
      have hlr : (Nat.digits 10 r).length = digitLength r :=
        (digitLength_eq_digits_length r).symm
      have hq : (Nat.digits 10 (Nat.factorial M / 10 ^ factorialTrailingZeros M)).length =
          (Nat.digits 10 q).length := by
        simp [q, t]
      rw [hlr, hq]
      omega
    simp only [decimalDigits, hdig, List.reverse_append, List.reverse_replicate]
    rw [hlen]
    have hdrop :
        digitLength r + (t - digitLength r) + (Nat.digits 10 q).length - t =
          (Nat.digits 10 q).length := by
      omega
    rw [hdrop]
    have hrev : (Nat.digits 10 (Nat.factorial M / 10 ^ factorialTrailingZeros M)).reverse.length =
        (Nat.digits 10 q).length := by
      simp [q, t]
    rw [← hrev, List.drop_left]

theorem factorial_mod_ten_eq_zero {M : ℕ} (hM : 5 ≤ M) :
    Nat.factorial M % 10 = 0 := by
  have hdiv : 10 ∣ Nat.factorial M := by
    have h10 : 10 ∣ Nat.factorial 5 := by decide
    exact h10.trans (Nat.factorial_dvd_factorial hM)
  exact Nat.mod_eq_zero_of_dvd hdiv

theorem factorial_add_mod_ten {M r : ℕ} (hM : 5 ≤ M) :
    (Nat.factorial M + r) % 10 = r % 10 := by
  rw [Nat.add_mod, factorial_mod_ten_eq_zero hM, Nat.zero_add, Nat.mod_mod]

theorem palindromic_factorial_add_remainder_ne_zero {M r : ℕ}
    (hM : 5 ≤ M) (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r) :
    r ≠ 0 ∧ r % 10 ≠ 0 := by
  have hnpos : Nat.factorial M + r ≠ 0 :=
    Nat.ne_of_gt (Nat.add_pos_left (Nat.factorial_pos M) r)
  have hmod : (Nat.factorial M + r) % 10 ≠ 0 :=
    mod_ne_zero_of_digitReversal_eq hnpos hpal
  have hr10 : r % 10 ≠ 0 := by
    simpa [factorial_add_mod_ten hM] using hmod
  refine ⟨?_, hr10⟩
  intro hr0
  subst hr0
  exact hr10 (by simp)

theorem take_eq_reverse_drop_of_palindrome {n k : ℕ}
    (hn : n ≠ 0) (hpal : digitReversal n = n) (hk : k ≤ digitLength n) :
    (decimalDigits n).take k =
      ((decimalDigits n).drop (digitLength n - k)).reverse := by
  have hsuf := palindrome_suffix_eq_reverse_prefix (palindrome_digits hn hpal) hk
  rw [hsuf, List.reverse_reverse]

theorem leading_digits_eq_reverse_remainder {M r : ℕ}
    (hM : 5 ≤ M)
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r) :
    (decimalDigits (Nat.factorial M + r)).take (digitLength r) =
      (decimalDigits r).reverse := by
  obtain ⟨hr0, hr10⟩ := palindromic_factorial_add_remainder_ne_zero hM hpal
  have hnpos : Nat.factorial M + r ≠ 0 :=
    Nat.ne_of_gt (Nat.add_pos_left (Nat.factorial_pos M) r)
  have hlenr : digitLength r ≤ digitLength (Nat.factorial M + r) := by
    have hlen := digitLength_factorial_add (M := M) (r := r) hr
    have hf := digitLength_factorial_eq M
    have hle := digitLength_le_of_lt_pow hr
    have ht := factorialTrailingZeros_pos hM
    omega
  have hsuf := palindrome_suffix_eq_reverse_prefix
    (palindrome_digits hnpos hpal) hlenr
  have hlast := last_digits_factorial_add (M := M) (r := r) hr
  simp [hr0] at hlast
  have hlenDrop :
      digitLength (Nat.factorial M + r) - digitLength r =
        (digitLength (Nat.factorial M + r) - factorialTrailingZeros M) +
          (factorialTrailingZeros M - digitLength r) := by
    have hle := digitLength_le_of_lt_pow hr
    have ht : factorialTrailingZeros M ≤ digitLength (Nat.factorial M + r) := by
      have := digitLength_factorial_add (M := M) (r := r) hr
      have hf := digitLength_factorial_eq M
      omega
    omega
  have hsuffix :
      (decimalDigits (Nat.factorial M + r)).drop
          (digitLength (Nat.factorial M + r) - digitLength r) =
        decimalDigits r := by
    rw [hlenDrop, ← List.drop_drop, hlast, List.drop_append, List.drop_replicate]
    simp
  rw [hsuf] at hsuffix
  exact List.reverse_injective (by simpa using hsuffix)

theorem leading_zero_run_of_palindromic_factorial_add {M r : ℕ}
    (hM : 5 ≤ M)
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r) :
    ((decimalDigits (Nat.factorial M + r)).drop (digitLength r)).take
        (factorialTrailingZeros M - digitLength r) =
      List.replicate (factorialTrailingZeros M - digitLength r) 0 := by
  obtain ⟨hr0, _hr10⟩ := palindromic_factorial_add_remainder_ne_zero hM hpal
  have hnpos : Nat.factorial M + r ≠ 0 :=
    Nat.ne_of_gt (Nat.add_pos_left (Nat.factorial_pos M) r)
  have hlast := last_digits_factorial_add (M := M) (r := r) hr
  simp [hr0] at hlast
  let L := digitLength (Nat.factorial M + r)
  let t := factorialTrailingZeros M
  let ℓ := digitLength r
  have hℓt : ℓ ≤ t := digitLength_le_of_lt_pow hr
  have htL : t ≤ L := by
    have := digitLength_factorial_add (M := M) (r := r) hr
    have hf := digitLength_factorial_eq M
    omega
  have htake := take_eq_reverse_drop_of_palindrome hnpos hpal htL
  have hfirst : (decimalDigits (Nat.factorial M + r)).take t =
      (decimalDigits r).reverse ++ List.replicate (t - ℓ) 0 := by
    rw [htake, hlast, List.reverse_append, List.reverse_replicate]
  have hℓlen : ((decimalDigits r).reverse).length = ℓ := by
    simp [digitLength, ℓ]
  have hdrop :
      ((decimalDigits (Nat.factorial M + r)).take t).drop ℓ =
        List.replicate (t - ℓ) 0 := by
    rw [hfirst, List.drop_append_of_le_length (by simp [hℓlen])]
    simp [hℓlen]
  have hslice :
      ((decimalDigits (Nat.factorial M + r)).take t).drop ℓ =
        ((decimalDigits (Nat.factorial M + r)).drop ℓ).take (t - ℓ) := by
    rw [List.drop_take]
  rw [← hslice, hdrop]

theorem leading_digits_factorial_eq_add {M r : ℕ}
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hwin : factorialTrailingZeros M ≤
      digitLength (Nat.factorial M / 10 ^ factorialTrailingZeros M)) :
    (decimalDigits (Nat.factorial M)).take (factorialTrailingZeros M) =
      (decimalDigits (Nat.factorial M + r)).take (factorialTrailingZeros M) := by
  have hf := digits_factorial_eq M
  have hn := digits_factorial_add (M := M) (r := r) hr
  let t := factorialTrailingZeros M
  let q := Nat.factorial M / 10 ^ t
  have hlenq : t ≤ (Nat.digits 10 q).length := by
    simpa [digitLength_eq_digits_length, q, t] using hwin
  have hfact :
      (decimalDigits (Nat.factorial M)).take t =
        ((Nat.digits 10 q).reverse).take t := by
    simp only [decimalDigits, hf, List.reverse_append, List.reverse_replicate]
    rw [List.take_append_of_le_length (by
      simpa [List.length_reverse, q, t] using hlenq)]
  by_cases hr0 : r = 0
  · subst hr0
    simp only [Nat.add_zero]
  · have hsum :
        (decimalDigits (Nat.factorial M + r)).take t =
          ((Nat.digits 10 q).reverse).take t := by
      simp only [decimalDigits, hn, hr0, ↓reduceIte]
      rw [List.reverse_append, List.reverse_append, List.reverse_replicate]
      rw [List.take_append_of_le_length (by
        simpa [List.length_reverse, q, t] using hlenq)]
    exact hfact.trans hsum.symm

theorem leading_zero_run_factorial_of_palindrome {M r : ℕ}
    (hM : 5 ≤ M)
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r)
    (hwin : 2 * factorialTrailingZeros M ≤ digitLength (Nat.factorial M)) :
    ((decimalDigits (Nat.factorial M)).drop (digitLength r)).take
        (factorialTrailingZeros M - digitLength r) =
      List.replicate (factorialTrailingZeros M - digitLength r) 0 := by
  have hpref := leading_digits_factorial_eq_add (M := M) (r := r) hr (by
    have hf := digitLength_factorial_eq M
    omega)
  have hrun := leading_zero_run_of_palindromic_factorial_add hM hr hpal
  have hℓt : digitLength r ≤ factorialTrailingZeros M := digitLength_le_of_lt_pow hr
  have htake :
      ((decimalDigits (Nat.factorial M)).take (factorialTrailingZeros M)).drop
          (digitLength r) =
        ((decimalDigits (Nat.factorial M + r)).take (factorialTrailingZeros M)).drop
          (digitLength r) := by
    rw [hpref]
  have hleft :
      ((decimalDigits (Nat.factorial M)).drop (digitLength r)).take
          (factorialTrailingZeros M - digitLength r) =
        ((decimalDigits (Nat.factorial M)).take (factorialTrailingZeros M)).drop
          (digitLength r) := by
    rw [List.drop_take]
  have hright :
      ((decimalDigits (Nat.factorial M + r)).drop (digitLength r)).take
          (factorialTrailingZeros M - digitLength r) =
        ((decimalDigits (Nat.factorial M + r)).take (factorialTrailingZeros M)).drop
          (digitLength r) := by
    rw [List.drop_take]
  rw [hleft, htake, ← hright, hrun]

theorem digitReversal_digitLength {r : ℕ} (hr : r ≠ 0) (hmod : r % 10 ≠ 0) :
    digitLength (digitReversal r) = digitLength r := by
  have hdig := decimalDigits_digitReversal hr hmod
  simp [digitLength, hdig, List.length_reverse]

theorem leading_value_eq_div {n k : ℕ} (hk : k ≤ digitLength n) :
    Nat.ofDigits 10 (((decimalDigits n).take k).reverse) =
      n / 10 ^ (digitLength n - k) := by
  have hmod := Nat.self_div_pow_eq_ofDigits_drop (p := 10) (digitLength n - k) n (by decide)
  -- `n / 10^(L-k)` is the value of the most significant `k` digits.
  have hdrop :
      (Nat.digits 10 n).drop (digitLength n - k) =
        ((decimalDigits n).take k).reverse := by
    have hlen : (Nat.digits 10 n).length = digitLength n := by
      simp [digitLength_eq_digits_length]
    rw [← List.reverse_reverse ((Nat.digits 10 n).drop (digitLength n - k))]
    rw [List.reverse_drop]
    simp [decimalDigits, hlen, Nat.sub_sub_self hk]
  rw [hmod, hdrop]

theorem factorial_leading_eq_digitReversal {M r : ℕ}
    (hM : 5 ≤ M)
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r)
    (hwin : 2 * factorialTrailingZeros M ≤ digitLength (Nat.factorial M)) :
    Nat.factorial M / 10 ^ (digitLength (Nat.factorial M) - digitLength r) =
      digitReversal r := by
  obtain ⟨hr0, hr10⟩ := palindromic_factorial_add_remainder_ne_zero hM hpal
  have hlead := leading_digits_eq_reverse_remainder hM hr hpal
  have hpref := leading_digits_factorial_eq_add (M := M) (r := r) hr (by
    have hf := digitLength_factorial_eq M
    omega)
  have hℓt : digitLength r ≤ factorialTrailingZeros M := digitLength_le_of_lt_pow hr
  have htake :
      (decimalDigits (Nat.factorial M)).take (digitLength r) =
        (decimalDigits r).reverse := by
    have h1 :
        (decimalDigits (Nat.factorial M)).take (digitLength r) =
          ((decimalDigits (Nat.factorial M)).take (factorialTrailingZeros M)).take
            (digitLength r) := by
      rw [List.take_take, Nat.min_eq_left hℓt]
    have h2 :
        (decimalDigits (Nat.factorial M + r)).take (digitLength r) =
          ((decimalDigits (Nat.factorial M + r)).take (factorialTrailingZeros M)).take
            (digitLength r) := by
      rw [List.take_take, Nat.min_eq_left hℓt]
    rw [h1, hpref, ← h2, hlead]
  have hlen : digitLength r ≤ digitLength (Nat.factorial M) := by
    have hf := digitLength_factorial_eq M
    omega
  have hval := leading_value_eq_div (n := Nat.factorial M) (k := digitLength r) hlen
  have hrev : ((decimalDigits r).reverse).reverse = decimalDigits r :=
    List.reverse_reverse _
  have hdigits : decimalDigits (digitReversal r) = (decimalDigits r).reverse :=
    decimalDigits_digitReversal hr0 hr10
  rw [htake, List.reverse_reverse] at hval
  calc
    Nat.factorial M / 10 ^ (digitLength (Nat.factorial M) - digitLength r) =
        Nat.ofDigits 10 (decimalDigits r) := hval.symm
    _ = digitReversal r := rfl

theorem factorial_decomposition_of_palindrome {M r : ℕ}
    (hM : 5 ≤ M)
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r)
    (hwin : 2 * factorialTrailingZeros M ≤ digitLength (Nat.factorial M)) :
    ∃ P,
      Nat.factorial M =
        digitReversal r *
            10 ^ (digitLength (Nat.factorial M) - digitLength r) +
          P * 10 ^ factorialTrailingZeros M ∧
        P < 10 ^ (digitLength (Nat.factorial M) - 2 * factorialTrailingZeros M) := by
  obtain ⟨hr0, _⟩ := palindromic_factorial_add_remainder_ne_zero hM hpal
  let L := digitLength (Nat.factorial M)
  let t := factorialTrailingZeros M
  let ℓ := digitLength r
  have hℓt : ℓ ≤ t := digitLength_le_of_lt_pow hr
  have hℓpos : 0 < ℓ := digitLength_pos_of_ne_zero hr0
  have htL : t ≤ L := by
    have hf := digitLength_factorial_eq M
    omega
  have hdivLead := factorial_leading_eq_digitReversal hM hr hpal hwin
  have hsplit :
      Nat.factorial M =
        Nat.factorial M / 10 ^ (L - t) * 10 ^ (L - t) +
          Nat.factorial M % 10 ^ (L - t) :=
    by
      have := Nat.div_add_mod (Nat.factorial M) (10 ^ (L - t))
      calc
        Nat.factorial M =
            10 ^ (L - t) * (Nat.factorial M / 10 ^ (L - t)) +
              Nat.factorial M % 10 ^ (L - t) := this.symm
        _ = Nat.factorial M / 10 ^ (L - t) * 10 ^ (L - t) +
              Nat.factorial M % 10 ^ (L - t) := by
          rw [Nat.mul_comm]
  have hleadT :
      Nat.factorial M / 10 ^ (L - t) =
        digitReversal r * 10 ^ (t - ℓ) := by
    have hdiv :
        Nat.factorial M / 10 ^ (L - ℓ) = digitReversal r := hdivLead
    have hpow : 10 ^ (L - ℓ) = 10 ^ (L - t) * 10 ^ (t - ℓ) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have : Nat.factorial M / 10 ^ (L - ℓ) =
        Nat.factorial M / 10 ^ (L - t) / 10 ^ (t - ℓ) := by
      rw [hpow, Nat.div_div_eq_div_mul]
    have hmul :
        Nat.factorial M / 10 ^ (L - t) =
          (Nat.factorial M / 10 ^ (L - t) / 10 ^ (t - ℓ)) * 10 ^ (t - ℓ) +
            (Nat.factorial M / 10 ^ (L - t)) % 10 ^ (t - ℓ) :=
      by
        have := Nat.div_add_mod (Nat.factorial M / 10 ^ (L - t)) (10 ^ (t - ℓ))
        calc
          Nat.factorial M / 10 ^ (L - t) =
              10 ^ (t - ℓ) * (Nat.factorial M / 10 ^ (L - t) / 10 ^ (t - ℓ)) +
                (Nat.factorial M / 10 ^ (L - t)) % 10 ^ (t - ℓ) := this.symm
          _ = (Nat.factorial M / 10 ^ (L - t) / 10 ^ (t - ℓ)) * 10 ^ (t - ℓ) +
                (Nat.factorial M / 10 ^ (L - t)) % 10 ^ (t - ℓ) := by
            rw [Nat.mul_comm]
    -- The leading `t` digits are the reversed remainder followed by zeros,
    -- so the leading value is divisible by `10^(t-ℓ)`.
    have hzeros := leading_zero_run_factorial_of_palindrome hM hr hpal hwin
    have hmod0 : (Nat.factorial M / 10 ^ (L - t)) % 10 ^ (t - ℓ) = 0 := by
      -- The last `t - ℓ` digits of the leading value are the zero run.
      have hval := leading_value_eq_div (n := Nat.factorial M) (k := t) (by omega)
      have htake :
          (decimalDigits (Nat.factorial M)).take t =
            (decimalDigits (Nat.factorial M)).take ℓ ++
              List.replicate (t - ℓ) 0 := by
        have hlenTake : ((decimalDigits (Nat.factorial M)).take t).length = t := by
          have hlenD : (decimalDigits (Nat.factorial M)).length = L := rfl
          simp [hlenD, L]
          omega
        have hdrop :
            ((decimalDigits (Nat.factorial M)).take t).drop ℓ =
              List.replicate (t - ℓ) 0 := by
          have := hzeros
          have hslice :
              ((decimalDigits (Nat.factorial M)).take t).drop ℓ =
                ((decimalDigits (Nat.factorial M)).drop ℓ).take (t - ℓ) := by
            have ht : t = ℓ + (t - ℓ) := by omega
            rw [ht, ← List.drop_take]
          rw [hslice, hzeros]
        have hfirst :
            ((decimalDigits (Nat.factorial M)).take t).take ℓ =
              (decimalDigits (Nat.factorial M)).take ℓ := by
          rw [List.take_take, Nat.min_eq_left hℓt]
        calc
          (decimalDigits (Nat.factorial M)).take t =
              ((decimalDigits (Nat.factorial M)).take t).take ℓ ++
                ((decimalDigits (Nat.factorial M)).take t).drop ℓ :=
            (List.take_append_drop ℓ _).symm
          _ = (decimalDigits (Nat.factorial M)).take ℓ ++ List.replicate (t - ℓ) 0 := by
            rw [hfirst, hdrop]
      have hof :
          Nat.ofDigits 10 (((decimalDigits (Nat.factorial M)).take t).reverse) =
            Nat.factorial M / 10 ^ (L - t) := hval
      rw [htake, List.reverse_append, List.reverse_replicate] at hof
      have hof0 : Nat.ofDigits 10 (List.replicate (t - ℓ) 0) = 0 := by
        induction t - ℓ with
        | zero => simp
        | succ k ih =>
          simp [List.replicate_succ, Nat.ofDigits, ih]
      rw [Nat.ofDigits_append, hof0, Nat.zero_add] at hof
      have : Nat.factorial M / 10 ^ (L - t) =
          Nat.ofDigits 10 (((decimalDigits (Nat.factorial M)).take ℓ).reverse) *
            10 ^ (t - ℓ) := by
        rw [← hof, List.length_replicate, Nat.mul_comm]
      rw [this, Nat.mul_mod_left]
    have hquot : Nat.factorial M / 10 ^ (L - t) / 10 ^ (t - ℓ) = digitReversal r := by
      rw [← this, hdiv]
    rw [hmul, hmod0, Nat.add_zero, hquot]
  let P := (Nat.factorial M % 10 ^ (L - t)) / 10 ^ t
  have hdvdRem : 10 ^ t ∣ Nat.factorial M % 10 ^ (L - t) := by
    have hdvdF := ten_pow_factorialTrailingZeros_dvd M
    have hdvdPow : 10 ^ t ∣ 10 ^ (L - t) :=
      Nat.pow_dvd_pow 10 (by omega)
    exact (Nat.dvd_mod_iff hdvdPow).mpr hdvdF
  have hrem : Nat.factorial M % 10 ^ (L - t) = P * 10 ^ t := by
    exact (Nat.div_mul_cancel hdvdRem).symm
  refine ⟨P, ?_, ?_⟩
  · calc
      Nat.factorial M =
          Nat.factorial M / 10 ^ (L - t) * 10 ^ (L - t) +
            Nat.factorial M % 10 ^ (L - t) := hsplit
      _ = digitReversal r * 10 ^ (t - ℓ) * 10 ^ (L - t) + P * 10 ^ t := by
        rw [hleadT, hrem]
      _ = digitReversal r * 10 ^ (L - ℓ) + P * 10 ^ t := by
        congr 1
        rw [Nat.mul_assoc, ← Nat.pow_add]
        congr 1
        have hexp : t - ℓ + (L - t) = L - ℓ := by omega
        rw [hexp]
  · have hlt : Nat.factorial M % 10 ^ (L - t) < 10 ^ (L - t) :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    have : P < 10 ^ (L - t) / 10 ^ t := by
      have hP : P = (Nat.factorial M % 10 ^ (L - t)) / 10 ^ t := rfl
      rw [hP]
      exact Nat.div_lt_of_lt_mul (by
        have : 10 ^ (L - t) = 10 ^ t * 10 ^ (L - 2 * t) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        -- P < 10^(L-2t) iff remainder < 10^(L-t), after dividing by 10^t.
        have hmul : 10 ^ t * (10 ^ (L - t) / 10 ^ t) = 10 ^ (L - t) :=
          Nat.mul_div_cancel' (Nat.pow_dvd_pow 10 (by omega))
        have hlt' : Nat.factorial M % 10 ^ (L - t) <
            10 ^ t * ((Nat.factorial M % 10 ^ (L - t)) / 10 ^ t + 1) :=
          Nat.lt_mul_div_succ _ (Nat.pow_pos (by decide))
        have hle : (Nat.factorial M % 10 ^ (L - t)) / 10 ^ t + 1 ≤
            10 ^ (L - t) / 10 ^ t := by
          have hdivlt : (Nat.factorial M % 10 ^ (L - t)) / 10 ^ t <
              10 ^ (L - t) / 10 ^ t :=
            Nat.div_lt_of_lt_mul (by
              have hmul' : 10 ^ t * (10 ^ (L - 2 * t)) = 10 ^ (L - t) := by
                rw [← Nat.pow_add]
                congr 1
                omega
              have hquot : 10 ^ (L - t) / 10 ^ t = 10 ^ (L - 2 * t) := by
                rw [Nat.pow_div (by omega) (by decide)]
                congr 1
                omega
              rw [hquot, hmul']
              exact hlt)
          omega
        exact lt_of_lt_of_le hlt' (Nat.mul_le_mul_left _ hle))
    have hdivpow : 10 ^ (L - t) / 10 ^ t = 10 ^ (L - 2 * t) := by
      rw [Nat.pow_div (by omega) (by decide)]
      congr 1
      omega
    simpa [hdivpow, L, t] using this

theorem digitReversal_ge_pow {r : ℕ} (hr : r ≠ 0) (hmod : r % 10 ≠ 0) :
    10 ^ (digitLength r - 1) ≤ digitReversal r := by
  have hlen := digitReversal_digitLength hr hmod
  have hne : digitReversal r ≠ 0 := by
    intro hz
    have : digitLength (digitReversal r) = 0 := by
      simp [hz, digitLength, decimalDigits]
    have := digitLength_pos_of_ne_zero hr
    omega
  simpa [hlen] using pow_digitLength_le hne

theorem palindromic_factorial_nat_approx {M r : ℕ}
    (hM : 5 ≤ M)
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r)
    (hwin : 2 * factorialTrailingZeros M ≤ digitLength (Nat.factorial M)) :
    digitReversal r * 10 ^ (digitLength (Nat.factorial M) - digitLength r) ≤
        Nat.factorial M ∧
      (Nat.factorial M -
          digitReversal r * 10 ^ (digitLength (Nat.factorial M) - digitLength r)) *
          10 ^ (factorialTrailingZeros M - 1) <
        digitReversal r * 10 ^ (digitLength (Nat.factorial M) - digitLength r) := by
  obtain ⟨hr0, hr10⟩ := palindromic_factorial_add_remainder_ne_zero hM hpal
  obtain ⟨P, hPeq, hPlt⟩ := factorial_decomposition_of_palindrome hM hr hpal hwin
  let L := digitLength (Nat.factorial M)
  let t := factorialTrailingZeros M
  let ℓ := digitLength r
  let A := digitReversal r * 10 ^ (L - ℓ)
  have htpos : 1 ≤ t := factorialTrailingZeros_pos hM
  have hℓpos : 1 ≤ ℓ := digitLength_pos_of_ne_zero hr0
  have hAle : A ≤ Nat.factorial M := by
    rw [hPeq]
    exact Nat.le_add_right _ _
  have hexcess : Nat.factorial M - A = P * 10 ^ t := by
    rw [hPeq, Nat.add_sub_cancel_left]
  have hR : 10 ^ (ℓ - 1) ≤ digitReversal r := digitReversal_ge_pow hr0 hr10
  have hAge : 10 ^ (L - 1) ≤ A := by
    have hpow : 10 ^ (ℓ - 1) * 10 ^ (L - ℓ) = 10 ^ (L - 1) := by
      rw [← Nat.pow_add]
      congr 1
      have hℓL : ℓ ≤ L := by
        have : ℓ ≤ t := digitLength_le_of_lt_pow hr
        omega
      have hLpos : 1 ≤ L := by omega
      omega
    have := Nat.mul_le_mul_right (10 ^ (L - ℓ)) hR
    simpa [A, hpow] using this
  have hPbound : P * 10 ^ (2 * t - 1) < 10 ^ (L - 1) := by
    have hPle : P ≤ 10 ^ (L - 2 * t) - 1 := Nat.le_pred_of_lt hPlt
    have hmul : P * 10 ^ (2 * t - 1) ≤ (10 ^ (L - 2 * t) - 1) * 10 ^ (2 * t - 1) :=
      Nat.mul_le_mul_right _ hPle
    have hstrict : (10 ^ (L - 2 * t) - 1) * 10 ^ (2 * t - 1) < 10 ^ (L - 1) := by
      have hpos : 0 < 10 ^ (2 * t - 1) := Nat.pow_pos (by decide)
      have : (10 ^ (L - 2 * t) - 1) * 10 ^ (2 * t - 1) <
          10 ^ (L - 2 * t) * 10 ^ (2 * t - 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)) hpos
      have hsum : 10 ^ (L - 2 * t) * 10 ^ (2 * t - 1) = 10 ^ (L - 1) := by
        rw [← Nat.pow_add]
        congr 1
        have hLpos : 1 ≤ L := by
          have : 1 ≤ t := htpos
          omega
        omega
      simpa [hsum] using this
    exact lt_of_le_of_lt hmul hstrict
  refine ⟨hAle, ?_⟩
  rw [hexcess]
  have hscale : P * 10 ^ t * 10 ^ (t - 1) = P * 10 ^ (2 * t - 1) := by
    rw [Nat.mul_assoc, ← Nat.pow_add]
    congr 1
    have : t + (t - 1) = 2 * t - 1 := by omega
    rw [this]
  rw [hscale]
  exact lt_of_lt_of_le hPbound hAge

theorem palindromic_factorial_log_approx {M r : ℕ}
    (hM : 5 ≤ M)
    (hr : r < 10 ^ factorialTrailingZeros M)
    (hpal : digitReversal (Nat.factorial M + r) = Nat.factorial M + r)
    (hwin : 2 * factorialTrailingZeros M ≤ digitLength (Nat.factorial M)) :
    0 ≤ Real.log (Nat.factorial M) / Real.log 10 -
        Real.log (digitReversal r) / Real.log 10 -
        ((digitLength (Nat.factorial M) - digitLength r : ℕ) : ℝ) ∧
      Real.log (Nat.factorial M) / Real.log 10 -
        Real.log (digitReversal r) / Real.log 10 -
        ((digitLength (Nat.factorial M) - digitLength r : ℕ) : ℝ) <
        ((10 : ℝ) / (10 : ℝ) ^ factorialTrailingZeros M) / Real.log 10 := by
  obtain ⟨hr0, hr10⟩ := palindromic_factorial_add_remainder_ne_zero hM hpal
  obtain ⟨hAle, hlt⟩ := palindromic_factorial_nat_approx hM hr hpal hwin
  let L := digitLength (Nat.factorial M)
  let t := factorialTrailingZeros M
  let ℓ := digitLength r
  let A := digitReversal r * 10 ^ (L - ℓ)
  have hRpos : 0 < digitReversal r := by
    have := digitReversal_ge_pow hr0 hr10
    exact lt_of_lt_of_le (Nat.pow_pos (by decide)) this
  have hApos : 0 < A := Nat.mul_pos hRpos (Nat.pow_pos (by decide))
  have hFpos : 0 < Nat.factorial M := Nat.factorial_pos M
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hratio :
      Real.log (Nat.factorial M) / Real.log 10 -
          Real.log (digitReversal r) / Real.log 10 -
          ((L - ℓ : ℕ) : ℝ) =
        Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) / Real.log 10 := by
    have hA : (A : ℝ) = (digitReversal r : ℝ) * (10 : ℝ) ^ (L - ℓ) := by
      simp [A]
    have hlogA : Real.log (A : ℝ) =
        Real.log (digitReversal r) + ((L - ℓ : ℕ) : ℝ) * Real.log 10 := by
      rw [hA, Real.log_mul (by exact_mod_cast hRpos.ne') (by positivity), Real.log_pow]
    rw [Real.log_div (by exact_mod_cast hFpos.ne') (by exact_mod_cast hApos.ne'), hlogA]
    field_simp [hlog10.ne']
    ring
  have hge1 : (1 : ℝ) ≤ (Nat.factorial M : ℝ) / (A : ℝ) := by
    have hApos' : (0 : ℝ) < A := by exact_mod_cast hApos
    exact (one_le_div hApos').mpr (by exact_mod_cast hAle)
  have hnonneg : 0 ≤ Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) / Real.log 10 := by
    have : 0 ≤ Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) :=
      Real.log_nonneg hge1
    exact div_nonneg this hlog10.le
  have htpos : 1 ≤ t := factorialTrailingZeros_pos hM
  have hratioLt :
      (Nat.factorial M : ℝ) / (A : ℝ) - 1 <
        (10 : ℝ) / (10 : ℝ) ^ t := by
    have hApos' : (0 : ℝ) < A := by exact_mod_cast hApos
    have hsub : (Nat.factorial M : ℝ) - (A : ℝ) =
        ((Nat.factorial M - A : ℕ) : ℝ) := by
      rw [Nat.cast_sub hAle]
    have hscaled :
        ((Nat.factorial M - A : ℕ) : ℝ) * (10 : ℝ) ^ (t - 1) < (A : ℝ) := by
      have hlt' :
          (Nat.factorial M - A) * 10 ^ (t - 1) < A := by
        simpa [A, L, ℓ, t] using hlt
      exact_mod_cast hlt'
    have hdiv : ((Nat.factorial M - A : ℕ) : ℝ) / (A : ℝ) <
        1 / (10 : ℝ) ^ (t - 1) := by
      have hpowpos : (0 : ℝ) < (10 : ℝ) ^ (t - 1) := by positivity
      rw [div_lt_div_iff₀ hApos' hpowpos]
      simpa [mul_comm] using hscaled
    have hpow : (1 : ℝ) / (10 : ℝ) ^ (t - 1) = (10 : ℝ) / (10 : ℝ) ^ t := by
      have ht : t = (t - 1) + 1 := by omega
      have hpowt : (10 : ℝ) ^ t = (10 : ℝ) ^ (t - 1) * 10 := by
        conv_lhs => rw [ht]
        rw [pow_succ]
      rw [hpowt]
      field_simp
    have : (Nat.factorial M : ℝ) / (A : ℝ) - 1 =
        ((Nat.factorial M - A : ℕ) : ℝ) / (A : ℝ) := by
      field_simp [hApos'.ne']
      rw [hsub]
    rw [this]
    simpa [hpow] using hdiv
  have hloglt :
      Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) / Real.log 10 <
        ((10 : ℝ) / (10 : ℝ) ^ t) / Real.log 10 := by
    let u := (Nat.factorial M : ℝ) / (A : ℝ) - 1
    have hu0 : 0 ≤ u := by
      dsimp [u]
      linarith
    have hlogle : Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) ≤ u := by
      have hpos : 0 < (Nat.factorial M : ℝ) / (A : ℝ) := by
        have : (0 : ℝ) < A := by exact_mod_cast hApos
        exact div_pos (by exact_mod_cast hFpos) this
      have := Real.log_le_sub_one_of_pos hpos
      dsimp [u]
      linarith
    by_cases hu : u = 0
    · have hlog0 : Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) = 0 := by
        have : (Nat.factorial M : ℝ) / (A : ℝ) = 1 := by
          dsimp [u] at hu
          linarith
        simp [this]
      have hposbound : 0 < ((10 : ℝ) / (10 : ℝ) ^ t) / Real.log 10 := by
        positivity
      simpa [hlog0] using hposbound
    · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
      have hloglt' : Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) < u := by
        have hpos : 0 < (Nat.factorial M : ℝ) / (A : ℝ) := by
          have : (0 : ℝ) < A := by exact_mod_cast hApos
          exact div_pos (by exact_mod_cast hFpos) this
        have hne : (Nat.factorial M : ℝ) / (A : ℝ) ≠ 1 := by
          intro heq
          apply hu
          dsimp [u]
          linarith
        have := Real.log_lt_sub_one_of_pos hpos hne
        dsimp [u]
        linarith
      have : Real.log ((Nat.factorial M : ℝ) / (A : ℝ)) / Real.log 10 <
          u / Real.log 10 :=
        div_lt_div_of_pos_right hloglt' hlog10
      have hule : u / Real.log 10 <
          ((10 : ℝ) / (10 : ℝ) ^ t) / Real.log 10 :=
        div_lt_div_of_pos_right hratioLt hlog10
      exact lt_trans this hule
  constructor
  · simpa [hratio, L, ℓ] using hnonneg
  · simpa [hratio, L, ℓ, t] using hloglt

theorem bushuev_tail_digit_lt {m n : ℕ} {tail : List (List ℕ)}
    (hflat : (Nat.digits 10 m :: tail).flatten = Nat.digits 10 n)
    {b : List ℕ} (hb : b ∈ tail) {d : ℕ} (hd : d ∈ b) : d < 10 := by
  have hmem : d ∈ (Nat.digits 10 m :: tail).flatten := by
    simp only [List.flatten_cons, List.mem_append]
    exact Or.inr (mem_flatten_of_mem hb hd)
  have : d ∈ Nat.digits 10 n := by
    simpa [hflat] using hmem
  exact Nat.digits_lt_base (by decide : 1 < 10) this

theorem bushuev_tail_cost_le {m n : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) :
    (tail.map fun block => Nat.factorial (Nat.ofDigits 10 block)).sum ≤
      tail.length * Nat.factorial 99 := by
  obtain ⟨_hm, hflat, hblocks, _hcost, _hr⟩ := hw
  have hle : ∀ b ∈ tail, Nat.factorial (Nat.ofDigits 10 b) ≤ Nat.factorial 99 := by
    intro b hb
    have hval : Nat.ofDigits 10 b ≤ 99 :=
      ofDigits_le_of_length_le_two (hblocks b hb).2
        (fun d hd => bushuev_tail_digit_lt hflat hb hd)
    exact Nat.factorial_le hval
  have hsum :
      (tail.map fun block => Nat.factorial (Nat.ofDigits 10 block)).sum ≤
        (tail.map fun _ => Nat.factorial 99).sum := by
    refine List.sum_le_sum ?_
    intro b hb
    exact hle b hb
  have hconst : (tail.map fun _ => Nat.factorial 99).sum =
      tail.length * Nat.factorial 99 := by
    induction tail with
    | nil => simp
    | cons b bs ih =>
      simp [List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_comm]
  simpa [hconst] using hsum

theorem bushuev_remainder_eq_tail_cost {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) (hn : n = Nat.factorial m + r) :
    r = (tail.map fun block => Nat.factorial (Nat.ofDigits 10 block)).sum := by
  obtain ⟨_hm, _hflat, _hblocks, hcost, _hr⟩ := hw
  have hcost' :
      Nat.factorial m +
          (tail.map fun block => Nat.factorial (Nat.ofDigits 10 block)).sum = n := by
    simpa [leastSignificantCost, List.map_cons, List.sum_cons, Nat.ofDigits_digits] using hcost
  omega

theorem bushuev_remainder_le {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) (hn : n = Nat.factorial m + r) :
    r ≤ tail.length * Nat.factorial 99 := by
  rw [bushuev_remainder_eq_tail_cost hw hn]
  exact bushuev_tail_cost_le hw

theorem length_le_flatten_of_pos {blocks : List (List ℕ)}
    (h : ∀ b ∈ blocks, 0 < b.length) :
    blocks.length ≤ blocks.flatten.length := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have hb : 1 ≤ b.length := Nat.succ_le_of_lt (h b (by simp))
    have ih' : bs.length ≤ bs.flatten.length :=
      ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

theorem bushuev_tail_length_le {m n : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) :
    tail.length ≤ digitLength n := by
  obtain ⟨_hm, hflat, hblocks, _hcost, _hr⟩ := hw
  have hlen : tail.length ≤ tail.flatten.length :=
    length_le_flatten_of_pos fun b hb => (hblocks b hb).1
  have hflatlen : tail.flatten.length ≤ (Nat.digits 10 n).length := by
    have hlenEq :
        (Nat.digits 10 m).length + tail.flatten.length = (Nat.digits 10 n).length := by
      have := congrArg List.length hflat
      simpa [List.flatten_cons, List.length_append] using this
    omega
  simpa [digitLength_eq_digits_length] using le_trans hlen hflatlen

/-- A Bushuev remainder is at most the digit length times `99!`. -/
theorem bushuev_remainder_le_digitLength {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) (hn : n = Nat.factorial m + r) :
    r ≤ digitLength n * Nat.factorial 99 :=
  le_trans (bushuev_remainder_le hw hn)
    (Nat.mul_le_mul_right _ (bushuev_tail_length_le hw))

theorem digitLength_add_le_factorial {m r : ℕ} (_hm : 1 ≤ m)
    (hr : r ≤ Nat.factorial m) :
    digitLength (Nat.factorial m + r) ≤ digitLength (Nat.factorial m) + 1 := by
  have hle : Nat.factorial m + r ≤ 2 * Nat.factorial m := by omega
  have hmono := digitLength_mono hle
  have htwo : digitLength (2 * Nat.factorial m) ≤ digitLength (Nat.factorial m) + 1 := by
    have hlt : 2 * Nat.factorial m < 10 ^ (digitLength (Nat.factorial m) + 1) := by
      have hF : Nat.factorial m < 10 ^ digitLength (Nat.factorial m) :=
        lt_pow_digitLength _
      have : 2 * Nat.factorial m < 2 * 10 ^ digitLength (Nat.factorial m) :=
        Nat.mul_lt_mul_of_pos_left hF (by decide)
      have hpow : 2 * 10 ^ digitLength (Nat.factorial m) ≤
          10 ^ (digitLength (Nat.factorial m) + 1) := by
        rw [Nat.pow_succ]
        have : 2 * 10 ^ digitLength (Nat.factorial m) ≤
            10 * 10 ^ digitLength (Nat.factorial m) :=
          Nat.mul_le_mul_right _ (by decide)
        simpa [Nat.mul_comm] using this
      exact lt_of_lt_of_le this hpow
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) (2 * Nat.factorial m)).mpr hlt
    simpa [digitLength_eq_digits_length] using this
  exact le_trans hmono htwo

theorem forty_mul_le_ten_pow {k : ℕ} (hk : 3 ≤ k) : 40 * k ≤ 10 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk3 : 3 ≤ k
    · have hih := ih hk3
      have h40 : 40 ≤ 10 ^ k := by
        have : 10 ^ 3 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk3
        omega
      calc
        40 * (k + 1) = 40 * k + 40 := by ring
        _ ≤ 10 ^ k + 10 ^ k := Nat.add_le_add hih h40
        _ = 2 * 10 ^ k := by ring
        _ ≤ 10 * 10 ^ k := Nat.mul_le_mul_right _ (by decide)
        _ = 10 ^ (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
    · have : k = 2 := by omega
      subst this
      decide

theorem forty_mul_log_le {m : ℕ} (hm : 1000 ≤ m) :
    40 * Nat.log 10 m ≤ m := by
  have hlog : 3 ≤ Nat.log 10 m := by
    have : Nat.log 10 1000 ≤ Nat.log 10 m := Nat.log_mono_right hm
    have h1000 : Nat.log 10 1000 = 3 := by decide
    omega
  have hpow : 10 ^ Nat.log 10 m ≤ m := Nat.pow_log_le_self 10 (by omega)
  exact le_trans (forty_mul_le_ten_pow hlog) hpow

theorem digitLength_le_log_succ {n : ℕ} (hn : n ≠ 0) :
    digitLength n ≤ Nat.log 10 n + 1 := by
  rw [digitLength_eq_log_add_one hn]

theorem self_lt_ten_pow_half {D : ℕ} (hD : 20 ≤ D) : D < 10 ^ (D / 2) := by
  induction D, hD using Nat.le_induction with
  | base => decide
  | succ D hD ih =>
    by_cases heven : D % 2 = 0
    · have hdiv : (D + 1) / 2 = D / 2 := by omega
      rw [hdiv]
      have hle : D + 1 ≤ 10 ^ (D / 2) := Nat.succ_le_of_lt ih
      have hne : D + 1 ≠ 10 ^ (D / 2) := by
        intro heq
        have hodd : (D + 1) % 2 = 1 := by omega
        have hevenPow : 10 ^ (D / 2) % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd
            (dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self 10 (by omega : D / 2 ≠ 0)))
        omega
      exact lt_of_le_of_ne hle hne
    · have hodd : D % 2 = 1 := by omega
      have hdiv : (D + 1) / 2 = D / 2 + 1 := by omega
      rw [hdiv, Nat.pow_succ]
      have : D + 1 ≤ 2 * D := by omega
      have : 2 * D < 2 * 10 ^ (D / 2) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      have : 2 * 10 ^ (D / 2) ≤ 10 * 10 ^ (D / 2) :=
        Nat.mul_le_mul_right _ (by decide)
      have : D + 1 < 10 * 10 ^ (D / 2) := by omega
      simpa [Nat.mul_comm] using this

theorem digitLength_le_half {D : ℕ} (hD : 20 ≤ D) : digitLength D ≤ D / 2 := by
  have hne : D ≠ 0 := by omega
  have hlt : Nat.log 10 D < D / 2 := by
    by_contra h
    have hle : D / 2 ≤ Nat.log 10 D := Nat.le_of_not_gt h
    have hpow : 10 ^ (D / 2) ≤ 10 ^ Nat.log 10 D :=
      Nat.pow_le_pow_right (by decide) hle
    have hself : 10 ^ Nat.log 10 D ≤ D := Nat.pow_log_le_self 10 hne
    have : 10 ^ (D / 2) ≤ D := le_trans hpow hself
    exact (not_le_of_gt (self_lt_ten_pow_half hD)) this
  have hlen := digitLength_le_log_succ hne
  omega

theorem factorial_ge_hundred_pow {m : ℕ} (hm : 110 ≤ m) :
    Nat.factorial 99 * 100 ^ (m - 99) ≤ Nat.factorial m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hfac :
        (110 : ℕ).descFactorial 11 * Nat.factorial (110 - 11) = Nat.factorial 110 :=
      Nat.factorial_mul_descFactorial (n := 110) (k := 11) (by decide)
    have h99 : 110 - 11 = 99 := by decide
    have hprod : 100 ^ 11 ≤ (110 : ℕ).descFactorial 11 := by
      have hle : ∀ i ∈ Finset.range 11, 100 ≤ 110 - i := by
        intro i hi
        have : i < 11 := Finset.mem_range.mp hi
        omega
      have hleprod := Finset.prod_le_prod (s := Finset.range 11)
        (fun _ _ => Nat.zero_le 100) hle
      have hconst : (∏ _i ∈ Finset.range 11, (100 : ℕ)) = 100 ^ 11 := by
        rw [Finset.prod_const, Finset.card_range]
      rw [Nat.descFactorial_eq_prod_range, ← hconst]
      exact hleprod
    have hpow : 110 - 99 = 11 := by decide
    rw [hpow]
    have hmul : Nat.factorial 99 * 100 ^ 11 ≤
        Nat.factorial 99 * (110 : ℕ).descFactorial 11 :=
      Nat.mul_le_mul_left _ hprod
    have heq : Nat.factorial 99 * (110 : ℕ).descFactorial 11 = Nat.factorial 110 := by
      rw [← h99, Nat.mul_comm]
      exact hfac
    exact le_trans hmul (le_of_eq heq)
  | succ m hm ih =>
    have hpow : 100 ^ (m + 1 - 99) = 100 * 100 ^ (m - 99) := by
      have : m + 1 - 99 = m - 99 + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    calc
      Nat.factorial 99 * 100 ^ (m + 1 - 99)
          = 100 * (Nat.factorial 99 * 100 ^ (m - 99)) := by
            rw [hpow, Nat.mul_left_comm]
      _ ≤ 100 * Nat.factorial m := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) * Nat.factorial m := Nat.mul_le_mul_right _ (by omega)
      _ = Nat.factorial (m + 1) := (Nat.factorial_succ m).symm

theorem sq_succ_lt_hundred_pow {m : ℕ} (hm : 110 ≤ m) :
    m ^ 2 + 1 < 100 ^ (m - 99) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 100 ^ (m + 1 - 99) = 100 * 100 ^ (m - 99) := by
      have : m + 1 - 99 = m - 99 + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hstep : (m + 1) ^ 2 + 1 < 100 * (m ^ 2 + 1) := by
      have : (m + 1) ^ 2 + 1 = m ^ 2 + 2 * m + 2 := by ring
      rw [this]
      have : m ^ 2 + 2 * m + 2 ≤ 4 * m ^ 2 + 2 := by
        have : 2 * m ≤ m ^ 2 := by
          have hm2 : 2 ≤ m := by omega
          have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
          simpa [pow_two] using this
        omega
      have : 4 * m ^ 2 + 2 < 100 * (m ^ 2 + 1) := by
        have : 4 * m ^ 2 + 2 < 4 * m ^ 2 + 100 := by omega
        have : 4 * m ^ 2 + 100 ≤ 100 * m ^ 2 + 100 := by
          have : 4 * m ^ 2 ≤ 100 * m ^ 2 := Nat.mul_le_mul_right _ (by decide)
          omega
        omega
      omega
    have hmul : 100 * (m ^ 2 + 1) ≤ 100 * 100 ^ (m - 99) :=
      Nat.mul_le_mul_left _ (le_trans (Nat.le_succ _) (Nat.succ_le_of_lt ih))
    have hlt : (m + 1) ^ 2 + 1 < 100 * 100 ^ (m - 99) := lt_of_lt_of_le hstep hmul
    rw [hpow]
    exact hlt

theorem bushuev_parameter_ge_threshold {m n : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) :
    factorialConstructionThreshold ≤ m :=
  hw.1

theorem bushuev_parameter_ge_large {m n : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) :
    2 * 10 ^ 200 ≤ m := by
  have hm := bushuev_parameter_ge_threshold hw
  have hthr : 2 * 10 ^ 200 ≤ factorialConstructionThreshold := by
    unfold factorialConstructionThreshold
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  exact le_trans hthr hm

theorem bushuev_parameter_ge_hundred_ten {m n : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail) : 110 ≤ m := by
  have := bushuev_parameter_ge_large hw
  have : 110 ≤ 2 * 10 ^ 200 := by decide
  omega

theorem sq_add_one_mul_factorial_lt {m : ℕ} (hm : 110 ≤ m) :
    (m ^ 2 + 1) * Nat.factorial 99 < Nat.factorial m := by
  have hlt := sq_succ_lt_hundred_pow hm
  have hle := factorial_ge_hundred_pow hm
  have hmul : (m ^ 2 + 1) * Nat.factorial 99 <
      100 ^ (m - 99) * Nat.factorial 99 :=
    Nat.mul_lt_mul_of_pos_right hlt (Nat.factorial_pos _)
  have hcomm : 100 ^ (m - 99) * Nat.factorial 99 =
      Nat.factorial 99 * 100 ^ (m - 99) := Nat.mul_comm _ _
  exact lt_of_lt_of_le (hcomm ▸ hmul) hle

theorem digitLength_bound_of_large_remainder {D : ℕ}
    (hD : D ≤ digitLength (2 * D * Nat.factorial 99)) :
    D ≤ 2 * digitLength (2 * Nat.factorial 99) + 20 := by
  by_cases hsmall : D < 20
  · omega
  · have hD20 : 20 ≤ D := Nat.le_of_not_gt hsmall
    have hDpos : D ≠ 0 := by omega
    have hmul :
        digitLength (2 * D * Nat.factorial 99) ≤
          digitLength (2 * Nat.factorial 99) + digitLength D := by
      have hrew : 2 * D * Nat.factorial 99 = (2 * Nat.factorial 99) * D := by
        ring
      rw [hrew]
      exact digitLength_mul_le (by decide) hDpos
    have hhalf := digitLength_le_half hD20
    have : D ≤ digitLength (2 * Nat.factorial 99) + D / 2 :=
      le_trans hD (le_trans hmul (Nat.add_le_add_left hhalf _))
    omega

theorem bushuev_remainder_le_factorial {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r) :
    r ≤ Nat.factorial m := by
  by_cases hcase : r ≤ Nat.factorial m
  · exact hcase
  · have hgt : Nat.factorial m < r := Nat.lt_of_not_ge hcase
    have hrD := bushuev_remainder_le_digitLength hw hn
    have hnsmall : n < 2 * digitLength n * Nat.factorial 99 := by
      have : n < r + r := by
        rw [hn]
        omega
      have : n < 2 * (digitLength n * Nat.factorial 99) := by omega
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
    have hleN : n ≤ 2 * digitLength n * Nat.factorial 99 := Nat.le_of_lt hnsmall
    have hDmono :
        digitLength n ≤ digitLength (2 * digitLength n * Nat.factorial 99) :=
      digitLength_mono hleN
    have hDbound := digitLength_bound_of_large_remainder hDmono
    have hrle :
        r ≤ (2 * digitLength (2 * Nat.factorial 99) + 20) * Nat.factorial 99 :=
      le_trans hrD (Nat.mul_le_mul_right _ hDbound)
    have hsmall :
        (2 * digitLength (2 * Nat.factorial 99) + 20) * Nat.factorial 99 <
          Nat.factorial m := by
      have hm := bushuev_parameter_ge_hundred_ten hw
      have hfac : Nat.factorial 110 ≤ Nat.factorial m := Nat.factorial_le hm
      have hlen : digitLength (2 * Nat.factorial 99) ≤ 10000 := by
        have hle : 2 * Nat.factorial 99 ≤ Nat.factorial 100 := by
          have h2 : 2 * Nat.factorial 99 ≤ 100 * Nat.factorial 99 :=
            Nat.mul_le_mul_right _ (by decide)
          have h100 : 100 * Nat.factorial 99 = Nat.factorial 100 :=
            (Nat.factorial_succ 99).symm
          exact le_trans h2 (le_of_eq h100)
        have hmono := digitLength_mono hle
        have hsq := digitLength_factorial_le_sq (M := 100) (by decide)
        exact le_trans hmono (le_trans hsq (by decide))
      have hnum :
          (2 * digitLength (2 * Nat.factorial 99) + 20) * Nat.factorial 99 <
            Nat.factorial 110 := by
        have hle420 :
            (2 * digitLength (2 * Nat.factorial 99) + 20) * Nat.factorial 99 ≤
              20020 * Nat.factorial 99 :=
          Nat.mul_le_mul_right _ (by omega)
        have h420 : 20020 * Nat.factorial 99 < Nat.factorial 99 * 100 ^ 11 := by
          have : 20020 < 100 ^ 11 := by decide
          have := Nat.mul_lt_mul_of_pos_right this (Nat.factorial_pos 99)
          simpa [Nat.mul_comm] using this
        have hpow := factorial_ge_hundred_pow (m := 110) (by decide)
        have : 110 - 99 = 11 := by decide
        rw [this] at hpow
        exact lt_of_le_of_lt hle420 (lt_of_lt_of_le h420 hpow)
      exact lt_of_lt_of_le hnum hfac
    have : r < Nat.factorial m := lt_of_le_of_lt hrle hsmall
    exact (not_lt_of_ge (Nat.le_of_lt this) hgt).elim

theorem bushuev_remainder_lt_factorial {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r) :
    r ≤ (digitLength (Nat.factorial m) + 1) * Nat.factorial 99 ∧
      r < Nat.factorial m := by
  have hle := bushuev_remainder_le_factorial hw hn
  have hm1 : 1 ≤ m := by
    have := bushuev_parameter_ge_hundred_ten hw
    omega
  have hD := digitLength_add_le_factorial hm1 hle
  have hr' : r ≤ (digitLength (Nat.factorial m) + 1) * Nat.factorial 99 := by
    have hlen := bushuev_tail_length_le hw
    have : tail.length ≤ digitLength (Nat.factorial m) + 1 := by
      have : digitLength n = digitLength (Nat.factorial m + r) := by rw [hn]
      omega
    exact le_trans (bushuev_remainder_le hw hn) (Nat.mul_le_mul_right _ this)
  have hDle : digitLength (Nat.factorial m) ≤ m ^ 2 :=
    digitLength_factorial_le_sq hm1
  have hprod :
      (digitLength (Nat.factorial m) + 1) * Nat.factorial 99 ≤
        (m ^ 2 + 1) * Nat.factorial 99 :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hDle 1)
  have hlt := sq_add_one_mul_factorial_lt (bushuev_parameter_ge_hundred_ten hw)
  exact ⟨hr', lt_of_le_of_lt (le_trans hr' hprod) hlt⟩

theorem const_mul_sq_lt_ten_pow {C t : ℕ} (_hC : 1 ≤ C) (ht : 200 ≤ t)
    (hbase : C * 200 ^ 2 < 10 ^ 200) :
    C * t ^ 2 < 10 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ t ht ih =>
    have hstep : C * (t + 1) ^ 2 ≤ 10 * (C * t ^ 2) := by
      have : (t + 1) ^ 2 ≤ 10 * t ^ 2 := by
        have : t + 1 ≤ 2 * t := by omega
        have : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left this 2
        have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        have : 4 * t ^ 2 ≤ 10 * t ^ 2 := Nat.mul_le_mul_right _ (by decide)
        omega
      calc
        C * (t + 1) ^ 2 ≤ C * (10 * t ^ 2) := Nat.mul_le_mul_left _ this
        _ = 10 * (C * t ^ 2) := by ring
    have hlt : 10 * (C * t ^ 2) < 10 * 10 ^ t :=
      Nat.mul_lt_mul_of_pos_left ih (by decide)
    have : C * (t + 1) ^ 2 < 10 ^ (t + 1) := by
      have : 10 * 10 ^ t = 10 ^ (t + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    exact this

theorem bushuev_remainder_lt_ten_pow {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r) :
    r < 10 ^ factorialTrailingZeros m := by
  obtain ⟨hrle, _⟩ := bushuev_remainder_lt_factorial hw hn
  have hm1 : 1 ≤ m := by
    have := bushuev_parameter_ge_hundred_ten hw
    omega
  have hDle : digitLength (Nat.factorial m) ≤ m ^ 2 :=
    digitLength_factorial_le_sq hm1
  have hrle' : r ≤ (m ^ 2 + 1) * Nat.factorial 99 :=
    le_trans hrle (Nat.mul_le_mul_right _ (Nat.add_le_add_right hDle 1))
  have ht : m / 5 ≤ factorialTrailingZeros m := factorialTrailingZeros_ge_div_five m
  have ht200 : 200 ≤ m / 5 := by
    have := bushuev_parameter_ge_large hw
    have : 1000 ≤ m := by
      have : 1000 ≤ 2 * 10 ^ 200 := by decide
      omega
    omega
  have hmle : m ≤ 5 * (m / 5) + 4 := by omega
  have hsq : m ^ 2 + 1 ≤ 36 * (m / 5) ^ 2 := by
    let q := m / 5
    have hmq : m ^ 2 ≤ (5 * q + 4) ^ 2 := Nat.pow_le_pow_left hmle 2
    have hexp : (5 * q + 4) ^ 2 = 25 * q ^ 2 + 40 * q + 16 := by ring
    have hq : 200 ≤ q := ht200
    have h40 : 40 * q ≤ q ^ 2 := by
      have : 40 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
      simpa [pow_two, Nat.mul_comm] using this
    have h17 : 17 ≤ q ^ 2 := by
      have : 17 ≤ 200 ^ 2 := by decide
      have : 200 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
      omega
    have hlin : 40 * q + 17 ≤ 11 * q ^ 2 := by
      have : q ^ 2 + q ^ 2 ≤ 11 * q ^ 2 := by
        have : 2 * q ^ 2 ≤ 11 * q ^ 2 := Nat.mul_le_mul_right _ (by decide)
        omega
      omega
    have hbound : m ^ 2 + 1 ≤ 25 * q ^ 2 + 40 * q + 17 := by omega
    have htarget : 25 * q ^ 2 + 40 * q + 17 ≤ 36 * q ^ 2 := by omega
    exact le_trans hbound htarget
  have hC : (36 * Nat.factorial 99) * (m / 5) ^ 2 < 10 ^ (m / 5) := by
    refine const_mul_sq_lt_ten_pow (by decide) ht200 ?_
    decide
  have hprod : (m ^ 2 + 1) * Nat.factorial 99 ≤
      (36 * Nat.factorial 99) * (m / 5) ^ 2 := by
    calc
      (m ^ 2 + 1) * Nat.factorial 99
          ≤ (36 * (m / 5) ^ 2) * Nat.factorial 99 :=
        Nat.mul_le_mul_right _ hsq
      _ = (36 * Nat.factorial 99) * (m / 5) ^ 2 := by ring
  have : r < 10 ^ (m / 5) :=
    lt_of_le_of_lt (le_trans hrle' hprod) hC
  have hpow : 10 ^ (m / 5) ≤ 10 ^ factorialTrailingZeros m :=
    Nat.pow_le_pow_right (by decide) ht
  exact lt_of_lt_of_le this hpow

theorem bushuev_digitLength_eq {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r) :
    digitLength (Nat.factorial m + r) = digitLength (Nat.factorial m) :=
  digitLength_factorial_add (bushuev_remainder_lt_ten_pow hw hn)

theorem bushuev_two_mul_trailing_le_digitLength {m : ℕ}
    (hm : 2 * 10 ^ 200 ≤ m) :
    2 * factorialTrailingZeros m ≤ digitLength (Nat.factorial m) := by
  have hlen : 100 * m < digitLength (Nat.factorial m) := by
    simpa [digitLength_eq_digits_length] using factorial_length_lower hm
  have ht : 4 * factorialTrailingZeros m ≤ m := four_mul_factorialTrailingZeros_le m
  omega

theorem palindromic_bushuev_remainder_ne_zero {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r)
    (hpal : digitReversal n = n) :
    r ≠ 0 ∧ r % 10 ≠ 0 := by
  have hM : 5 ≤ m := by
    have := bushuev_parameter_ge_hundred_ten hw
    omega
  have hpal' : digitReversal (Nat.factorial m + r) = Nat.factorial m + r := by
    simpa [hn] using hpal
  exact palindromic_factorial_add_remainder_ne_zero hM hpal'

/-- A palindromic Bushuev witness forces a leading zero run in its parameter factorial. -/
theorem palindromic_bushuev_leading_zero_run {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r)
    (hpal : digitReversal n = n) :
    r ≤ digitLength n * Nat.factorial 99 ∧
      r < 10 ^ factorialTrailingZeros m ∧
      digitLength (Nat.factorial m + r) = digitLength (Nat.factorial m) ∧
      2 * factorialTrailingZeros m ≤ digitLength (Nat.factorial m) ∧
      ((decimalDigits (Nat.factorial m)).drop (digitLength r)).take
          (factorialTrailingZeros m - digitLength r) =
        List.replicate (factorialTrailingZeros m - digitLength r) 0 := by
  have hrD := bushuev_remainder_le_digitLength hw hn
  have hrpow := bushuev_remainder_lt_ten_pow hw hn
  have hlen := bushuev_digitLength_eq hw hn
  have hwin := bushuev_two_mul_trailing_le_digitLength (bushuev_parameter_ge_large hw)
  have hM : 5 ≤ m := by
    have := bushuev_parameter_ge_hundred_ten hw
    omega
  have hpal' : digitReversal (Nat.factorial m + r) = Nat.factorial m + r := by
    simpa [hn] using hpal
  have hrun := leading_zero_run_factorial_of_palindrome hM hrpow hpal' hwin
  exact ⟨hrD, hrpow, hlen, hwin, hrun⟩

/-- The same leading-zero conclusion when the parameter is itself a digit palindrome. -/
theorem palindromic_bushuev_leading_zero_run_of_parameter_palindrome
    {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r)
    (hpal : digitReversal n = n)
    (_hparam : digitReversal m = m) :
    ((decimalDigits (Nat.factorial m)).drop (digitLength r)).take
        (factorialTrailingZeros m - digitLength r) =
      List.replicate (factorialTrailingZeros m - digitLength r) 0 :=
  (palindromic_bushuev_leading_zero_run hw hn hpal).2.2.2.2

theorem palindromic_bushuev_decomposition {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r)
    (hpal : digitReversal n = n) :
    ∃ P,
      Nat.factorial m =
        digitReversal r *
            10 ^ (digitLength (Nat.factorial m) - digitLength r) +
          P * 10 ^ factorialTrailingZeros m ∧
        P < 10 ^ (digitLength (Nat.factorial m) - 2 * factorialTrailingZeros m) := by
  have hM : 5 ≤ m := by
    have := bushuev_parameter_ge_hundred_ten hw
    omega
  have hrpow := bushuev_remainder_lt_ten_pow hw hn
  have hwin := bushuev_two_mul_trailing_le_digitLength (bushuev_parameter_ge_large hw)
  have hpal' : digitReversal (Nat.factorial m + r) = Nat.factorial m + r := by
    simpa [hn] using hpal
  exact factorial_decomposition_of_palindrome hM hrpow hpal' hwin

/-- A zero run inside the leading trailing-zero window of `M!`. -/
def HasFactorialLeadingZeroRun (M i len : ℕ) : Prop :=
  i + len ≤ factorialTrailingZeros M ∧
    ((decimalDigits (Nat.factorial M)).drop i).take len = List.replicate len 0

/-- Every sufficiently large factorial has only sublinear zero runs in its leading
trailing-zero window. This hypothesis is not proved here. -/
def FactorialLeadingZeroRunSublinear : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      ∀ i len : ℕ, HasFactorialLeadingZeroRun M i len → (len : ℝ) ≤ c * M

/-- Palindromic members produced by a Bushuev witness. -/
def PalindromicBushuevMembers : Set ℕ :=
  { n | n ∈ BlockFactorion.BushuevMembers ∧ digitReversal n = n }

/-- Palindromic Bushuev members whose parameter is itself a digit palindrome. -/
def PalindromicBushuevMembersWithPalindromicParameter : Set ℕ :=
  { n | ∃ m tail, BlockFactorion.IsBushuevWitness m n tail ∧
      digitReversal n = n ∧ digitReversal m = m }

/-- Palindromic factorial shifts with a polynomial remainder bound. -/
def PalindromicFactorialShifts (k : ℕ) : Set ℕ :=
  { n | ∃ M r, n = Nat.factorial M + r ∧ r ≤ M ^ k ∧
      r < 10 ^ factorialTrailingZeros M ∧ digitReversal n = n }

theorem digitLength_le_of_le {a b : ℕ} (h : a ≤ b) : digitLength a ≤ digitLength b :=
  digitLength_mono h

theorem digitLength_pow_le_mul {M k : ℕ} (_hM : 1 ≤ M) :
    digitLength (M ^ k) ≤ k * digitLength M + 1 := by
  by_cases hk : k = 0
  · subst hk
    simp [digitLength, decimalDigits]
  · have hMlt : M < 10 ^ digitLength M := lt_pow_digitLength M
    have hpow : M ^ k < (10 ^ digitLength M) ^ k :=
      Nat.pow_lt_pow_left hMlt hk
    have hbase : (10 ^ digitLength M) ^ k = 10 ^ (digitLength M * k) :=
      (Nat.pow_mul 10 (digitLength M) k).symm
    have hlt : M ^ k < 10 ^ (digitLength M * k) := by simpa [hbase] using hpow
    have hlen : (Nat.digits 10 (M ^ k)).length ≤ digitLength M * k :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) (M ^ k)).mpr hlt
    have : digitLength (M ^ k) ≤ digitLength M * k := by
      simpa [digitLength_eq_digits_length] using hlen
    have : digitLength M * k = k * digitLength M := Nat.mul_comm _ _
    omega

theorem digitLength_le_div_forty_add {M : ℕ} (hM : 1000 ≤ M) :
    digitLength M ≤ M / 40 + 1 := by
  have hne : M ≠ 0 := by omega
  have hlen := digitLength_le_log_succ hne
  have hlog := forty_mul_log_le hM
  have : Nat.log 10 M ≤ M / 40 := by
    have : Nat.log 10 M * 40 ≤ M := by
      simpa [Nat.mul_comm] using hlog
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 40)).mpr this
  omega

theorem factorial_ge_half_pow {M : ℕ} (hM : 2 ≤ M) :
    (M / 2) ^ (M / 2) ≤ Nat.factorial M := by
  have hprod :
      (M / 2) ^ (M / 2) ≤
        ∏ i ∈ Finset.range (M / 2), (M - i) := by
    have hle : ∀ i ∈ Finset.range (M / 2), M / 2 ≤ M - i := by
      intro i hi
      have : i < M / 2 := Finset.mem_range.mp hi
      omega
    have := Finset.prod_le_prod (fun i _ => Nat.zero_le (M / 2)) hle
    simpa [Finset.prod_const, Finset.card_range] using this
  have hfac :
      ∏ i ∈ Finset.range (M / 2), (M - i) ≤ Nat.factorial M := by
    -- The product of the largest `M / 2` factors divides `M!` and is at most `M!`.
    have hmul : Nat.factorial (M - M / 2) * ∏ i ∈ Finset.range (M / 2), (M - i) =
        Nat.factorial M := by
      have := Nat.factorial_mul_descFactorial (n := M) (k := M / 2) (by omega)
      -- `descFactorial` is the falling product.
      have hdesc : M.descFactorial (M / 2) = ∏ i ∈ Finset.range (M / 2), (M - i) := by
        simp [Nat.descFactorial_eq_prod_range]
      rw [← hdesc]
      simpa [Nat.mul_comm] using this
    have hpos : 1 ≤ Nat.factorial (M - M / 2) := Nat.succ_le_of_lt (Nat.factorial_pos _)
    have : ∏ i ∈ Finset.range (M / 2), (M - i) ≤
        Nat.factorial (M - M / 2) * ∏ i ∈ Finset.range (M / 2), (M - i) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    omega
  exact le_trans hprod hfac

theorem two_mul_trailing_le_digitLength_of_twenty {M : ℕ} (hM : 20 ≤ M) :
    2 * factorialTrailingZeros M ≤ digitLength (Nat.factorial M) := by
  have hhalf : 10 ≤ M / 2 := by omega
  have hpow : 10 ^ (M / 2) ≤ (M / 2) ^ (M / 2) := Nat.pow_le_pow_left hhalf _
  have hge : 10 ^ (M / 2) ≤ Nat.factorial M :=
    le_trans hpow (factorial_ge_half_pow (by omega))
  have hlen : M / 2 < digitLength (Nat.factorial M) := by
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) (Nat.factorial M)).mpr hge
    simpa [digitLength_eq_digits_length] using this
  have ht : 4 * factorialTrailingZeros M ≤ M := four_mul_factorialTrailingZeros_le M
  omega

theorem digitLength_two_mul_factorial_ninety_nine_le :
    digitLength (2 * Nat.factorial 99) ≤ 10000 := by
  have hle : 2 * Nat.factorial 99 ≤ Nat.factorial 100 := by
    have h2 : 2 * Nat.factorial 99 ≤ 100 * Nat.factorial 99 :=
      Nat.mul_le_mul_right _ (by decide)
    have h100 : 100 * Nat.factorial 99 = Nat.factorial 100 :=
      (Nat.factorial_succ 99).symm
    exact le_trans h2 (le_of_eq h100)
  have hmono := digitLength_mono hle
  have hsq := digitLength_factorial_le_sq (M := 100) (by decide)
  exact le_trans hmono (le_trans hsq (by decide))

theorem digitLength_remainder_le_of_sq_bound {M r : ℕ} (hM : 1000 ≤ M)
    (hrle : r ≤ (M ^ 2 + 1) * Nat.factorial 99) :
    digitLength r ≤ 10000 + (2 * (M / 40 + 1) + 1) := by
  have hB : digitLength r ≤ digitLength ((M ^ 2 + 1) * Nat.factorial 99) :=
    digitLength_mono hrle
  have hsq : M ^ 2 + 1 ≤ 2 * M ^ 2 := by
    have : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hmulbound : (M ^ 2 + 1) * Nat.factorial 99 ≤ (2 * Nat.factorial 99) * M ^ 2 := by
    calc
      (M ^ 2 + 1) * Nat.factorial 99 ≤ (2 * M ^ 2) * Nat.factorial 99 :=
        Nat.mul_le_mul_right _ hsq
      _ = (2 * Nat.factorial 99) * M ^ 2 := by ring
  have hDmul : digitLength ((M ^ 2 + 1) * Nat.factorial 99) ≤
      digitLength ((2 * Nat.factorial 99) * M ^ 2) := digitLength_mono hmulbound
  have hsplit : digitLength ((2 * Nat.factorial 99) * M ^ 2) ≤
      digitLength (2 * Nat.factorial 99) + digitLength (M ^ 2) :=
    digitLength_mul_le (by decide) (pow_ne_zero 2 (by omega))
  have hsqD : digitLength (M ^ 2) ≤ 2 * digitLength M + 1 :=
    digitLength_pow_le_mul (M := M) (k := 2) (by omega)
  have hDM : digitLength M ≤ M / 40 + 1 := digitLength_le_div_forty_add hM
  have hconst := digitLength_two_mul_factorial_ninety_nine_le
  omega

theorem sixteen_mul_div_five_ge {M : ℕ} (hM : 60 ≤ M) : 3 * M ≤ 16 * (M / 5) := by
  have hdiv : M ≤ 5 * (M / 5) + 4 := by omega
  have : 3 * M ≤ 15 * (M / 5) + 12 := by omega
  have : 12 ≤ M / 5 := by omega
  omega

theorem leading_zero_run_length_large {M r : ℕ}
    (hM : 200000 ≤ M)
    (hrle : r ≤ (M ^ 2 + 1) * Nat.factorial 99) :
    M + 1 ≤ 16 * (factorialTrailingZeros M - digitLength r) ∨
      factorialTrailingZeros M < digitLength r := by
  have ht : M / 5 ≤ factorialTrailingZeros M := factorialTrailingZeros_ge_div_five M
  by_cases hlt : factorialTrailingZeros M < digitLength r
  · exact Or.inr hlt
  · have hℓ := digitLength_remainder_le_of_sq_bound (by omega) hrle
    have hsmall : 16 * digitLength r + 1 ≤ 2 * M := by
      have hbound : digitLength r ≤ 10000 + (2 * (M / 40 + 1) + 1) := hℓ
      have hmul : 16 * digitLength r ≤ 16 * (10000 + (2 * (M / 40 + 1) + 1)) :=
        Nat.mul_le_mul_left _ hbound
      have hdiv : M / 40 * 40 ≤ M := Nat.div_mul_le_self M 40
      have : 16 * (10000 + (2 * (M / 40 + 1) + 1)) + 1 ≤ 2 * M := by omega
      omega
    have hgap : M + 1 ≤ 16 * (M / 5 - digitLength r) := by
      have h16 := sixteen_mul_div_five_ge (M := M) (by omega)
      have hleℓ : digitLength r ≤ M / 5 := by omega
      have hsub : 16 * (M / 5 - digitLength r) =
          16 * (M / 5) - 16 * digitLength r := by
        rw [Nat.mul_sub_left_distrib]
      omega
    have hmono : M / 5 - digitLength r ≤ factorialTrailingZeros M - digitLength r :=
      Nat.sub_le_sub_right ht _
    exact Or.inl (le_trans hgap (Nat.mul_le_mul_left _ hmono))

theorem leading_zero_run_length_of_short_remainder {M r : ℕ}
    (hM : 200000 ≤ M)
    (hℓ : digitLength r ≤ M / 40)
    (hrpow : r < 10 ^ factorialTrailingZeros M) :
    M + 1 ≤ 16 * (factorialTrailingZeros M - digitLength r) := by
  have ht : M / 5 ≤ factorialTrailingZeros M := factorialTrailingZeros_ge_div_five M
  have hℓt : digitLength r ≤ factorialTrailingZeros M := digitLength_le_of_lt_pow hrpow
  have hsmall : 16 * digitLength r + 1 ≤ 2 * M := by
    have : 16 * digitLength r ≤ 16 * (M / 40) := Nat.mul_le_mul_left _ hℓ
    have h16 : 16 * (M / 40) ≤ M := by
      have hmul : 40 * (M / 40) ≤ M := Nat.mul_div_le M 40
      have hprod : 40 * (16 * (M / 40)) ≤ 16 * M := by
        calc
          40 * (16 * (M / 40)) = 16 * (40 * (M / 40)) := by ring
          _ ≤ 16 * M := Nat.mul_le_mul_left _ hmul
      have hdiv : 16 * (M / 40) ≤ (16 * M) / 40 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 40)).mpr
          (by simpa [Nat.mul_comm] using hprod)
      have hle : (16 * M) / 40 ≤ M :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right M (by decide : 16 ≤ 40))
      exact le_trans hdiv hle
    omega
  have h16 := sixteen_mul_div_five_ge (M := M) (by omega)
  have hgap : M + 1 ≤ 16 * (M / 5 - digitLength r) := by
    have hsub : 16 * (M / 5 - digitLength r) =
        16 * (M / 5) - 16 * digitLength r := by
      rw [Nat.mul_sub_left_distrib]
    omega
  have hmono : M / 5 - digitLength r ≤ factorialTrailingZeros M - digitLength r :=
    Nat.sub_le_sub_right ht _
  exact le_trans hgap (Nat.mul_le_mul_left _ hmono)

theorem zero_run_contradicts_sublinear
    (h : FactorialLeadingZeroRunSublinear) :
    ∃ M0 : ℕ, ∀ M : ℕ, M0 ≤ M →
      ∀ i len : ℕ, HasFactorialLeadingZeroRun M i len →
        16 * len ≤ M ∨ M = 0 := by
  obtain ⟨M0, hM0⟩ := h (1 / 16) (by norm_num)
  refine ⟨M0, ?_⟩
  intro M hM i len hrun
  by_cases hM0' : M = 0
  · exact Or.inr hM0'
  · have hle := hM0 M hM i len hrun
    have : (16 : ℝ) * len ≤ M := by
      have : (len : ℝ) ≤ (1 / 16) * M := hle
      nlinarith
    exact Or.inl (by exact_mod_cast this)

theorem sq_le_ten_pow_pred {L : ℕ} (hL : 9 ≤ L) : L ^ 2 ≤ 10 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have hsq : (L + 1) ^ 2 ≤ 10 * L ^ 2 := by
      have hle : L + 1 ≤ 2 * L := by omega
      have hpow : (L + 1) ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left hle 2
      have hexp : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
      have : 4 * L ^ 2 ≤ 10 * L ^ 2 := Nat.mul_le_mul_right _ (by decide)
      omega
    have hmul : 10 * L ^ 2 ≤ 10 * 10 ^ (L - 1) := Nat.mul_le_mul_left _ ih
    have hpow : 10 * 10 ^ (L - 1) = 10 ^ L := by
      have : L - 1 + 1 = L := by omega
      calc
        10 * 10 ^ (L - 1) = 10 ^ (L - 1) * 10 := Nat.mul_comm _ _
        _ = 10 ^ (L - 1 + 1) := (Nat.pow_succ _ _).symm
        _ = 10 ^ L := by rw [this]
    have hpred : L + 1 - 1 = L := by omega
    rw [hpred]
    exact le_trans hsq (le_trans hmul (le_of_eq hpow))

theorem digitLength_sq_le {M : ℕ} (hM : 10 ^ 8 ≤ M) :
    digitLength M * digitLength M ≤ M := by
  have hne : M ≠ 0 := by omega
  have hlen : digitLength M = Nat.log 10 M + 1 := digitLength_eq_log_add_one hne
  have hlog : 8 ≤ Nat.log 10 M :=
    Nat.le_log_of_pow_le (by decide) hM
  have hL : 9 ≤ digitLength M := by omega
  have hpow : 10 ^ (digitLength M - 1) ≤ M := by
    have : digitLength M - 1 = Nat.log 10 M := by omega
    rw [this]
    exact Nat.pow_log_le_self 10 hne
  have hsq := sq_le_ten_pow_pred hL
  have : digitLength M ^ 2 ≤ M := le_trans hsq hpow
  simpa [pow_two] using this

theorem exists_large_bound_for_poly (k : ℕ) :
    ∃ M1 : ℕ, ∀ M : ℕ, M1 ≤ M →
      digitLength (M ^ k) ≤ M / 40 ∧
        20 ≤ M ∧ 200000 ≤ M := by
  refine ⟨max (10 ^ 8) (max 200000 (40 * (40 * (k + 1) * (k + 1) + (k + 2)))), ?_⟩
  intro M hM
  have hM8 : 10 ^ 8 ≤ M := le_trans (le_max_left _ _) hM
  have hMbig : 200000 ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
  have hM20 : 20 ≤ M := by omega
  have hpow : digitLength (M ^ k) ≤ k * digitLength M + 1 :=
    digitLength_pow_le_mul (by omega)
  have hsq := digitLength_sq_le hM8
  have hsmall : k * digitLength M + 1 ≤ M / 40 := by
    by_cases hL : 40 * (k + 1) ≤ digitLength M
    · have hmul : 40 * (k * digitLength M + 1) ≤ M := by
        have hstep : k * digitLength M + 1 ≤ (k + 1) * digitLength M := by
          have hpos : 1 ≤ digitLength M :=
            digitLength_pos_of_ne_zero (by omega)
          have hadd : (k + 1) * digitLength M =
              k * digitLength M + digitLength M := by
            ring
          omega
        have hle : 40 * (k * digitLength M + 1) ≤
            40 * (k + 1) * digitLength M := by
          calc
            40 * (k * digitLength M + 1)
                ≤ 40 * ((k + 1) * digitLength M) :=
              Nat.mul_le_mul_left _ hstep
            _ = 40 * (k + 1) * digitLength M := by ring
        have hprod : 40 * (k + 1) * digitLength M ≤
            digitLength M * digitLength M :=
          Nat.mul_le_mul_right _ hL
        exact le_trans hle (le_trans hprod hsq)
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 40)).mpr
        (by simpa [Nat.mul_comm] using hmul)
    · have hLlt : digitLength M < 40 * (k + 1) := Nat.lt_of_not_ge hL
      have hbound : k * digitLength M + 1 ≤ 40 * (k + 1) * (k + 1) + (k + 2) := by
        have : k * digitLength M ≤ k * (40 * (k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt hLlt)
        have : k * (40 * (k + 1)) ≤ 40 * (k + 1) * (k + 1) := by
          have : k ≤ k + 1 := Nat.le_succ _
          calc
            k * (40 * (k + 1)) = 40 * k * (k + 1) := by ring
            _ ≤ 40 * (k + 1) * (k + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
        omega
      have hcut : 40 * (40 * (k + 1) * (k + 1) + (k + 2)) ≤ M :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
      have : 40 * (k * digitLength M + 1) ≤ M := by
        have : 40 * (k * digitLength M + 1) ≤
            40 * (40 * (k + 1) * (k + 1) + (k + 2)) :=
          Nat.mul_le_mul_left _ (by omega)
        exact le_trans this hcut
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 40)).mpr
        (by simpa [Nat.mul_comm] using this)
  exact ⟨le_trans hpow hsmall, hM20, hMbig⟩

theorem finite_palindromic_factorial_shifts_below (k M0 : ℕ) :
    { n | ∃ M r, M < M0 ∧ n = Nat.factorial M + r ∧ r ≤ M ^ k ∧
        digitReversal n = n }.Finite := by
  let B := ∑ M ∈ Finset.range M0, (Nat.factorial M + M ^ k)
  refine Set.Finite.subset (Set.finite_le_nat B) ?_
  intro n hn
  obtain ⟨M, r, hM, rfl, hr, _⟩ := hn
  have hle : Nat.factorial M + r ≤ Nat.factorial M + M ^ k := Nat.add_le_add_left hr _
  have hmem : M ∈ Finset.range M0 := Finset.mem_range.mpr hM
  have hsum : Nat.factorial M + M ^ k ≤ B :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (Nat.factorial i + i ^ k)) hmem
  exact le_trans hle hsum

theorem palindromic_factorial_shifts_finite_of_sublinear
    (h : FactorialLeadingZeroRunSublinear) (k : ℕ) :
    (PalindromicFactorialShifts k).Finite := by
  obtain ⟨Mrun, hrun⟩ := zero_run_contradicts_sublinear h
  obtain ⟨Mpoly, hpoly⟩ := exists_large_bound_for_poly k
  let M0 := max Mrun (max Mpoly 200000)
  have hsmall := finite_palindromic_factorial_shifts_below k M0
  have hlarge :
      { n | ∃ M r, M0 ≤ M ∧ n = Nat.factorial M + r ∧ r ≤ M ^ k ∧
          r < 10 ^ factorialTrailingZeros M ∧ digitReversal n = n }.Finite := by
    refine Set.finite_empty.subset ?_
    intro n hn
    obtain ⟨M, r, hM, rfl, hr, hrpow, hpal⟩ := hn
    have hMrun : Mrun ≤ M := le_trans (le_max_left _ _) hM
    have hMpoly : Mpoly ≤ M :=
      le_trans (le_max_left Mpoly 200000) (le_trans (le_max_right Mrun _) hM)
    obtain ⟨hshort, hM20, hMbig⟩ := hpoly M hMpoly
    have hM5' : 5 ≤ M := by omega
    have hwin := two_mul_trailing_le_digitLength_of_twenty hM20
    have hrunEq := leading_zero_run_factorial_of_palindrome hM5' hrpow hpal hwin
    let len := factorialTrailingZeros M - digitLength r
    have hlead : HasFactorialLeadingZeroRun M (digitLength r) len := by
      refine ⟨?_, hrunEq⟩
      have : digitLength r ≤ factorialTrailingZeros M := digitLength_le_of_lt_pow hrpow
      omega
    have hcontr := hrun M hMrun (digitLength r) len hlead
    have hℓ : digitLength r ≤ digitLength (M ^ k) := digitLength_mono hr
    have hℓsmall : digitLength r ≤ M / 40 := le_trans hℓ hshort
    have hlong := leading_zero_run_length_of_short_remainder hMbig hℓsmall hrpow
    cases hcontr with
    | inr hzero => omega
    | inl hle16 =>
      have : M + 1 ≤ 16 * len := hlong
      omega
  have hsub :
      PalindromicFactorialShifts k ⊆
        { n | ∃ M r, M < M0 ∧ n = Nat.factorial M + r ∧ r ≤ M ^ k ∧
            digitReversal n = n } ∪
        { n | ∃ M r, M0 ≤ M ∧ n = Nat.factorial M + r ∧ r ≤ M ^ k ∧
            r < 10 ^ factorialTrailingZeros M ∧ digitReversal n = n } := by
    intro n hn
    obtain ⟨M, r, rfl, hr, hrpow, hpal⟩ := hn
    by_cases hlt : M < M0
    · exact Or.inl ⟨M, r, hlt, rfl, hr, hpal⟩
    · exact Or.inr ⟨M, r, Nat.le_of_not_gt hlt, rfl, hr, hrpow, hpal⟩
  exact Set.Finite.subset (hsmall.union hlarge) hsub

theorem bushuev_member_le_of_parameter {m n r : ℕ} {tail : List (List ℕ)}
    (hw : BlockFactorion.IsBushuevWitness m n tail)
    (hn : n = Nat.factorial m + r) :
    n ≤ Nat.factorial m + (m ^ 2 + 1) * Nat.factorial 99 := by
  obtain ⟨hrle, _⟩ := bushuev_remainder_lt_factorial hw hn
  have hm1 : 1 ≤ m := by
    have := bushuev_parameter_ge_hundred_ten hw
    omega
  have hDle : digitLength (Nat.factorial m) ≤ m ^ 2 :=
    digitLength_factorial_le_sq hm1
  have : r ≤ (m ^ 2 + 1) * Nat.factorial 99 :=
    le_trans hrle (Nat.mul_le_mul_right _ (Nat.add_le_add_right hDle 1))
  omega

theorem finite_palindromic_bushuev_below (M0 : ℕ) :
    { n | ∃ m tail r, m < M0 ∧ BlockFactorion.IsBushuevWitness m n tail ∧
        n = Nat.factorial m + r ∧ digitReversal n = n }.Finite := by
  let B := ∑ m ∈ Finset.range M0,
    (Nat.factorial m + (m ^ 2 + 1) * Nat.factorial 99)
  refine Set.Finite.subset (Set.finite_le_nat B) ?_
  intro n hn
  obtain ⟨m, tail, r, hm, hw, hnEq, _⟩ := hn
  have hbound : n ≤ Nat.factorial m + (m ^ 2 + 1) * Nat.factorial 99 :=
    bushuev_member_le_of_parameter hw hnEq
  have hmem : m ∈ Finset.range M0 := Finset.mem_range.mpr hm
  have hsum :
      Nat.factorial m + (m ^ 2 + 1) * Nat.factorial 99 ≤ B :=
    Finset.single_le_sum
      (f := fun i => Nat.factorial i + (i ^ 2 + 1) * Nat.factorial 99)
      (fun i _ => Nat.zero_le _) hmem
  have : n ≤ B := le_trans hbound hsum
  exact this

theorem palindromic_bushuev_members_finite_of_sublinear
    (h : FactorialLeadingZeroRunSublinear) :
    PalindromicBushuevMembers.Finite := by
  obtain ⟨Mrun, hrun⟩ := zero_run_contradicts_sublinear h
  let M0 := max Mrun 200000
  have hsmall := finite_palindromic_bushuev_below M0
  have hlarge :
      { n | ∃ m tail r, M0 ≤ m ∧ BlockFactorion.IsBushuevWitness m n tail ∧
          n = Nat.factorial m + r ∧ digitReversal n = n }.Finite := by
    refine Set.finite_empty.subset ?_
    intro n hn
    obtain ⟨m, tail, r, hm, hw, hnEq, hpal⟩ := hn
    have hMrun : Mrun ≤ m := le_trans (le_max_left _ _) hm
    have hMbig : 200000 ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨hrle, _⟩ := bushuev_remainder_lt_factorial hw hnEq
    have hm1 : 1 ≤ m := by omega
    have hrbound : r ≤ (m ^ 2 + 1) * Nat.factorial 99 := by
      have hDle : digitLength (Nat.factorial m) ≤ m ^ 2 :=
        digitLength_factorial_le_sq hm1
      exact le_trans hrle (Nat.mul_le_mul_right _ (Nat.add_le_add_right hDle 1))
    have happ := palindromic_bushuev_leading_zero_run hw hnEq hpal
    have hrpow := happ.2.1
    let len := factorialTrailingZeros m - digitLength r
    have hlead : HasFactorialLeadingZeroRun m (digitLength r) len := by
      refine ⟨?_, happ.2.2.2.2⟩
      have : digitLength r ≤ factorialTrailingZeros m := digitLength_le_of_lt_pow hrpow
      omega
    have hcontr := hrun m hMrun (digitLength r) len hlead
    have hgap := leading_zero_run_length_large hMbig hrbound
    cases hgap with
    | inr hlt =>
      have : digitLength r ≤ factorialTrailingZeros m := digitLength_le_of_lt_pow hrpow
      omega
    | inl hlargeLen =>
      cases hcontr with
      | inr hz => omega
      | inl hle16 =>
        have : m + 1 ≤ 16 * len := hlargeLen
        omega
  have hsub :
      PalindromicBushuevMembers ⊆
        { n | ∃ m tail r, m < M0 ∧ BlockFactorion.IsBushuevWitness m n tail ∧
            n = Nat.factorial m + r ∧ digitReversal n = n } ∪
        { n | ∃ m tail r, M0 ≤ m ∧ BlockFactorion.IsBushuevWitness m n tail ∧
            n = Nat.factorial m + r ∧ digitReversal n = n } := by
    intro n hn
    obtain ⟨hmem, hpal⟩ := hn
    obtain ⟨m, tail, hw⟩ := hmem
    obtain ⟨r, hnEq⟩ := hw.2.2.2.2
    by_cases hlt : m < M0
    · exact Or.inl ⟨m, tail, r, hlt, hw, hnEq, hpal⟩
    · exact Or.inr ⟨m, tail, r, Nat.le_of_not_gt hlt, hw, hnEq, hpal⟩
  exact Set.Finite.subset (hsmall.union hlarge) hsub

theorem palindromic_bushuev_palindromic_parameter_finite_of_sublinear
    (h : FactorialLeadingZeroRunSublinear) :
    PalindromicBushuevMembersWithPalindromicParameter.Finite := by
  refine Set.Finite.subset (palindromic_bushuev_members_finite_of_sublinear h) ?_
  intro n hn
  obtain ⟨m, tail, hw, hpal, _⟩ := hn
  exact ⟨⟨m, tail, hw⟩, hpal⟩

end A182478
