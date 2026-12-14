import Project.Workspace.Common.Membership
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Digit length

Decimal length and the digit-length comparisons used by several classes.
-/

namespace A182478

/-- Decimal length of `n`. -/
def digitLength (n : ℕ) : ℕ :=
  (decimalDigits n).length

theorem digitLength_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) : 0 < digitLength n := by
  have hne : Nat.digits 10 n ≠ [] := by
    intro h
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp h)
  simpa [digitLength, decimalDigits, List.length_reverse] using
    (List.length_pos_iff.mpr hne)

/-- If `n > 0`, then `10^(D-1) ≤ n`, where `D` is the decimal length of `n`. -/
theorem pow_digitLength_le {n : ℕ} (hn : n ≠ 0) :
    10 ^ (digitLength n - 1) ≤ n := by
  have hD : 0 < digitLength n := digitLength_pos_of_ne_zero hn
  have hlt : digitLength n - 1 < (Nat.digits 10 n).length := by
    have hlen : digitLength n = (Nat.digits 10 n).length := by
      simp [digitLength, decimalDigits]
    rw [← hlen]
    exact Nat.sub_lt hD (by decide)
  exact (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mp hlt

theorem lt_pow_digitLength (n : ℕ) : n < 10 ^ digitLength n := by
  simpa [digitLength, decimalDigits, List.length_reverse] using
    Nat.lt_base_pow_length_digits (b := 10) (m := n) (by decide)

theorem lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih : n + 1 < 2 ^ (n + 1) := lt_two_pow (n + 1)
    have hle : n + 2 ≤ 2 * (n + 1) := by omega
    have hlt : 2 * (n + 1) < 2 * 2 ^ (n + 1) :=
      Nat.mul_lt_mul_of_pos_left ih (by decide)
    have hpow : 2 * 2 ^ (n + 1) = 2 ^ (n + 2) := by
      calc
        2 * 2 ^ (n + 1) = 2 ^ (n + 1) * 2 := Nat.mul_comm _ _
        _ = 2 ^ (n + 1 + 1) := (Nat.pow_succ _ _).symm
        _ = 2 ^ (n + 2) := rfl
    exact lt_of_le_of_lt hle (hpow ▸ hlt)

theorem digitLength_eq_digits_length (n : ℕ) :
    digitLength n = (Nat.digits 10 n).length := by
  simp [digitLength, decimalDigits]

theorem digitLength_mono {a b : ℕ} (h : a ≤ b) : digitLength a ≤ digitLength b := by
  simpa [digitLength_eq_digits_length] using Nat.le_length_digits_le 10 a b h

theorem ofDigits_decimalDigits (n : ℕ) :
    Nat.ofDigits 10 (decimalDigits n).reverse = n := by
  simp [decimalDigits, Nat.ofDigits_digits]

theorem first_digit_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ d ds, decimalDigits n = d :: ds ∧ d ≠ 0 := by
  have hdigits : Nat.digits 10 n ≠ [] := by
    intro h
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp h)
  have hlast : (Nat.digits 10 n).getLast hdigits ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 hn
  have hrev : decimalDigits n ≠ [] := by
    simpa [decimalDigits] using hdigits
  refine ⟨(decimalDigits n).head hrev, (decimalDigits n).tail, ?_, ?_⟩
  · exact (List.cons_head_tail hrev).symm
  · have hhead : (decimalDigits n).head hrev = (Nat.digits 10 n).getLast hdigits := by
      simp [decimalDigits, List.head_reverse]
    simpa [hhead] using hlast

theorem lt_ten_pow_self {M : ℕ} (_hM : 1 ≤ M) : M < 10 ^ M :=
  lt_of_lt_of_le (lt_two_pow M) (Nat.pow_le_pow_left (by decide) M)

theorem digitLength_le_self {M : ℕ} (hM : 1 ≤ M) : digitLength M ≤ M := by
  have hlt : M < 10 ^ M := lt_ten_pow_self hM
  have : (Nat.digits 10 M).length ≤ M :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) M).mpr hlt
  simpa [digitLength_eq_digits_length] using this

theorem digitLength_pow_self_le_sq {M : ℕ} (hM : 1 ≤ M) :
    digitLength (M ^ M) ≤ M * digitLength M := by
  have hMlt : M < 10 ^ digitLength M := lt_pow_digitLength M
  have hpow : M ^ M < (10 ^ digitLength M) ^ M :=
    Nat.pow_lt_pow_left hMlt (Nat.ne_of_gt hM)
  have hbase : (10 ^ digitLength M) ^ M = 10 ^ (digitLength M * M) :=
    (Nat.pow_mul 10 (digitLength M) M).symm
  have hlt : M ^ M < 10 ^ (digitLength M * M) := by
    simpa [hbase] using hpow
  have : (Nat.digits 10 (M ^ M)).length ≤ digitLength M * M :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) (M ^ M)).mpr hlt
  simpa [digitLength_eq_digits_length, Nat.mul_comm] using this

theorem digitLength_factorial_le_sq {M : ℕ} (hM : 1 ≤ M) :
    digitLength (Nat.factorial M) ≤ M ^ 2 := by
  have hle : Nat.factorial M ≤ M ^ M := Nat.factorial_le_pow M
  have hmono := digitLength_mono hle
  have hpow := digitLength_pow_self_le_sq hM
  have hL := digitLength_le_self hM
  have : digitLength (M ^ M) ≤ M * M :=
    le_trans hpow (Nat.mul_le_mul_left M hL)
  exact le_trans hmono (by simpa [pow_two] using this)

theorem digitLength_ten_pow (k : ℕ) : digitLength (10 ^ k) = k + 1 := by
  have hle : digitLength (10 ^ k) ≤ k + 1 := by
    have hlt : 10 ^ k < 10 ^ (k + 1) :=
      Nat.pow_lt_pow_of_lt (by decide : 1 < 10) (Nat.lt_succ_self k)
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) (10 ^ k)).mpr hlt
    simpa [digitLength_eq_digits_length] using this
  have hgt : k < digitLength (10 ^ k) := by
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) (10 ^ k)).mpr (le_rfl : 10 ^ k ≤ 10 ^ k)
    simpa [digitLength_eq_digits_length] using this
  omega

theorem digitLength_succ_le (n : ℕ) : digitLength (n + 1) ≤ digitLength n + 1 := by
  by_cases h : n + 1 < 10 ^ digitLength n
  · have : (Nat.digits 10 (n + 1)).length ≤ digitLength n :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) (n + 1)).mpr h
    exact le_trans (by simpa [digitLength_eq_digits_length] using this) (Nat.le_add_right _ _)
  · have hge : 10 ^ digitLength n ≤ n + 1 := Nat.le_of_not_gt h
    have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
    have heq : n + 1 = 10 ^ digitLength n := by
      have : n + 1 ≤ 10 ^ digitLength n := Nat.succ_le_of_lt hnlt
      exact le_antisymm this hge
    have hlen : digitLength (10 ^ digitLength n) = digitLength n + 1 :=
      digitLength_ten_pow (digitLength n)
    simp [heq, hlen]

theorem digitLength_of_le_succ_factorial {D M : ℕ} (hD : D ≤ Nat.factorial M + 1) :
    digitLength D ≤ digitLength (Nat.factorial M) + 1 := by
  have hmono : digitLength D ≤ digitLength (Nat.factorial M + 1) := digitLength_mono hD
  exact le_trans hmono (digitLength_succ_le (Nat.factorial M))

theorem digitLength_mul_le {a b : ℕ} (_ha : a ≠ 0) (_hb : b ≠ 0) :
    digitLength (a * b) ≤ digitLength a + digitLength b := by
  have ha' : a < 10 ^ digitLength a := lt_pow_digitLength a
  have hb' : b < 10 ^ digitLength b := lt_pow_digitLength b
  have hmul : a * b < 10 ^ digitLength a * 10 ^ digitLength b :=
    Nat.mul_lt_mul_of_lt_of_le ha' (Nat.le_of_lt hb') (Nat.pow_pos (by decide))
  have hpow : 10 ^ digitLength a * 10 ^ digitLength b =
      10 ^ (digitLength a + digitLength b) := (Nat.pow_add _ _ _).symm
  have hlt : a * b < 10 ^ (digitLength a + digitLength b) := by
    simpa [hpow] using hmul
  have : (Nat.digits 10 (a * b)).length ≤ digitLength a + digitLength b :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) (a * b)).mpr hlt
  simpa [digitLength_eq_digits_length] using this

end A182478
