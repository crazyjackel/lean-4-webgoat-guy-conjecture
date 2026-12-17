import Project.Workspace.Radix.SignedFactorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Positive integer radices

For a base at least `3`, merging and splitting a pair give different factorial
costs. The interval cover then produces, for every large parameter, a factorial
solution whose final block is that parameter. Choosing the correction in a
prescribed congruence class places the solution in a prescribed residue class.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace RadixFactorion

/-- A power of the base divides a factorial once the exponent is small relative
to the factorial argument. -/
theorem pow_dvd_factorial_of_sq_mul_le {b z M : ℕ} (hb : 2 ≤ b)
    (hz : b * b * z ≤ M) : b ^ z ∣ Nat.factorial M := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hb0 : b ≠ 0 := by omega
  have hpow0 : b ^ z ≠ 0 := pow_ne_zero _ hb0
  have hfac0 : Nat.factorial M ≠ 0 := Nat.factorial_ne_zero _
  rw [← Nat.factorization_le_iff_dvd hpow0 hfac0]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  by_cases hpz : b.factorization p = 0
  · simp [hpz]
  have hp : p.Prime := by
    by_contra hnp
    exact hpz (Nat.factorization_eq_zero_of_not_prime _ hnp)
  have hpdvd : p ∣ b := by
    by_contra hnd
    exact hpz (Nat.factorization_eq_zero_of_not_dvd hnd)
  have hple : p ≤ b := Nat.le_of_dvd (by omega) hpdvd
  have hvle : b.factorization p ≤ b := by
    have hpv : p ^ b.factorization p ≤ b :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd b p)
    have hvp : b.factorization p ≤ p ^ b.factorization p :=
      Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)
    exact hvp.trans hpv
  have hbM : b ≤ M := by
    have : b ≤ b * b * z := by
      have : 1 ≤ b * z := by
        have : 1 ≤ z := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hz0)
        exact Nat.mul_le_mul (by omega) this |>.trans' (by omega)
      have := Nat.mul_le_mul_left b this
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
    exact this.trans hz
  have hpM : p ≤ M := hple.trans hbM
  have hlog : 1 ≤ Nat.log p M :=
    Nat.succ_le_of_lt (Nat.log_pos hp.one_lt hpM)
  have hsum := Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p M))
  have hmem : 1 ∈ Finset.Ico 1 (Nat.log p M + 1) :=
    Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_le_succ hlog⟩
  have hterm : M / p ≤ (Nat.factorial M).factorization p := by
    rw [hsum]
    have hle : M / p ^ 1 ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p M + 1), M / p ^ i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (M / p ^ i)) hmem
    have hterm1 : M / p ^ 1 = M / p := by simp
    simpa [hterm1] using hle
  have hdiv : M / b ≤ M / p := Nat.div_le_div_left hple hp.pos
  have hneed : z * b.factorization p ≤ M / b := by
    have hmul : z * b.factorization p * b ≤ M := by
      have : z * b.factorization p * b ≤ z * b * b := by
        have := Nat.mul_le_mul_left (z * b) hvle
        -- z * v * b ≤ z * b * b
        calc
          z * b.factorization p * b = z * b * b.factorization p := by ring
          _ ≤ z * b * b := Nat.mul_le_mul_left _ hvle
      have heq : z * b * b = b * b * z := by ring
      exact this.trans (heq.trans_le hz)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hmul
  exact hneed.trans (hdiv.trans hterm)

theorem base_pow_ge_linear {C : ℕ} :
    C * (2 * C + 3) ≤ 2 ^ (2 * C + 2) := by
  induction C with
  | zero => simp
  | succ C ih =>
    cases C with
    | zero => decide
    | succ C =>
      have hC : 1 ≤ C + 1 := by omega
      have hstep : (C + 2) * (2 * (C + 2) + 3) ≤ 4 * ((C + 1) * (2 * (C + 1) + 3)) := by
        nlinarith
      have hpow : 2 ^ (2 * (C + 2) + 2) = 4 * 2 ^ (2 * (C + 1) + 2) := by
        have : 2 * (C + 2) + 2 = (2 * (C + 1) + 2) + 2 := by omega
        rw [this, pow_add]
        ring
      calc
        (C + 2) * (2 * (C + 2) + 3)
            ≤ 4 * ((C + 1) * (2 * (C + 1) + 3)) := hstep
        _ ≤ 4 * 2 ^ (2 * (C + 1) + 2) := Nat.mul_le_mul_left _ ih
        _ = 2 ^ (2 * (C + 2) + 2) := hpow.symm

theorem linear_le_two_pow {C d : ℕ} (hd : 2 * C + 3 ≤ d) :
    C * d ≤ 2 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    have : (2 * C + 3) - 1 = 2 * C + 2 := by omega
    simpa [this] using base_pow_ge_linear (C := C)
  | succ d hd ih =>
    have hmul : C * (d + 1) ≤ 2 * (C * d) := by
      have : d + 1 ≤ 2 * d := by omega
      calc
        C * (d + 1) ≤ C * (2 * d) := Nat.mul_le_mul_left _ this
        _ = 2 * (C * d) := by ring
    have : 2 * (C * d) ≤ 2 * 2 ^ (d - 1) := Nat.mul_le_mul_left _ ih
    have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
      have : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
      rw [← pow_succ', this]
    have : C * (d + 1) ≤ 2 ^ d := hmul.trans (this.trans_eq hpow)
    simpa using this

/-- A fixed multiple of the digit length is bounded by the number itself, once
the number is large enough. -/
theorem digit_length_mul_le {b C M : ℕ} (hb : 2 ≤ b)
    (hM : max (b ^ (2 * C + 2)) (C * (2 * C + 2)) ≤ M) :
    C * (Nat.digits b M).length ≤ M := by
  let d := (Nat.digits b M).length
  have hMpos : 1 ≤ M := by
    have : 1 ≤ b ^ (2 * C + 2) := Nat.succ_le_of_lt (pow_pos (by omega) _)
    exact this.trans ((le_max_left _ _).trans hM)
  have hdpos : 1 ≤ d := by
    have : 0 < d := by
      have : M ≠ 0 := by omega
      exact List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr this)
    omega
  by_cases hd : d ≤ 2 * C + 2
  · have : C * d ≤ C * (2 * C + 2) := Nat.mul_le_mul_left _ hd
    exact this.trans ((le_max_right _ _).trans hM)
  · have hdge : 2 * C + 3 ≤ d := by omega
    have hpow : b ^ (d - 1) ≤ M := by
      have : d - 1 < d := by omega
      exact (Nat.lt_digits_length_iff (by omega : 1 < b) M).mp this
    have hlin : C * d ≤ 2 ^ (d - 1) := linear_le_two_pow hdge
    have hbase : 2 ^ (d - 1) ≤ b ^ (d - 1) := Nat.pow_le_pow_left hb _
    exact hlin.trans (hbase.trans hpow)

theorem factorial_length_upper_base {b M : ℕ} (hb : 2 ≤ b) (hM : M ≠ 0) :
    (Nat.digits b (Nat.factorial M)).length ≤ (Nat.digits b M).length * M := by
  apply (Nat.digits_length_le_iff (by omega : 1 < b) _).mpr
  have hle : Nat.factorial M ≤ M ^ M := Nat.factorial_le_pow M
  have hlt : M < b ^ (Nat.digits b M).length :=
    Nat.lt_base_pow_length_digits (by omega)
  have hpowEq : (b ^ (Nat.digits b M).length) ^ M =
      b ^ ((Nat.digits b M).length * M) := by
    rw [← pow_mul]
  by_cases hM2 : 2 ≤ M
  · have hpow : M ^ M ≤ (b ^ (Nat.digits b M).length) ^ M :=
      Nat.pow_le_pow_left (Nat.le_of_lt hlt) _
    have hstrict : M ^ M < (b ^ (Nat.digits b M).length) ^ M :=
      Nat.pow_lt_pow_left hlt (by omega)
    exact lt_of_le_of_lt hle (hstrict.trans_eq hpowEq)
  · have hM1 : M = 1 := by omega
    subst hM1
    have hdig : (Nat.digits b 1).length = 1 := by
      have hpos : 0 < (Nat.digits b 1).length :=
        List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr (by decide))
      have hle1 : (Nat.digits b 1).length ≤ 1 :=
        (Nat.digits_length_le_iff (by omega : 1 < b) 1).mpr (by simpa using (by omega : 1 < b))
      omega
    simp [hdig]
    omega

theorem base_singleton_partition_bound {b : ℕ} (_hb : 2 ≤ b) (ds : List ℕ)
    (hd : ∀ i ∈ ds, i < b) :
    ∃ s, BasePartition b ds s ∧ s ≤ ds.length * Nat.factorial (b - 1) := by
  induction ds with
  | nil => exact ⟨0, base_empty b, by simp⟩
  | cons a ds ih =>
    obtain ⟨s, hs, hsBound⟩ := ih (fun i hi => hd i (by simp [hi]))
    have ha : Nat.factorial a ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt (hd a (by simp)))
    refine ⟨Nat.factorial a + s, (base_single b a).append hs, ?_⟩
    simp only [List.length_cons]
    have : (ds.length + 1) * Nat.factorial (b - 1) =
        ds.length * Nat.factorial (b - 1) + Nat.factorial (b - 1) := by ring
    omega

/-- Width multiplier for the positive-base construction. -/
def positiveWidthFactor (b c : ℕ) : ℕ :=
  2 * (Nat.factorial (b - 1) + (c + 1) * b + 2 * pairGapBound b +
    pairCostBound b + 8)

theorem positiveWidthFactor_pos (b c : ℕ) : 1 ≤ positiveWidthFactor b c := by
  unfold positiveWidthFactor
  omega

/-- Threshold above which the positive-base construction applies. -/
def positiveConstructionThreshold (b c : ℕ) : ℕ :=
  let k := pairGapBound b
  let A := positiveWidthFactor b c
  let Cdiv := 4 * b * b * (k + 2)
  let Cdig := pairCostBound b + c + 3
  max (2 * b ^ (2 * A + 2))
    (max (c + 1)
      (max (b ^ (2 * Cdiv + 2))
        (max (Cdiv * (2 * Cdiv + 2))
          (max (b ^ (2 * Cdig + 2))
            (max (Cdig * (2 * Cdig + 2)) (max (k + 1) (b + 2)))))))

/-- Positive-base construction whose correction is congruent to `M` modulo `c`. -/
theorem constructPositive {b M c : ℕ} (hb : 3 ≤ b) (hc : 0 < c)
    (hM : positiveConstructionThreshold b c ≤ M) :
    ∃ r tail, r % c = M % c ∧
      (Nat.digits b M :: tail).flatten = Nat.digits b (Nat.factorial M + r) ∧
      (∀ blk ∈ tail, 0 < blk.length ∧ blk.length ≤ 2) ∧
      baseCost b (Nat.digits b M :: tail) = Nat.factorial M + r ∧
      r ≤ (Nat.digits b (Nat.factorial M)).length * pairCostBound b + (c + 2) * b * M := by
  have hb2 : 2 ≤ b := by omega
  have hb1 : 1 < b := by omega
  let k := pairGapBound b
  let A := positiveWidthFactor b c
  let Cdiv := 4 * b * b * (k + 2)
  let Cdig := pairCostBound b + c + 3
  have hMA : 2 * b ^ (2 * A + 2) ≤ M := (le_max_left _ _).trans hM
  have hMc : c + 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMdivPow : b ^ (2 * Cdiv + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMdivLin : Cdiv * (2 * Cdiv + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
  have hMdigPow : b ^ (2 * Cdig + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM))))
  have hMdigLin : Cdig * (2 * Cdig + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))))
  have hMk : k + 1 ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hM))))))
  have hMb : b + 2 ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hM))))))
  have hMpos : 0 < M := by omega
  let d := (Nat.digits b M).length
  let D := (Nat.digits b (Nat.factorial M)).length
  let B : ℕ := b ^ d
  let F := Nat.factorial (b - 1)
  let z := 2 * d + 2 * k
  have hBpos : 0 < B := pow_pos (by omega) _
  have hMB : M < B := Nat.lt_base_pow_length_digits hb1
  have hdpos : 1 ≤ d := by
    have : 0 < d := List.length_pos_of_ne_nil
      (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hMpos))
    omega
  have hBmul : B ≤ b * M := by
    have hpow : b ^ (d - 1) ≤ M := by
      have : d - 1 < d := by omega
      exact (Nat.lt_digits_length_iff hb1 M).mp this
    have : B = b * b ^ (d - 1) := by
      have : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
      calc
        B = b ^ d := rfl
        _ = b ^ (d - 1 + 1) := by rw [this]
        _ = b ^ (d - 1) * b := pow_succ _ _
        _ = b * b ^ (d - 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hpow
  have hdle : Cdiv * d ≤ M :=
    digit_length_mul_le hb2 (max_le hMdivPow hMdivLin)
  have hdig : Cdig * d ≤ M :=
    digit_length_mul_le hb2 (max_le hMdigPow hMdigLin)
  have hzdiv : b * b * z ≤ M := by
    have h1 : b * b * (2 * d) ≤ M := by
      have hleC : 2 * b * b ≤ Cdiv := by
        change 2 * b * b ≤ 4 * b * b * (k + 2)
        have h1 : 2 * b * b ≤ 4 * b * b :=
          Nat.mul_le_mul_right b (Nat.mul_le_mul_right b (by decide : 2 ≤ 4))
        have h2 : 4 * b * b ≤ 4 * b * b * (k + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
        exact h1.trans h2
      have hmul : 2 * b * b * d ≤ Cdiv * d := Nat.mul_le_mul_right _ hleC
      have heq : b * b * (2 * d) = 2 * b * b * d := by ring
      exact heq.trans_le (hmul.trans hdle)
    have h2 : b * b * (2 * k) ≤ M := by
      have hleC : b * b * (2 * k) ≤ Cdiv := by
        unfold Cdiv
        nlinarith
      have hleD : Cdiv ≤ Cdiv * d := Nat.le_mul_of_pos_right _ hdpos
      exact hleC.trans (hleD.trans hdle)
    have heq : b * b * z = b * b * (2 * d) + b * b * (2 * k) := by
      change b * b * (2 * d + 2 * k) = _
      ring
    -- The two halves may each be as large as `M`, so compare against `Cdiv`.
    have hsum : b * b * (2 * d) + b * b * (2 * k) ≤ Cdiv * d := by
      have hleft : b * b * (2 * d) ≤ 2 * b * b * d := by
        have : b * b * (2 * d) = 2 * b * b * d := by ring
        exact le_of_eq this
      have hright : b * b * (2 * k) ≤ 2 * b * b * k := by
        have : b * b * (2 * k) = 2 * b * b * k := by ring
        exact le_of_eq this
      have hkd : k ≤ k * d := Nat.le_mul_of_pos_right _ hdpos
      have : 2 * b * b * d + 2 * b * b * k ≤ 2 * b * b * d + 2 * b * b * (k * d) := by
        gcongr
      have heq2 : 2 * b * b * d + 2 * b * b * (k * d) = 2 * b * b * (k + 1) * d := by ring
      have hleC : 2 * b * b * (k + 1) ≤ Cdiv := by
        unfold Cdiv
        nlinarith
      have : 2 * b * b * (k + 1) * d ≤ Cdiv * d := Nat.mul_le_mul_right _ hleC
      omega
    exact heq.trans_le (hsum.trans hdle)
  obtain ⟨x, hx⟩ := pow_dvd_factorial_of_sq_mul_le hb2 hzdiv
  have hxpos : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this, Nat.factorial_ne_zero] at hx
  let xs := Nat.digits b x
  have hlen : D = z + xs.length := by
    change (Nat.digits b (Nat.factorial M)).length = z + (Nat.digits b x).length
    rw [hx, Nat.digits_base_pow_mul hb1 hxpos]
    simp
  have hk : pairGapBound b ≤ k := le_rfl
  have hlo0 : k ≤ (List.replicate (2 * k) 0).length * pairCostBound b := by
    simp [List.length_replicate]
    have : 1 ≤ pairCostBound b := pairCostBound_pos b
    nlinarith
  obtain ⟨L, hcover, hL⟩ := base_cover_pairs hb xs
    (fun _ hi => Nat.digits_lt_base hb1 hi)
    (List.replicate (2 * k) 0) k k (base_zeros_cover b k) hk hlo0
  rw [List.length_replicate] at hL
  have hDgt : A * M < D :=
    factorial_length_lower_base hb2 (positiveWidthFactor_pos b c) hMA
  have hDle : D ≤ d * M := factorial_length_upper_base hb2 (Nat.ne_of_gt hMpos)
  have hwide : d * F + (c + 1) * B ≤ k + xs.length / 2 := by
    have hsum :
        d * F + (c + 1) * B + z + 2 ≤
          (F + (c + 1) * b + 2 * k + pairCostBound b + 8) * M := by
      have hdM : d ≤ M := by
        have : d ≤ Cdiv * d := Nat.le_mul_of_pos_left _ (by
          unfold Cdiv
          have : 1 ≤ b := by omega
          nlinarith)
        exact this.trans hdle
      have h1 : d * F ≤ F * M := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left F hdM
      have h2 : (c + 1) * B ≤ (c + 1) * b * M := by
        have := Nat.mul_le_mul_left (c + 1) hBmul
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have h3 : z ≤ 2 * M + 2 * k := by
        have : 2 * d ≤ 2 * M := Nat.mul_le_mul_left _ hdM
        unfold z
        omega
      have h4 : 2 * k ≤ 2 * k * M := Nat.le_mul_of_pos_right _ hMpos
      have h5 : 2 * M + 2 ≤ 8 * M := by omega
      have hleft :
          d * F + (c + 1) * B + z + 2 ≤
            F * M + (c + 1) * b * M + (2 * M + 2 * k) + 2 := by
        omega
      have hright :
          F * M + (c + 1) * b * M + (2 * M + 2 * k) + 2 ≤
            (F + (c + 1) * b + 2 * k + pairCostBound b + 8) * M := by
        have hexpand :
            (F + (c + 1) * b + 2 * k + pairCostBound b + 8) * M =
              F * M + (c + 1) * b * M + 2 * k * M + pairCostBound b * M + 8 * M := by
          ring
        rw [hexpand]
        have : 2 * M + 2 ≤ 8 * M := h5
        omega
      exact hleft.trans hright
    have hhalf :
        (F + (c + 1) * b + 2 * k + pairCostBound b + 8) * M = A * M / 2 := by
      unfold A positiveWidthFactor
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hDhalf : A * M / 2 ≤ D / 2 :=
      Nat.div_le_div_right (Nat.le_of_lt hDgt)
    have hzD : z ≤ D := by omega
    have hsub : D / 2 - z - 1 ≤ (D - z) / 2 := by omega
    have hxs : (D - z) / 2 = xs.length / 2 := by
      have : D - z = xs.length := by omega
      rw [this]
    have hchain : d * F + (c + 1) * B ≤ xs.length / 2 := by
      have : d * F + (c + 1) * B ≤ D / 2 - z - 1 := by
        have hsumD : d * F + (c + 1) * B + z + 1 ≤ D / 2 := by
          have : d * F + (c + 1) * B + z + 2 ≤ A * M / 2 := by
            rw [← hhalf]
            exact hsum
          omega
        have hsub1 : d * F + (c + 1) * B ≤ D / 2 - (z + 1) :=
          Nat.le_sub_of_add_le (by simpa [Nat.add_assoc] using hsumD)
        have hassoc : D / 2 - (z + 1) = D / 2 - z - 1 :=
          Nat.sub_add_eq (D / 2) z 1
        exact hsub1.trans_eq hassoc
      exact this.trans (hsub.trans_eq hxs)
    exact hchain.trans (Nat.le_add_left _ _)
  let cutoff := L + d * F
  let a0 := cutoff / B + 1
  let a := c * ((a0 + c - 1) / c)
  let r := M + B * a
  have ha0 : a0 ≤ a := by
    let n := a0 + c - 1
    have hdiv : n % c + c * (n / c) = n := Nat.mod_add_div n c
    have hmod : n % c < c := Nat.mod_lt n hc
    have hge : a0 ≤ c * (n / c) := by
      have hrem : n % c ≤ c - 1 := Nat.le_pred_of_lt hmod
      have hn : n = a0 + (c - 1) := Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
      have hsum : a0 + (c - 1) = n % c + c * (n / c) := by
        rw [← hn, hdiv]
      have hle : a0 + (c - 1) ≤ c * (n / c) + (c - 1) := by
        rw [hsum, Nat.add_comm (n % c)]
        exact Nat.add_le_add_left hrem _
      exact Nat.le_of_add_le_add_right hle
    simpa [a, n] using hge
  have ha_le : a ≤ a0 + c - 1 := by
    have h := Nat.div_mul_le_self (a0 + c - 1) c
    have : c * ((a0 + c - 1) / c) ≤ a0 + c - 1 := by
      simpa [Nat.mul_comm] using h
    simpa [a] using this
  have ha_mul : c ∣ a := ⟨(a0 + c - 1) / c, by simp [a]⟩
  have hr₁ : cutoff ≤ r := by
    have hbase : cutoff ≤ M + B * a0 := by
      have hmodB : cutoff % B < B := Nat.mod_lt cutoff hBpos
      have hlt : cutoff < B * a0 := by
        change cutoff < B * (cutoff / B + 1)
        have heq : cutoff % B + B * (cutoff / B) = cutoff := Nat.mod_add_div cutoff B
        have : cutoff < cutoff % B + B * (cutoff / B) + (B - cutoff % B) := by omega
        have : cutoff % B + B * (cutoff / B) + (B - cutoff % B) =
            B * (cutoff / B) + B := by omega
        have : B * (cutoff / B) + B = B * (cutoff / B + 1) := by ring
        omega
      exact Nat.le_of_lt (hlt.trans_le (Nat.le_add_left _ _))
    have : M + B * a0 ≤ M + B * a := by
      have := Nat.mul_le_mul_left B ha0
      omega
    exact hbase.trans this
  have hr₂ : r ≤ cutoff + B * (c + 1) := by
    have h1 : r ≤ M + B * (a0 + c - 1) := by
      have := Nat.mul_le_mul_left B ha_le
      omega
    have h2 : B * a0 ≤ cutoff + B := by
      have : B * (cutoff / B) ≤ cutoff := Nat.mul_div_le cutoff B
      change B * (cutoff / B + 1) ≤ cutoff + B
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h3 : M + B * (a0 + c - 1) ≤ cutoff + B + M + B * (c - 1) := by
      have heq : B * (a0 + c - 1) = B * a0 + B * (c - 1) := by
        have hsplit : a0 + c - 1 = a0 + (c - 1) :=
          Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
        rw [hsplit, Nat.mul_add]
      calc
        M + B * (a0 + c - 1) = M + (B * a0 + B * (c - 1)) := by rw [heq]
        _ = M + B * a0 + B * (c - 1) := by rw [Nat.add_assoc]
        _ ≤ M + (cutoff + B) + B * (c - 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left h2 M) _
        _ = cutoff + B + M + B * (c - 1) := by ac_rfl
    have h4 : cutoff + B + M + B * (c - 1) ≤ cutoff + B * (c + 1) := by
      have : B * (c + 1) = B * (c - 1) + B + B := by
        have : c + 1 = (c - 1) + 2 := by omega
        rw [this, Nat.mul_add]
        ring
      omega
    exact h1.trans (h3.trans h4)
  have hLbound : L ≤ D * pairCostBound b := by
    have hL' : L ≤ (2 * k + xs.length) * pairCostBound b := hL
    have hlen' : 2 * k + xs.length ≤ D := by omega
    exact hL'.trans (Nat.mul_le_mul_right _ hlen')
  have hrD : r ≤ D * pairCostBound b + (c + 2) * B := by
    have hcut : cutoff ≤ D * pairCostBound b + d * F := by
      change L + d * F ≤ D * pairCostBound b + d * F
      exact Nat.add_le_add_right hLbound _
    have hrle : r ≤ D * pairCostBound b + d * F + B * (c + 1) :=
      hr₂.trans (Nat.add_le_add_right hcut _)
    have hdf : d * F ≤ B := by
      have hF : F ≤ pairCostBound b := by
        unfold pairCostBound F
        omega
      have h1 : d * F ≤ d * pairCostBound b := Nat.mul_le_mul_left _ hF
      have h2 : d * pairCostBound b ≤ Cdig * d := by
        have : pairCostBound b ≤ Cdig := by
          unfold Cdig
          omega
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right d this
      have hCd : Cdig * d ≤ M := hdig
      exact h1.trans (h2.trans (hCd.trans (Nat.le_of_lt hMB)))
    have hmul : B * (c + 1) = (c + 1) * B := Nat.mul_comm _ _
    have : r ≤ D * pairCostBound b + B + (c + 1) * B := by
      have : D * pairCostBound b + d * F + B * (c + 1) ≤
          D * pairCostBound b + B + (c + 1) * B := by
        rw [← hmul]
        exact Nat.add_le_add_right (Nat.add_le_add_left hdf _) _
      exact hrle.trans this
    have hcomb : B + (c + 1) * B = (c + 2) * B := by ring
    simpa [hcomb, Nat.add_assoc] using this
  have hcoeff : d * pairCostBound b + c + 2 ≤ B := by
    have : pairCostBound b * d ≤ Cdig * d := by
      have : pairCostBound b ≤ Cdig := by unfold Cdig; omega
      exact Nat.mul_le_mul_right _ this
    have hle : d * pairCostBound b + c + 2 ≤ M := by
      have hcomm : d * pairCostBound b = pairCostBound b * d := Nat.mul_comm _ _
      have hpart : (c + 3) * d ≤ Cdig * d := by
        have : c + 3 ≤ Cdig := by unfold Cdig; omega
        exact Nat.mul_le_mul_right _ this
      have hsmall : c + 2 ≤ (c + 3) * d := by
        have : c + 2 ≤ (c + 3) * 1 := by omega
        exact this.trans (Nat.mul_le_mul_left _ hdpos)
      have hsum : pairCostBound b * d + (c + 3) * d = Cdig * d := by
        unfold Cdig
        ring
      omega
    exact hle.trans (Nat.le_of_lt hMB)
  have hrB : r < B * B := by
    have hDB : D ≤ d * B :=
      hDle.trans (Nat.mul_le_mul_left d (Nat.le_of_lt hMB))
    have hrle : r ≤ d * B * pairCostBound b + (c + 2) * B :=
      hrD.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hDB) _)
    have heq : d * B * pairCostBound b + (c + 2) * B =
        B * (d * pairCostBound b + (c + 2)) := by ring
    have hle : r ≤ B * (d * pairCostBound b + c + 2) := by
      rw [heq] at hrle
      simpa [Nat.add_assoc] using hrle
    have hrleBB : r ≤ B * B := hle.trans (Nat.mul_le_mul_left B hcoeff)
    have hrne : r ≠ B * B := by
      intro heq
      have hdiv : B ∣ M := by
        have hsum : M + B * a = B * B := heq
        have : M = B * B - B * a := by omega
        have : M = B * (B - a) := by
          rw [this, Nat.mul_sub_left_distrib]
        exact ⟨B - a, this⟩
      have : B ≤ M := Nat.le_of_dvd hMpos hdiv
      omega
    exact lt_of_le_of_ne hrleBB hrne
  have ha : a < B := by
    by_contra! hab
    have hprod := Nat.mul_le_mul_left B hab
    have hsum : B * a ≤ r := by
      change B * a ≤ M + B * a
      omega
    have : B * B ≤ r := hprod.trans hsum
    omega
  let suffix := Nat.digitsAppend b d a
  obtain ⟨S, hS, hSbound⟩ := base_singleton_partition_bound hb2 suffix
    (fun i hi => Nat.lt_of_mem_digitsAppend hb1 d i hi)
  have hslen : suffix.length = d := Nat.length_digitsAppend hb1 d ha
  rw [hslen] at hSbound
  have hSle : S ≤ d * F := hSbound
  have hSr : S ≤ r := hSle.trans (le_trans (Nat.le_add_left _ _) hr₁)
  have hlow : L ≤ r - S := by
    have : L + S ≤ cutoff := by
      change L + S ≤ L + d * F
      omega
    omega
  have hhigh : r - S ≤ L + (k + xs.length / 2) := by
    have : r ≤ cutoff + B * (c + 1) := hr₂
    have : cutoff + B * (c + 1) ≤ L + d * F + (c + 1) * B := by
      change L + d * F + B * (c + 1) ≤ L + d * F + (c + 1) * B
      rw [Nat.mul_comm B]
    have : d * F + (c + 1) * B ≤ k + xs.length / 2 := hwide
    omega
  have hprefix := hcover (r - S) hlow hhigh
  obtain ⟨tail, htail, hblocks, hcost⟩ := hS.append hprefix
  have hdigs :
      Nat.digits b M ++ suffix ++ (List.replicate (2 * k) 0 ++ xs) =
        Nat.digits b (Nat.factorial M + r) := by
    let y := b ^ (2 * k) * x
    have hy : 0 < y := Nat.mul_pos (pow_pos (by omega) _) hxpos
    have hyD := Nat.digits_base_pow_mul (b := b) (k := 2 * k) hb1 hxpos
    have hay : 0 < a + B * y := Nat.add_pos_right _ (Nat.mul_pos hBpos hy)
    rw [List.append_assoc, ← hyD]
    change Nat.digits b M ++ (suffix ++ Nat.digits b y) = _
    rw [padded_append_base hb1 ha hy]
    have hpad : Nat.digitsAppend b d M = Nat.digits b M := by
      simp [Nat.digitsAppend, d]
    rw [← hpad, padded_append_base hb1 hMB hay]
    congr 1
    have harg : M + b ^ d * (a + B * y) = Nat.factorial M + r := by
      change M + B * (a + B * y) = Nat.factorial M + (M + B * a)
      rw [hx]
      change M + B * (a + B * (b ^ (2 * k) * x)) =
        b ^ (2 * d + 2 * k) * x + (M + B * a)
      have hpow : B * (B * (b ^ (2 * k) * x)) = b ^ (2 * d + 2 * k) * x := by
        change b ^ d * (b ^ d * (b ^ (2 * k) * x)) = b ^ (2 * d + 2 * k) * x
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, ← pow_add]
        congr 2
        omega
      have hmul : B * (a + B * (b ^ (2 * k) * x)) =
          B * a + b ^ (2 * d + 2 * k) * x := by
        rw [Nat.mul_add, hpow]
      rw [hmul]
      omega
    rw [harg]
  have hrmod : r % c = M % c := by
    have hBa : c ∣ B * a := dvd_mul_of_dvd_right ha_mul _
    have : (M + B * a) % c = M % c := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hBa, Nat.add_zero, Nat.mod_mod]
    simpa [r] using this
  have hrBound : r ≤ D * pairCostBound b + (c + 2) * b * M := by
    have hmul : (c + 2) * B ≤ (c + 2) * b * M := by
      have := Nat.mul_le_mul_left (c + 2) hBmul
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
    exact hrD.trans (Nat.add_le_add_left hmul _)
  refine ⟨r, tail, hrmod, ?_, hblocks, ?_, hrBound⟩
  · simpa only [List.flatten_cons, htail, List.append_assoc] using hdigs
  · simp only [baseCost, List.map_cons, List.sum_cons, Nat.ofDigits_digits] at hcost ⊢
    omega

theorem ofDigits_natCast (b : ℕ) : ∀ ds : List ℕ,
    Nat.ofDigits (↑b : ℤ) ds = Int.ofNat (Nat.ofDigits b ds)
  | [] => rfl
  | d :: ds => by
    change (d : ℤ) + (↑b : ℤ) * Nat.ofDigits (↑b : ℤ) ds =
      Int.ofNat (d + b * Nat.ofDigits b ds)
    rw [ofDigits_natCast b ds]
    simp [Int.ofNat_eq_coe]

/-- A positive-base partition is a radix factorion of its value. -/
theorem isRadixFactorion_of_basePartition {b n : ℕ} {tail : List (List ℕ)} {M : ℕ}
    (hb : 2 ≤ b) (hn : 0 < n) (hM : 0 < M)
    (hflat : (Nat.digits b M :: tail).flatten = Nat.digits b n)
    (hblocks : ∀ blk ∈ tail, 0 < blk.length ∧ blk.length ≤ 2)
    (hcost : baseCost b (Nat.digits b M :: tail) = n) :
    IsRadixFactorion (b : ℤ) n (Nat.digits b n) := by
  refine ⟨hn, ?_, ?_⟩
  · rw [signedOfDigits_ofNat]
    exact_mod_cast Nat.ofDigits_digits b n
  · refine ⟨Nat.digits b M :: tail, ?_, ?_⟩
    · refine ⟨by simp, ?_, hflat⟩
      intro blk hblk
      rcases List.mem_cons.mp hblk with rfl | htail
      · refine ⟨Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hM), ?_, ?_⟩
        · intro d hd
          exact Nat.digits_lt_base (by omega : 1 < b) hd
        · have : 0 ≤ signedOfDigits (b : ℤ) (Nat.digits b M) :=
            signedOfDigits_nonneg_of_nonneg_radix (by omega) _
          exact this
      · have hlen := (hblocks blk htail).1
        refine ⟨List.ne_nil_of_length_pos hlen, ?_, ?_⟩
        · intro d hd
          have : d ∈ (Nat.digits b M :: tail).flatten := by
            simp only [List.flatten_cons, List.mem_append]
            exact Or.inr (List.mem_flatten.mpr ⟨blk, htail, hd⟩)
          have : d ∈ Nat.digits b n := by simpa [hflat] using this
          exact Nat.digits_lt_base (by omega : 1 < b) this
        · exact signedOfDigits_nonneg_of_nonneg_radix (by omega) _
    · have hweight :
          partitionWeight (b : ℤ) factorialWeight (Nat.digits b M :: tail) =
            baseCost b (Nat.digits b M :: tail) := by
        unfold partitionWeight baseCost factorialWeight blockWeight blockNatValue blockRadixValue
        congr 1
        apply List.map_congr_left
        intro blk hblk
        have hnonneg : 0 ≤ blockRadixValue (b : ℤ) blk :=
          signedOfDigits_nonneg_of_nonneg_radix (by omega) _
        have hcast := blockNatValue_cast hnonneg
        have hval : blockNatValue (b : ℤ) blk = Nat.ofDigits b blk := by
          have : (blockNatValue (b : ℤ) blk : ℤ) = Nat.ofDigits b blk := by
            rw [hcast, blockRadixValue, signedOfDigits_ofNat]
            simpa [Int.ofNat_eq_coe] using ofDigits_natCast b blk
          exact_mod_cast this
        change Nat.factorial (blockNatValue (b : ℤ) blk) = Nat.factorial (Nat.ofDigits b blk)
        rw [hval]
      rw [hweight, hcost]

/-- A constructed positive-base witness lies in the residue class of its parameter. -/
theorem constructedPositive_mod {b M c : ℕ} (hb : 3 ≤ b) (hc : 0 < c)
    (hM : positiveConstructionThreshold b c ≤ M) :
    ∃ r : ℕ, ∃ tail : List (List ℕ),
      IsRadixFactorion (b : ℤ) (Nat.factorial M + r) (Nat.digits b (Nat.factorial M + r)) ∧
      (Nat.factorial M + r) % c = M % c ∧
      r ≤ (Nat.digits b (Nat.factorial M)).length * pairCostBound b + (c + 2) * b * M := by
  obtain ⟨r, tail, hmod, hflat, hblocks, hcost, hr⟩ := constructPositive hb hc hM
  have hMpos : 0 < M := by
    have : c + 1 ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hM)
    omega
  have hn : 0 < Nat.factorial M + r := Nat.add_pos_left (Nat.factorial_pos _) _
  have hsol := isRadixFactorion_of_basePartition (by omega) hn hMpos hflat hblocks hcost
  have hc_le : c ≤ M := by
    have : c + 1 ≤ M :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hM)
    omega
  have hdiv : c ∣ Nat.factorial M := Nat.dvd_factorial (by omega) hc_le
  have hNmod : (Nat.factorial M + r) % c = M % c := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod, hmod]
  exact ⟨r, tail, hsol, hNmod, hr⟩

/-- Positive-base factorial solutions in a residue class are unbounded. -/
theorem exists_positive_residue_above {b c ρ bound : ℕ} (hb : 3 ≤ b) (hc : 0 < c) :
    ∃ n > bound, ∃ ds, IsRadixFactorion (b : ℤ) n ds ∧ n % c = ρ % c := by
  let t := positiveConstructionThreshold b c + bound + 1
  let M := c * t + ρ % c
  have hM : positiveConstructionThreshold b c ≤ M := by
    have : t ≤ M := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    omega
  obtain ⟨r, tail, hsol, hmod, _⟩ := constructedPositive_mod hb hc hM
  have hbound : bound < Nat.factorial M + r := by
    have htM : t ≤ M := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    have : bound < M := by omega
    have : M ≤ Nat.factorial M := Nat.self_le_factorial M
    omega
  refine ⟨Nat.factorial M + r, hbound, Nat.digits b (Nat.factorial M + r), hsol, ?_⟩
  have hMρ : M % c = ρ % c := by
    change (c * t + ρ % c) % c = ρ % c
    rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt ρ hc)]
  rw [hmod, hMρ]

/-- Every residue class contains infinitely many positive-base factorial solutions, for bases at least `3`. -/
theorem positive_residue_classes_infinite {b c ρ : ℕ} (hb : 3 ≤ b) (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion (b : ℤ) n ds) ∧ n % c = ρ % c}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨bound, hbound⟩
  obtain ⟨n, hn, ds, hsol, hmod⟩ := exists_positive_residue_above (ρ := ρ) (bound := bound) hb hc
  exact (not_le_of_gt hn) (hbound ⟨⟨ds, hsol⟩, hmod⟩)

end RadixFactorion
