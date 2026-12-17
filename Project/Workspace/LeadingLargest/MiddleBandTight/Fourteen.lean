import Project.Workspace.LeadingLargest.MiddleBandTight.Basic

/-!
# Leading value `14`

Large remainders cannot reach the trailing place value for leading value `14`.
-/

namespace A182478

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem factorial_fourteen : Nat.factorial 14 = 87178291200 := by
  norm_num [Nat.factorial]

theorem digitLength_fourteen : digitLength 14 = 2 := by decide

theorem digitLength_factorial_fourteen : digitLength (Nat.factorial 14) = 11 := by
  rw [factorial_fourteen]
  decide

theorem ten_pow_eleven : 10 ^ 11 = 100000000000 := by
  calc
    10 ^ 11 = 10 ^ 10 * 10 := by rw [show 11 = 10 + 1 from rfl, Nat.pow_succ]
    _ = 10000000000 * 10 := by rw [ten_pow_ten]
    _ = 100000000000 := by decide

theorem size_gap_fourteen : ∀ t, 11 ≤ t → (t + 2) * 87178291200 < 14 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_eleven]
    exact (by norm_num : (11 + 2) * 87178291200 < 14 * 100000000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 2) * 87178291200 = (t + 2) * 87178291200 + 87178291200 := by
      have : t + 1 + 2 = Nat.succ (t + 2) := by omega
      rw [this, Nat.succ_mul]
    have hle : (t + 2) * 87178291200 ≤ 14 * 10 ^ t - 1 := Nat.le_pred_of_lt ih
    have hbound : (t + 1 + 2) * 87178291200 ≤ 14 * 10 ^ t + 87178291199 := by
      rw [hstep]
      have : (t + 2) * 87178291200 + 87178291200 ≤ 14 * 10 ^ t - 1 + 87178291200 :=
        Nat.add_le_add_right hle _
      have hsimp : 14 * 10 ^ t - 1 + 87178291200 = 14 * 10 ^ t + 87178291199 := by
        omega
      exact le_trans this (le_of_eq hsimp)
    have hpowge : 10 ^ 11 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 87178291199 < 126 * 10 ^ t := by
      have hmul : 126 * 10 ^ 11 ≤ 126 * 10 ^ t := Nat.mul_le_mul_left 126 hpowge
      have hbase : 87178291199 < 126 * 10 ^ 11 := by
        rw [ten_pow_eleven]
        exact (by norm_num : 87178291199 < 126 * 100000000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 14 * 10 ^ t * 10 = 14 * 10 ^ t + 126 * 10 ^ t := by
      ring
    have hgap : 14 * 10 ^ t + 87178291199 < 14 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 2) * 87178291200 < 14 * 10 ^ (t + 1) := by
      have hrw : 14 * 10 ^ (t + 1) = 14 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    exact hlt

theorem tight_packed_fourteen_ten : tightPackedRemainderBound 14 10 = 31135104000 := by
  have hd : digitLength 13 = 2 := digitLength_thirteen
  simp [tightPackedRemainderBound, hd, factorial_thirteen]

/-- For leading value `14`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_fourteen {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 14)
    (hR : leadingPlace n 14 ≤ remainderSum (b :: rest) 14) : False := by
  let t := digitLength n - digitLength 14
  have hM3 : 3 ≤ 14 := by decide
  have hDlen := digitLength_eq_leading_add_tail hT hn hval
  have htailLo := tail_length_ge_factorial_digits (by decide : 1 ≤ 14) hT hS hn hval
  have ht9 : 9 ≤ t := by
    have : digitLength (Nat.factorial 14) - digitLength 14 ≤ t := by
      simpa [t] using htailLo
    simpa [digitLength_factorial_fourteen, digitLength_fourteen] using this
  by_cases ht11 : 11 ≤ t
  · have hgap := size_gap_fourteen t ht11
    have hD : digitLength n = t + 2 := by
      simpa [digitLength_fourteen, t, Nat.add_comm] using hDlen
    have hbig : digitLength n * Nat.factorial 14 < 14 * leadingPlace n 14 := by
      have hplace : leadingPlace n 14 = 10 ^ t := rfl
      simpa [hD, factorial_fourteen, hplace, Nat.mul_comm] using hgap
    exact false_of_window_gt_digit_factorial hT hS hL hval hn hbig
  · have htcases : t = 9 ∨ t = 10 := by omega
    rcases htcases with ht | ht
    · have hplace : leadingPlace n 14 = 1000000000 := by
        have : leadingPlace n 14 = 10 ^ t := rfl
        rw [this, ht, ten_pow_nine]
      have hwin : (14 + 1) * leadingPlace n 14 ≤ Nat.factorial 14 := by
        rw [hplace, factorial_fourteen]
        norm_num
      exact false_of_factorial_ge_window hT hS hn hval hwin
    · have hplace : leadingPlace n 14 = 10000000000 := by
        have : leadingPlace n 14 = 10 ^ t := rfl
        rw [this, ht, ten_pow_ten]
      have hwin := prefix_window hT hn hval
      have hnlo : 140000000000 ≤ n := by
        have : 14 * leadingPlace n 14 ≤ n := hwin.2.1
        simpa [hplace] using this
      have hnhi : n < 150000000000 := by
        have : n < (14 + 1) * leadingPlace n 14 := hwin.2.2
        simpa [hplace] using this
      let m := maxBlockCount (b :: rest) 14
      have hsplit : n = m * Nat.factorial 14 + remainderSum (b :: rest) 14 := by
        simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 14
      have hRle : remainderSum (b :: rest) 14 ≤ 31135104000 := by
        have hbound := remainder_le_tight_packed hM3 hT hn hL hval
        have ht' : digitLength n - digitLength 14 = 10 := by simpa [t] using ht
        simpa [ht', tight_packed_fourteen_ten] using hbound
      have hRge : 10000000000 ≤ remainderSum (b :: rest) 14 := by
        simpa [hplace] using hR
      by_cases hm1 : m = 1
      · have hnle : n ≤ 118313395200 := by
          have : n = 87178291200 + remainderSum (b :: rest) 14 := by
            simpa [hm1, factorial_fourteen] using hsplit
          omega
        omega
      · have hm2 : 2 ≤ m := by
          have : 1 ≤ m := maxBlockCount_pos hval
          omega
        have hnbig : 184356582400 ≤ n := by
          have hmul : 2 * Nat.factorial 14 ≤ m * Nat.factorial 14 :=
            Nat.mul_le_mul_right _ hm2
          have : 2 * 87178291200 + 10000000000 ≤ n := by
            have : 2 * Nat.factorial 14 + 10000000000 ≤
                m * Nat.factorial 14 + remainderSum (b :: rest) 14 :=
              Nat.add_le_add hmul hRge
            simpa [factorial_fourteen, hsplit] using this
          simpa using this
        omega

end A182478
