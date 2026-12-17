import Project.Workspace.LeadingLargest.MiddleBandTight.Basic

/-!
# Leading values `11` and `12`

Large remainders cannot reach the trailing place value for leading values
`11` and `12`.
-/

namespace A182478

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem size_gap_eleven : ∀ t, 8 ≤ t → (t + 2) * 39916800 < 11 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_eight]
    exact (by norm_num : (8 + 2) * 39916800 < 11 * 100000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 2) * 39916800 = (t + 2) * 39916800 + 39916800 := by
      have : t + 1 + 2 = Nat.succ (t + 2) := by omega
      rw [this, Nat.succ_mul]
    have hle : (t + 2) * 39916800 ≤ 11 * 10 ^ t - 1 := Nat.le_pred_of_lt ih
    have hbound : (t + 1 + 2) * 39916800 ≤ 11 * 10 ^ t + 39916799 := by
      rw [hstep]
      have : (t + 2) * 39916800 + 39916800 ≤ 11 * 10 ^ t - 1 + 39916800 :=
        Nat.add_le_add_right hle _
      have hsimp : 11 * 10 ^ t - 1 + 39916800 = 11 * 10 ^ t + 39916799 := by
        omega
      exact le_trans this (le_of_eq hsimp)
    have hpowge : 10 ^ 8 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 39916799 < 99 * 10 ^ t := by
      have hmul : 99 * 10 ^ 8 ≤ 99 * 10 ^ t := Nat.mul_le_mul_left 99 hpowge
      have hbase : 39916799 < 99 * 10 ^ 8 := by
        rw [ten_pow_eight]
        exact (by norm_num : 39916799 < 99 * 100000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 11 * 10 ^ t * 10 = 11 * 10 ^ t + 99 * 10 ^ t := by
      ring
    have hgap : 11 * 10 ^ t + 39916799 < 11 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 2) * 39916800 < 11 * 10 ^ (t + 1) := by
      have hrw : 11 * 10 ^ (t + 1) = 11 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    exact hlt

theorem size_gap_twelve : ∀ t, 9 ≤ t → (t + 2) * 479001600 < 12 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_nine]
    exact (by norm_num : (9 + 2) * 479001600 < 12 * 1000000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 2) * 479001600 = (t + 2) * 479001600 + 479001600 := by
      have : t + 1 + 2 = Nat.succ (t + 2) := by omega
      rw [this, Nat.succ_mul]
    have hle : (t + 2) * 479001600 ≤ 12 * 10 ^ t - 1 := Nat.le_pred_of_lt ih
    have hbound : (t + 1 + 2) * 479001600 ≤ 12 * 10 ^ t + 479001599 := by
      rw [hstep]
      have : (t + 2) * 479001600 + 479001600 ≤ 12 * 10 ^ t - 1 + 479001600 :=
        Nat.add_le_add_right hle _
      have hsimp : 12 * 10 ^ t - 1 + 479001600 = 12 * 10 ^ t + 479001599 := by
        omega
      exact le_trans this (le_of_eq hsimp)
    have hpowge : 10 ^ 9 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 479001599 < 108 * 10 ^ t := by
      have hmul : 108 * 10 ^ 9 ≤ 108 * 10 ^ t := Nat.mul_le_mul_left 108 hpowge
      have hbase : 479001599 < 108 * 10 ^ 9 := by
        rw [ten_pow_nine]
        exact (by norm_num : 479001599 < 108 * 1000000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 12 * 10 ^ t * 10 = 12 * 10 ^ t + 108 * 10 ^ t := by
      ring
    have hgap : 12 * 10 ^ t + 479001599 < 12 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 2) * 479001600 < 12 * 10 ^ (t + 1) := by
      have hrw : 12 * 10 ^ (t + 1) = 12 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    exact hlt

theorem tight_packed_eleven_seven : tightPackedRemainderBound 11 7 = 11249280 := by
  have hd : digitLength 10 = 2 := digitLength_ten_eq
  simp [tightPackedRemainderBound, hd, factorial_ten, factorial_nine]

theorem tight_packed_twelve_eight : tightPackedRemainderBound 12 8 = 159667200 := by
  have hd : digitLength 11 = 2 := digitLength_eleven
  simp [tightPackedRemainderBound, hd, factorial_eleven]

/-- For leading value `11`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_eleven {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 11)
    (hR : leadingPlace n 11 ≤ remainderSum (b :: rest) 11) : False := by
  let t := digitLength n - digitLength 11
  have hM3 : 3 ≤ 11 := by decide
  have hDlen := digitLength_eq_leading_add_tail hT hn hval
  have htailLo := tail_length_ge_factorial_digits (by decide : 1 ≤ 11) hT hS hn hval
  have ht6 : 6 ≤ t := by
    have : digitLength (Nat.factorial 11) - digitLength 11 ≤ t := by
      simpa [t] using htailLo
    simpa [digitLength_factorial_eleven, digitLength_eleven] using this
  by_cases ht8 : 8 ≤ t
  · have hgap := size_gap_eleven t ht8
    have hD : digitLength n = t + 2 := by
      simpa [digitLength_eleven, t, Nat.add_comm] using hDlen
    have hbig : digitLength n * Nat.factorial 11 < 11 * leadingPlace n 11 := by
      have hplace : leadingPlace n 11 = 10 ^ t := rfl
      simpa [hD, factorial_eleven, hplace, Nat.mul_comm] using hgap
    exact false_of_window_gt_digit_factorial hT hS hL hval hn hbig
  · have htcases : t = 6 ∨ t = 7 := by omega
    rcases htcases with ht | ht
    · have hplace : leadingPlace n 11 = 1000000 := by
        have : leadingPlace n 11 = 10 ^ t := rfl
        rw [this, ht, ten_pow_six]
      have hwin : (11 + 1) * leadingPlace n 11 ≤ Nat.factorial 11 := by
        rw [hplace, factorial_eleven]
        decide
      exact false_of_factorial_ge_window hT hS hn hval hwin
    · have hplace : leadingPlace n 11 = 10000000 := by
        have : leadingPlace n 11 = 10 ^ t := rfl
        rw [this, ht, ten_pow_seven]
      have hwin := prefix_window hT hn hval
      have hnlo : 110000000 ≤ n := by
        have : 11 * leadingPlace n 11 ≤ n := hwin.2.1
        simpa [hplace] using this
      have hnhi : n < 120000000 := by
        have : n < (11 + 1) * leadingPlace n 11 := hwin.2.2
        simpa [hplace] using this
      let m := maxBlockCount (b :: rest) 11
      have hsplit : n = m * Nat.factorial 11 + remainderSum (b :: rest) 11 := by
        simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 11
      have hRle : remainderSum (b :: rest) 11 ≤ 11249280 := by
        have hbound := remainder_le_tight_packed hM3 hT hn hL hval
        have ht' : digitLength n - digitLength 11 = 7 := by simpa [t] using ht
        simpa [ht', tight_packed_eleven_seven] using hbound
      have hRge : 10000000 ≤ remainderSum (b :: rest) 11 := by
        simpa [hplace] using hR
      by_cases hm1 : m = 1
      · have hnle : n ≤ 51166080 := by
          have : n = 39916800 + remainderSum (b :: rest) 11 := by
            simpa [hm1, factorial_eleven] using hsplit
          omega
        omega
      · by_cases hm2 : m = 2
        · have hnle : n ≤ 91082880 := by
            have : n = 79833600 + remainderSum (b :: rest) 11 := by
              simpa [hm2, factorial_eleven] using hsplit
            omega
          omega
        · have hm3 : 3 ≤ m := by
            have : 1 ≤ m := maxBlockCount_pos hval
            omega
          have hnbig : 129750400 ≤ n := by
            have hmul : 3 * Nat.factorial 11 ≤ m * Nat.factorial 11 :=
              Nat.mul_le_mul_right _ hm3
            have : 3 * 39916800 + 10000000 ≤ n := by
              have : 3 * Nat.factorial 11 + 10000000 ≤
                  m * Nat.factorial 11 + remainderSum (b :: rest) 11 :=
                Nat.add_le_add hmul hRge
              simpa [factorial_eleven, hsplit] using this
            simpa using this
          omega

/-- For leading value `12`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_twelve {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 12)
    (hR : leadingPlace n 12 ≤ remainderSum (b :: rest) 12) : False := by
  let t := digitLength n - digitLength 12
  have hM3 : 3 ≤ 12 := by decide
  have hDlen := digitLength_eq_leading_add_tail hT hn hval
  have htailLo := tail_length_ge_factorial_digits (by decide : 1 ≤ 12) hT hS hn hval
  have ht7 : 7 ≤ t := by
    have : digitLength (Nat.factorial 12) - digitLength 12 ≤ t := by
      simpa [t] using htailLo
    simpa [digitLength_factorial_twelve, digitLength_twelve] using this
  by_cases ht9 : 9 ≤ t
  · have hgap := size_gap_twelve t ht9
    have hD : digitLength n = t + 2 := by
      simpa [digitLength_twelve, t, Nat.add_comm] using hDlen
    have hbig : digitLength n * Nat.factorial 12 < 12 * leadingPlace n 12 := by
      have hplace : leadingPlace n 12 = 10 ^ t := rfl
      simpa [hD, factorial_twelve, hplace, Nat.mul_comm] using hgap
    exact false_of_window_gt_digit_factorial hT hS hL hval hn hbig
  · have htcases : t = 7 ∨ t = 8 := by omega
    rcases htcases with ht | ht
    · have hplace : leadingPlace n 12 = 10000000 := by
        have : leadingPlace n 12 = 10 ^ t := rfl
        rw [this, ht, ten_pow_seven]
      have hwin : (12 + 1) * leadingPlace n 12 ≤ Nat.factorial 12 := by
        rw [hplace, factorial_twelve]
        decide
      exact false_of_factorial_ge_window hT hS hn hval hwin
    · have hplace : leadingPlace n 12 = 100000000 := by
        have : leadingPlace n 12 = 10 ^ t := rfl
        rw [this, ht, ten_pow_eight]
      have hwin := prefix_window hT hn hval
      have hnlo : 1200000000 ≤ n := by
        have : 12 * leadingPlace n 12 ≤ n := hwin.2.1
        simpa [hplace] using this
      have hnhi : n < 1300000000 := by
        have : n < (12 + 1) * leadingPlace n 12 := hwin.2.2
        simpa [hplace] using this
      let m := maxBlockCount (b :: rest) 12
      have hsplit : n = m * Nat.factorial 12 + remainderSum (b :: rest) 12 := by
        simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 12
      have hRle : remainderSum (b :: rest) 12 ≤ 159667200 := by
        have hbound := remainder_le_tight_packed hM3 hT hn hL hval
        have ht' : digitLength n - digitLength 12 = 8 := by simpa [t] using ht
        simpa [ht', tight_packed_twelve_eight] using hbound
      have hRge : 100000000 ≤ remainderSum (b :: rest) 12 := by
        simpa [hplace] using hR
      by_cases hm1 : m = 1
      · have hnle : n ≤ 638668800 := by
          have : n = 479001600 + remainderSum (b :: rest) 12 := by
            simpa [hm1, factorial_twelve] using hsplit
          omega
        omega
      · by_cases hm2 : m = 2
        · have hnle : n ≤ 1117670400 := by
            have : n = 958003200 + remainderSum (b :: rest) 12 := by
              simpa [hm2, factorial_twelve] using hsplit
            omega
          omega
        · have hm3 : 3 ≤ m := by
            have : 1 ≤ m := maxBlockCount_pos hval
            omega
          have hnbig : 1537004800 ≤ n := by
            have hmul : 3 * Nat.factorial 12 ≤ m * Nat.factorial 12 :=
              Nat.mul_le_mul_right _ hm3
            have : 3 * 479001600 + 100000000 ≤ n := by
              have : 3 * Nat.factorial 12 + 100000000 ≤
                  m * Nat.factorial 12 + remainderSum (b :: rest) 12 :=
                Nat.add_le_add hmul hRge
              simpa [factorial_twelve, hsplit] using this
            simpa using this
          omega

end A182478
