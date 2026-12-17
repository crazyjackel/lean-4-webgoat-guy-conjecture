import Project.Workspace.LeadingLargest.MiddleBandTight.Basic

/-!
# Leading values `8` through `10`

Large remainders cannot reach the trailing place value for leading values
`8`, `9`, and `10`.
-/

namespace A182478

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- For leading value `8`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_eight {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 8)
    (hR : leadingPlace n 8 ≤ remainderSum (b :: rest) 8) : False := by
  let t := digitLength n - digitLength 8
  have hM : 2 ≤ 8 := by decide
  have hDlen := digitLength_eq_leading_add_tail hT hn hval
  have htailLo := tail_length_ge_factorial_digits (by decide : 1 ≤ 8) hT hS hn hval
  have ht4 : 4 ≤ t := by
    have : digitLength (Nat.factorial 8) - digitLength 8 ≤ t := by
      simpa [t] using htailLo
    simpa [digitLength_factorial_eight, digitLength_eight] using this
  by_cases ht5 : 5 ≤ t
  · have hgap := size_gap_eight t ht5
    have hD : digitLength n = t + 1 := by
      simpa [digitLength_eight, t, Nat.add_comm] using hDlen
    have hbig : digitLength n * Nat.factorial 8 < 8 * leadingPlace n 8 := by
      have hplace : leadingPlace n 8 = 10 ^ t := rfl
      simpa [hD, factorial_eight, hplace, Nat.mul_comm] using hgap
    exact false_of_window_gt_digit_factorial hT hS hL hval hn hbig
  · have ht : t = 4 := by omega
    have hplace : leadingPlace n 8 = 10000 := by
      simp [leadingPlace, t] at ht ⊢
      simp [ht]
    have hwin := prefix_window hT hn hval
    have hnlo : 80000 ≤ n := by
      have : 8 * leadingPlace n 8 ≤ n := hwin.2.1
      simpa [hplace] using this
    have hnhi : n < 90000 := by
      have : n < (8 + 1) * leadingPlace n 8 := hwin.2.2
      simpa [hplace] using this
    let m := maxBlockCount (b :: rest) 8
    have hmpos : 1 ≤ m := maxBlockCount_pos hval
    have hsplit : n = m * Nat.factorial 8 + remainderSum (b :: rest) 8 := by
      simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 8
    have hRle : remainderSum (b :: rest) 8 ≤ 20160 := by
      have hbound := remainder_le_tail_mul hM hT hn hL hval
      have ht' : digitLength n - digitLength 8 = 4 := by simpa [t] using ht
      have : remainderSum (b :: rest) 8 ≤ 4 * Nat.factorial 7 := by
        simpa [ht'] using hbound
      simpa [factorial_seven] using this
    have hRge : 10000 ≤ remainderSum (b :: rest) 8 := by
      simpa [hplace] using hR
    by_cases hm1 : m = 1
    · have hnle : n ≤ 60480 := by
        have : n = 40320 + remainderSum (b :: rest) 8 := by
          simpa [hm1, factorial_eight] using hsplit
        omega
      omega
    · have hm2 : 2 ≤ m := by omega
      have hnbig : 90640 ≤ n := by
        have hmul : 2 * Nat.factorial 8 ≤ m * Nat.factorial 8 :=
          Nat.mul_le_mul_right _ hm2
        have : 2 * 40320 + 10000 ≤ n := by
          have : 2 * Nat.factorial 8 + 10000 ≤ m * Nat.factorial 8 + remainderSum (b :: rest) 8 :=
            Nat.add_le_add hmul hRge
          simpa [factorial_eight, hsplit] using this
        simpa using this
      omega

/-- For leading value `9`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_nine {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 9)
    (hR : leadingPlace n 9 ≤ remainderSum (b :: rest) 9) : False := by
  let t := digitLength n - digitLength 9
  have hM : 2 ≤ 9 := by decide
  have hDlen := digitLength_eq_leading_add_tail hT hn hval
  have htailLo := tail_length_ge_factorial_digits (by decide : 1 ≤ 9) hT hS hn hval
  have ht5 : 5 ≤ t := by
    have : digitLength (Nat.factorial 9) - digitLength 9 ≤ t := by
      simpa [t] using htailLo
    simpa [digitLength_factorial_nine, digitLength_nine] using this
  by_cases ht6 : 6 ≤ t
  · have hgap := size_gap_nine t ht6
    have hD : digitLength n = t + 1 := by
      simpa [digitLength_nine, t, Nat.add_comm] using hDlen
    have hbig : digitLength n * Nat.factorial 9 < 9 * leadingPlace n 9 := by
      have hplace : leadingPlace n 9 = 10 ^ t := rfl
      simpa [hD, factorial_nine, hplace, Nat.mul_comm] using hgap
    exact false_of_window_gt_digit_factorial hT hS hL hval hn hbig
  · have ht : t = 5 := by omega
    have hplace : leadingPlace n 9 = 100000 := by
      have : leadingPlace n 9 = 10 ^ t := rfl
      rw [this, ht, ten_pow_five]
    have hwin := prefix_window hT hn hval
    have hnlo : 900000 ≤ n := by
      have : 9 * leadingPlace n 9 ≤ n := hwin.2.1
      simpa [hplace] using this
    have hnhi : n < 1000000 := by
      have : n < (9 + 1) * leadingPlace n 9 := hwin.2.2
      simpa [hplace] using this
    let m := maxBlockCount (b :: rest) 9
    have hmpos : 1 ≤ m := maxBlockCount_pos hval
    have hsplit : n = m * Nat.factorial 9 + remainderSum (b :: rest) 9 := by
      simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 9
    have hRle : remainderSum (b :: rest) 9 ≤ 201600 := by
      have hbound := remainder_le_tail_mul hM hT hn hL hval
      have ht' : digitLength n - digitLength 9 = 5 := by simpa [t] using ht
      have : remainderSum (b :: rest) 9 ≤ 5 * Nat.factorial 8 := by
        simpa [ht'] using hbound
      simpa [factorial_eight] using this
    have hRge : 100000 ≤ remainderSum (b :: rest) 9 := by
      simpa [hplace] using hR
    by_cases hm1 : m = 1
    · have hnle : n ≤ 564480 := by
        have : n = 362880 + remainderSum (b :: rest) 9 := by
          simpa [hm1, factorial_nine] using hsplit
        omega
      omega
    · by_cases hm2 : m = 2
      · have hdiff : 174240 ≤ remainderSum (b :: rest) 9 := by
          have hge : 9 * leadingPlace n 9 ≤ n := hwin.2.1
          have hReq : remainderSum (b :: rest) 9 = n - 2 * Nat.factorial 9 := by
            have : n = 2 * Nat.factorial 9 + remainderSum (b :: rest) 9 := by
              simpa [hm2] using hsplit
            omega
          have : 9 * leadingPlace n 9 - 2 * Nat.factorial 9 ≤ remainderSum (b :: rest) 9 := by
            rw [hReq]
            exact Nat.sub_le_sub_right hge _
          have hcalc : 9 * leadingPlace n 9 - 2 * Nat.factorial 9 = 174240 := by
            rw [hplace, factorial_nine]
          simpa [hcalc] using this
        have hRavail : remainderSum (b :: rest) 9 ≤ 161280 := by
          have hbound := remainder_le_available_mul hM hT hn hL hval
          have ht' : digitLength n - digitLength 9 = 5 := by simpa [t] using ht
          have hm' : maxBlockCount (b :: rest) 9 = 2 := by simpa [m] using hm2
          have : remainderSum (b :: rest) 9 ≤
              (5 - (2 - 1) * digitLength 9) * Nat.factorial 8 := by
            simpa [ht', hm'] using hbound
          have : remainderSum (b :: rest) 9 ≤ 4 * 40320 := by
            simpa [digitLength_nine, factorial_eight] using this
          simpa using this
        omega
      · have hm3 : 3 ≤ m := by omega
        have hnbig : 1188640 ≤ n := by
          have hmul : 3 * Nat.factorial 9 ≤ m * Nat.factorial 9 :=
            Nat.mul_le_mul_right _ hm3
          have : 3 * 362880 + 100000 ≤ n := by
            have : 3 * Nat.factorial 9 + 100000 ≤
                m * Nat.factorial 9 + remainderSum (b :: rest) 9 :=
              Nat.add_le_add hmul hRge
            simpa [factorial_nine, hsplit] using this
          simpa using this
        omega

theorem tight_packed_ten_six : tightPackedRemainderBound 10 6 = 2177280 := by
  have hd : digitLength 9 = 1 := digitLength_nine
  simp [tightPackedRemainderBound, hd, factorial_nine]

/-- For leading value `10`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_ten {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 10)
    (hR : leadingPlace n 10 ≤ remainderSum (b :: rest) 10) : False := by
  let t := digitLength n - digitLength 10
  have hM : 2 ≤ 10 := by decide
  have hM3 : 3 ≤ 10 := by decide
  have hDlen := digitLength_eq_leading_add_tail hT hn hval
  have htailLo := tail_length_ge_factorial_digits (by decide : 1 ≤ 10) hT hS hn hval
  have ht5 : 5 ≤ t := by
    have : digitLength (Nat.factorial 10) - digitLength 10 ≤ t := by
      simpa [t] using htailLo
    simpa [digitLength_factorial_ten, digitLength_ten_eq] using this
  by_cases ht7 : 7 ≤ t
  · have hgap := size_gap_ten t ht7
    have hD : digitLength n = t + 2 := by
      simpa [digitLength_ten_eq, t, Nat.add_comm] using hDlen
    have hbig : digitLength n * Nat.factorial 10 < 10 * leadingPlace n 10 := by
      have hplace : leadingPlace n 10 = 10 ^ t := rfl
      simpa [hD, factorial_ten, hplace, Nat.mul_comm] using hgap
    exact false_of_window_gt_digit_factorial hT hS hL hval hn hbig
  · have htcases : t = 5 ∨ t = 6 := by omega
    rcases htcases with ht | ht
    · have hplace : leadingPlace n 10 = 100000 := by
        have : leadingPlace n 10 = 10 ^ t := rfl
        rw [this, ht, ten_pow_five]
      have hwin : (10 + 1) * leadingPlace n 10 ≤ Nat.factorial 10 := by
        rw [hplace, factorial_ten]
        decide
      exact false_of_factorial_ge_window hT hS hn hval hwin
    · have hplace : leadingPlace n 10 = 1000000 := by
        have : leadingPlace n 10 = 10 ^ t := rfl
        rw [this, ht, ten_pow_six]
      have hwin := prefix_window hT hn hval
      have hnlo : 10000000 ≤ n := by
        have : 10 * leadingPlace n 10 ≤ n := hwin.2.1
        simpa [hplace] using this
      have hnhi : n < 11000000 := by
        have : n < (10 + 1) * leadingPlace n 10 := hwin.2.2
        simpa [hplace] using this
      let m := maxBlockCount (b :: rest) 10
      have hmpos : 1 ≤ m := maxBlockCount_pos hval
      have hsplit : n = m * Nat.factorial 10 + remainderSum (b :: rest) 10 := by
        simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 10
      have hRle : remainderSum (b :: rest) 10 ≤ 2177280 := by
        have hbound := remainder_le_tight_packed hM3 hT hn hL hval
        have ht' : digitLength n - digitLength 10 = 6 := by simpa [t] using ht
        simpa [ht', tight_packed_ten_six] using hbound
      have hRge : 1000000 ≤ remainderSum (b :: rest) 10 := by
        simpa [hplace] using hR
      by_cases hm1 : m = 1
      · have hnle : n ≤ 5806080 := by
          have : n = 3628800 + remainderSum (b :: rest) 10 := by
            simpa [hm1, factorial_ten] using hsplit
          omega
        omega
      · by_cases hm2 : m = 2
        · have hnle : n ≤ 9434880 := by
            have : n = 7257600 + remainderSum (b :: rest) 10 := by
              simpa [hm2, factorial_ten] using hsplit
            omega
          omega
        · have hm3 : 3 ≤ m := by omega
          have hnbig : 11886400 ≤ n := by
            have hmul : 3 * Nat.factorial 10 ≤ m * Nat.factorial 10 :=
              Nat.mul_le_mul_right _ hm3
            have : 3 * 3628800 + 1000000 ≤ n := by
              have : 3 * Nat.factorial 10 + 1000000 ≤
                  m * Nat.factorial 10 + remainderSum (b :: rest) 10 :=
                Nat.add_le_add hmul hRge
              simpa [factorial_ten, hsplit] using this
            simpa using this
          omega

/-- For leading values `8` through `10`, a remainder at least as large as the place value
cannot occur. The predecessor length is one, so the leftover packed term vanishes. -/
theorem large_remainder_impossible_of_leading_eight_to_ten {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM8 : 8 ≤ M) (hM10 : M ≤ 10)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False := by
  have hcases : M = 8 ∨ M = 9 ∨ M = 10 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact large_remainder_impossible_of_leading_eight hT hS hn hL hval hR
  · exact large_remainder_impossible_of_leading_nine hT hS hn hL hval hR
  · exact large_remainder_impossible_of_leading_ten hT hS hn hL hval hR

end A182478
