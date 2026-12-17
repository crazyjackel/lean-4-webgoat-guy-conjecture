import Project.Workspace.LeadingLargest.MiddleBandTight.DigitCount

/-!
# Leading value `13`

Large remainders cannot reach the trailing place value for leading value `13`.
-/

namespace A182478

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem size_gap_thirteen : ∀ t, 10 ≤ t → (t + 2) * 6227020800 < 13 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_ten]
    exact (by norm_num : (10 + 2) * 6227020800 < 13 * 10000000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 2) * 6227020800 = (t + 2) * 6227020800 + 6227020800 := by
      have : t + 1 + 2 = Nat.succ (t + 2) := by omega
      rw [this, Nat.succ_mul]
    have hle : (t + 2) * 6227020800 ≤ 13 * 10 ^ t - 1 := Nat.le_pred_of_lt ih
    have hbound : (t + 1 + 2) * 6227020800 ≤ 13 * 10 ^ t + 6227020799 := by
      rw [hstep]
      have : (t + 2) * 6227020800 + 6227020800 ≤ 13 * 10 ^ t - 1 + 6227020800 :=
        Nat.add_le_add_right hle _
      have hsimp : 13 * 10 ^ t - 1 + 6227020800 = 13 * 10 ^ t + 6227020799 := by
        omega
      exact le_trans this (le_of_eq hsimp)
    have hpowge : 10 ^ 10 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 6227020799 < 117 * 10 ^ t := by
      have hmul : 117 * 10 ^ 10 ≤ 117 * 10 ^ t := Nat.mul_le_mul_left 117 hpowge
      have hbase : 6227020799 < 117 * 10 ^ 10 := by
        rw [ten_pow_ten]
        exact (by norm_num : 6227020799 < 117 * 10000000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 13 * 10 ^ t * 10 = 13 * 10 ^ t + 117 * 10 ^ t := by
      ring
    have hgap : 13 * 10 ^ t + 6227020799 < 13 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 2) * 6227020800 < 13 * 10 ^ (t + 1) := by
      have hrw : 13 * 10 ^ (t + 1) = 13 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    exact hlt

theorem tight_packed_thirteen_nine : tightPackedRemainderBound 13 9 = 1955923200 := by
  have hd : digitLength 12 = 2 := digitLength_twelve
  simp [tightPackedRemainderBound, hd, factorial_twelve, factorial_eleven]

theorem digitCount_one_le_three_of_thirteen_candidate {n : ℕ}
    (h : n = 13891046400 ∨ n = 13891046401 ∨ n = 13891046402 ∨ n = 13891046406 ∨
      n = 13891046424 ∨ n = 13891046520 ∨ n = 13891047120 ∨ n = 13891051440 ∨
      n = 13891086720 ∨ n = 13891409280) :
    digitCount 1 (decimalDigits n) ≤ 3 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem thirteen_candidate_of_small_factorial {v : ℕ} (hv : v ≤ 9) :
    13891046400 + Nat.factorial v = 13891046400 ∨
      13891046400 + Nat.factorial v = 13891046401 ∨
      13891046400 + Nat.factorial v = 13891046402 ∨
      13891046400 + Nat.factorial v = 13891046406 ∨
      13891046400 + Nat.factorial v = 13891046424 ∨
      13891046400 + Nat.factorial v = 13891046520 ∨
      13891046400 + Nat.factorial v = 13891047120 ∨
      13891046400 + Nat.factorial v = 13891051440 ∨
      13891046400 + Nat.factorial v = 13891086720 ∨
      13891046400 + Nat.factorial v = 13891409280 := by
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by
    omega
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · right; left; decide
  · right; left; decide
  · right; right; left; decide
  · right; right; right; left; decide
  · right; right; right; right; left; decide
  · right; right; right; right; right; left; decide
  · right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; right; left; decide
  · right; right; right; right; right; right; right; right; right; decide

/-- For leading value `13`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_thirteen {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 13)
    (hR : leadingPlace n 13 ≤ remainderSum (b :: rest) 13) : False := by
  let t := digitLength n - digitLength 13
  have hM3 : 3 ≤ 13 := by decide
  have hDlen := digitLength_eq_leading_add_tail hT hn hval
  have htailLo := tail_length_ge_factorial_digits (by decide : 1 ≤ 13) hT hS hn hval
  have ht8 : 8 ≤ t := by
    have : digitLength (Nat.factorial 13) - digitLength 13 ≤ t := by
      simpa [t] using htailLo
    simpa [digitLength_factorial_thirteen, digitLength_thirteen] using this
  by_cases ht10 : 10 ≤ t
  · have hgap := size_gap_thirteen t ht10
    have hD : digitLength n = t + 2 := by
      simpa [digitLength_thirteen, t, Nat.add_comm] using hDlen
    have hbig : digitLength n * Nat.factorial 13 < 13 * leadingPlace n 13 := by
      have hplace : leadingPlace n 13 = 10 ^ t := rfl
      simpa [hD, factorial_thirteen, hplace, Nat.mul_comm] using hgap
    exact false_of_window_gt_digit_factorial hT hS hL hval hn hbig
  · have htcases : t = 8 ∨ t = 9 := by omega
    rcases htcases with ht | ht
    · have hplace : leadingPlace n 13 = 100000000 := by
        have : leadingPlace n 13 = 10 ^ t := rfl
        rw [this, ht, ten_pow_eight]
      have hwin : (13 + 1) * leadingPlace n 13 ≤ Nat.factorial 13 := by
        rw [hplace, factorial_thirteen]
        norm_num
      exact false_of_factorial_ge_window hT hS hn hval hwin
    · have hplace : leadingPlace n 13 = 1000000000 := by
        have : leadingPlace n 13 = 10 ^ t := rfl
        rw [this, ht, ten_pow_nine]
      have hwin := prefix_window hT hn hval
      have hnlo : 13000000000 ≤ n := by
        have : 13 * leadingPlace n 13 ≤ n := hwin.2.1
        simpa [hplace] using this
      have hnhi : n < 14000000000 := by
        have : n < (13 + 1) * leadingPlace n 13 := hwin.2.2
        simpa [hplace] using this
      have hD : digitLength n = 11 := by
        have : digitLength n = digitLength 13 + t := by
          simpa [t, Nat.add_comm] using hDlen
        simpa [digitLength_thirteen, ht] using this
      let m := maxBlockCount (b :: rest) 13
      have hmpos : 1 ≤ m := maxBlockCount_pos hval
      have hsplit : n = m * Nat.factorial 13 + remainderSum (b :: rest) 13 := by
        simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 13
      have hRle : remainderSum (b :: rest) 13 ≤ 1955923200 := by
        have hbound := remainder_le_tight_packed hM3 hT hn hL hval
        have ht' : digitLength n - digitLength 13 = 9 := by simpa [t] using ht
        simpa [ht', tight_packed_thirteen_nine] using hbound
      have hRge : 1000000000 ≤ remainderSum (b :: rest) 13 := by
        simpa [hplace] using hR
      by_cases hm1 : m = 1
      · have hnle : n ≤ 8182944000 := by
          have : n = 6227020800 + remainderSum (b :: rest) 13 := by
            simpa [hm1, factorial_thirteen] using hsplit
          omega
        omega
      · by_cases hm2 : m = 2
        · let pred := (b :: rest).filter fun c => decide (blockValue c = 12)
          let low := (b :: rest).filter fun c =>
            decide (blockValue c ≠ 13 ∧ blockValue c ≠ 12)
          let same := (b :: rest).filter fun c => decide (blockValue c = 13)
          have hsameLen : same.length = 2 := by
            simpa [same, maxBlockCount, m] using hm2
          have hblocks : ∀ c ∈ b :: rest, IsBlock c := hT.2.1
          have hdigits : ∀ c ∈ b :: rest, ∀ x ∈ c, x < 10 := fun c hc => (hblocks c hc).2
          have hlenTotal : ((b :: rest).map List.length).sum = 11 := by
            rw [sum_lengths_eq_flatten_length, hT.2.2]
            simpa [digitLength] using hD
          have hsplitLen := sum_lengths_eq_thirteen_split (b :: rest)
          have hsameGe : 4 ≤ (same.map List.length).sum := by
            have hge : ∀ c ∈ same, 2 ≤ c.length := by
              intro c hc
              have hmem : c ∈ b :: rest := (List.mem_filter.mp hc).1
              have hv : blockValue c = 13 := of_decide_eq_true (List.mem_filter.mp hc).2
              exact length_ge_two_of_value_thirteen (hdigits c hmem) hv
            have := length_mul_le_sum_lengths hge
            simpa [hsameLen] using this
          have hpredGe : pred.length * 2 ≤ (pred.map List.length).sum := by
            refine length_mul_le_sum_lengths ?_
            intro c hc
            have hmem : c ∈ b :: rest := (List.mem_filter.mp hc).1
            have hv : blockValue c = 12 := of_decide_eq_true (List.mem_filter.mp hc).2
            exact length_ge_two_of_value_twelve (hdigits c hmem) hv
          have hlowLen :
              (low.map List.length).sum =
                11 - (same.map List.length).sum - (pred.map List.length).sum := by
            have := hsplitLen
            simp [same, pred, low] at this
            omega
          have hremSplit := remainderSum_split_pred (bs := b :: rest) (M := 13) (by decide)
          have hpredSum := pred_factorial_sum (bs := b :: rest) (M := 13)
          have hremEq :
              remainderSum (b :: rest) 13 =
                pred.length * Nat.factorial 12 + (low.map blockFactorial).sum := by
            rw [hremSplit, hpredSum]
            simp [pred, low]
          have hlowVal : ∀ c ∈ low, blockValue c ≤ 11 := by
            intro c hc
            have hmem : c ∈ b :: rest := (List.mem_filter.mp hc).1
            have hboth : blockValue c ≠ 13 ∧ blockValue c ≠ 12 :=
              of_decide_eq_true (List.mem_filter.mp hc).2
            have hle : blockValue c ≤ 13 := by
              have := blockValue_le_of_leading_largest hL (by decide : 2 ≤ blockValue b) hmem
              simpa [hval] using this
            omega
          have hlowBlocks : ∀ c ∈ low, IsBlock c := fun c hc =>
            hblocks c (List.mem_filter.mp hc).1
          have hlowBound :
              (low.map blockFactorial).sum ≤ (low.map List.length).sum * 39916800 := by
            have hne : ∀ c ∈ low, c ≠ [] := fun c hc => (hlowBlocks c hc).1
            have hcount := length_le_sum_lengths hne
            have hsum : (low.map blockFactorial).sum ≤ low.length * 39916800 := by
              refine sum_map_le_length_mul low blockFactorial 39916800 ?_
              intro c hc
              exact factorial_le_eleven_of_value_le (hlowVal c hc)
            exact le_trans hsum (Nat.mul_le_mul_right _ hcount)
          have hk : pred.length ≤ 3 := by
            by_contra hgt
            have hk4 : 4 ≤ pred.length := by omega
            have hpred8 : 8 ≤ (pred.map List.length).sum := by
              have : 4 * 2 ≤ pred.length * 2 := Nat.mul_le_mul_right 2 hk4
              exact le_trans this hpredGe
            have : 12 ≤ ((b :: rest).map List.length).sum := by
              have := hsplitLen
              simp [same, pred, low] at this
              omega
            omega
          by_cases hk0 : pred.length = 0
          · have hlowLen7 : (low.map List.length).sum ≤ 7 := by omega
            have hlowLe : (low.map blockFactorial).sum ≤ 279417600 := by
              have : (low.map List.length).sum * 39916800 ≤ 7 * 39916800 :=
                Nat.mul_le_mul_right _ hlowLen7
              have := le_trans hlowBound this
              simpa using this
            have hRsmall : remainderSum (b :: rest) 13 ≤ 279417600 := by
              rw [hremEq, hk0]
              simpa using hlowLe
            omega
          · by_cases hk1 : pred.length = 1
            · have hlowLen5 : (low.map List.length).sum ≤ 5 := by omega
              have hlowLe : (low.map blockFactorial).sum ≤ 199584000 := by
                have : (low.map List.length).sum * 39916800 ≤ 5 * 39916800 :=
                  Nat.mul_le_mul_right _ hlowLen5
                have := le_trans hlowBound this
                simpa using this
              have hRsmall : remainderSum (b :: rest) 13 ≤ 678585600 := by
                rw [hremEq, hk1, factorial_twelve]
                omega
              omega
            · by_cases hk2 : pred.length = 2
              · have hlowLen3 : (low.map List.length).sum ≤ 3 := by omega
                have hlowLe : (low.map blockFactorial).sum ≤ 39916800 + 362880 :=
                  factorial_sum_le_of_length_le_three hlowBlocks hlowVal hlowLen3
                have hRsmall : remainderSum (b :: rest) 13 ≤ 998282880 := by
                  rw [hremEq, hk2, factorial_twelve]
                  omega
                omega
              · have hk3 : pred.length = 3 := by omega
                have hlowLen1 : (low.map List.length).sum ≤ 1 := by omega
                have hbase : 2 * Nat.factorial 13 + 3 * Nat.factorial 12 = 13891046400 := by
                  rw [factorial_thirteen, factorial_twelve]
                  norm_num
                have hnEq :
                    n = 13891046400 + (low.map blockFactorial).sum := by
                  have : n = 2 * Nat.factorial 13 + remainderSum (b :: rest) 13 := by
                    simpa [hm2] using hsplit
                  rw [this, hremEq, hk3]
                  omega
                have hcountGe :
                    5 ≤ digitCount 1 (b :: rest).flatten := by
                  have hge := digitCount_flatten_ge_twelve_thirteen
                    (bs := b :: rest) hdigits
                  have hlen := length_eq_thirteen_twelve_other (b :: rest)
                  have hsame' : ((b :: rest).filter fun c =>
                      decide (blockValue c = 13)).length = 2 := hsameLen
                  have : ((b :: rest).filter fun c =>
                      decide (blockValue c = 12 ∨ blockValue c = 13)).length = 5 := by
                    rw [hlen, hsame']
                    simp [pred] at hk3
                    omega
                  simpa [this] using hge
                have hflat : (b :: rest).flatten = decimalDigits n := hT.2.2
                have hsmall : digitCount 1 (decimalDigits n) ≤ 3 := by
                  by_cases hlow0 : (low.map List.length).sum = 0
                  · have hlowNil : low = [] := by
                      by_contra hne
                      have hne' : ∀ c ∈ low, c ≠ [] := fun c hc => (hlowBlocks c hc).1
                      have hpos : 1 ≤ low.length :=
                        Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
                      have hcount := length_le_sum_lengths hne'
                      omega
                    have hsum0 : (low.map blockFactorial).sum = 0 := by
                      simp [hlowNil]
                    have : n = 13891046400 := by
                      rw [hnEq, hsum0]
                    rw [this]
                    exact digitCount_one_le_three_of_thirteen_candidate (Or.inl rfl)
                  · have hlow1 : (low.map List.length).sum = 1 := by omega
                    have hne' : ∀ c ∈ low, c ≠ [] := fun c hc => (hlowBlocks c hc).1
                    have hcount := length_le_sum_lengths hne'
                    have hlenone : low.length = 1 := by
                      have : low.length ≤ 1 := le_trans hcount (le_of_eq hlow1)
                      have hpos : 1 ≤ low.length := by
                        by_contra h0
                        have : low.length = 0 := by omega
                        have : low = [] := List.length_eq_zero_iff.mp this
                        have : (low.map List.length).sum = 0 := by simp [this]
                        omega
                      omega
                    obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlenone
                    have hdmem : d ∈ low := by
                      rw [hd]
                      simp
                    have hdlen : d.length = 1 := by
                      have : d.length = (low.map List.length).sum := by
                        rw [hd]
                        simp
                      omega
                    have hv9 : blockValue d ≤ 9 :=
                      blockValue_le_nine_of_length_one hdlen (hlowBlocks d hdmem).2
                    have hsumv : (low.map blockFactorial).sum = Nat.factorial (blockValue d) := by
                      rw [hd]
                      simp [blockFactorial]
                    have hcand := thirteen_candidate_of_small_factorial hv9
                    have hnCand :
                        n = 13891046400 ∨ n = 13891046401 ∨ n = 13891046402 ∨
                          n = 13891046406 ∨ n = 13891046424 ∨ n = 13891046520 ∨
                          n = 13891047120 ∨ n = 13891051440 ∨ n = 13891086720 ∨
                          n = 13891409280 := by
                      rw [hnEq, hsumv]
                      exact hcand
                    exact digitCount_one_le_three_of_thirteen_candidate hnCand
                have hgeN : 5 ≤ digitCount 1 (decimalDigits n) := by
                  simpa [hflat] using hcountGe
                omega
        · have hm3 : 3 ≤ m := by omega
          have hnbig : 19681062400 ≤ n := by
            have hmul : 3 * Nat.factorial 13 ≤ m * Nat.factorial 13 :=
              Nat.mul_le_mul_right _ hm3
            have : 3 * 6227020800 + 1000000000 ≤ n := by
              have : 3 * Nat.factorial 13 + 1000000000 ≤
                  m * Nat.factorial 13 + remainderSum (b :: rest) 13 :=
                Nat.add_le_add hmul hRge
              simpa [factorial_thirteen, hsplit] using this
            simpa using this
          omega


end A182478
