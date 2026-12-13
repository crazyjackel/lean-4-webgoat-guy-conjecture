import Project.A182478.LargeRemainder
import Project.A182478.NonPalindromicLeading

/-!
# Middle-band large remainders

Comparison lemmas for the remaining middle-band remainder, and the exclusion
of large remainders for leading values at least `8`.
-/

namespace A182478

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem factorial_eight : Nat.factorial 8 = 40320 := by decide

theorem factorial_nine : Nat.factorial 9 = 362880 := by decide

theorem factorial_ten : Nat.factorial 10 = 3628800 := by decide

theorem factorial_eleven : Nat.factorial 11 = 39916800 := by decide

theorem factorial_twelve : Nat.factorial 12 = 479001600 := by decide

theorem factorial_thirteen : Nat.factorial 13 = 6227020800 := by decide

theorem digitLength_eight : digitLength 8 = 1 := by decide

theorem digitLength_nine : digitLength 9 = 1 := by decide

theorem digitLength_ten_eq : digitLength 10 = 2 := by decide

theorem digitLength_eleven : digitLength 11 = 2 := by decide

theorem digitLength_twelve : digitLength 12 = 2 := by decide

theorem digitLength_thirteen : digitLength 13 = 2 := by decide

theorem digitLength_factorial_eight : digitLength (Nat.factorial 8) = 5 := by decide

theorem digitLength_factorial_nine : digitLength (Nat.factorial 9) = 6 := by decide

theorem digitLength_factorial_ten : digitLength (Nat.factorial 10) = 7 := by decide

theorem digitLength_factorial_eleven : digitLength (Nat.factorial 11) = 8 := by decide

theorem digitLength_factorial_twelve : digitLength (Nat.factorial 12) = 9 := by decide

theorem digitLength_factorial_thirteen : digitLength (Nat.factorial 13) = 10 := by decide

theorem digitLength_seven_pred : digitLength 7 = 1 := by decide

theorem digitLength_eight_pred : digitLength 8 = 1 := by decide

theorem digitLength_nine_pred : digitLength 9 = 1 := by decide

/-- The digit length of a leading-value witness is the leading length plus the tail length. -/
theorem digitLength_eq_leading_add_tail {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M) :
    digitLength n = digitLength M + (digitLength n - digitLength M) := by
  have hlen : b.length = digitLength M := leading_block_length_eq_digitLength hT hn hval
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  have hD : digitLength n = b.length + rest.flatten.length := by
    simp [digitLength, ← hflat]
  have htail := trailing_flatten_length hT hn hval
  omega

/-- A leading-largest witness cannot sit in a prefix window above its digit-length factorial bound. -/
theorem false_of_window_gt_digit_factorial {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hn : n ≠ 0)
    (hbig : digitLength n * Nat.factorial M < M * leadingPlace n M) : False := by
  have hle : n ≤ digitLength n * Nat.factorial M := leading_sum_le hT hS hL hval
  have hge : M * leadingPlace n M ≤ n := (prefix_window hT hn hval).2.1
  exact (Nat.not_lt_of_ge (le_trans hge hle)) hbig

theorem ten_pow_five : 10 ^ 5 = 100000 := by decide

theorem ten_pow_six : 10 ^ 6 = 1000000 := by
  calc
    10 ^ 6 = 10 ^ 5 * 10 := by rw [show 6 = 5 + 1 from rfl, Nat.pow_succ]
    _ = 100000 * 10 := by rw [ten_pow_five]
    _ = 1000000 := by decide

theorem ten_pow_seven : 10 ^ 7 = 10000000 := by
  calc
    10 ^ 7 = 10 ^ 6 * 10 := by rw [show 7 = 6 + 1 from rfl, Nat.pow_succ]
    _ = 1000000 * 10 := by rw [ten_pow_six]
    _ = 10000000 := by decide

theorem ten_pow_eight : 10 ^ 8 = 100000000 := by
  calc
    10 ^ 8 = 10 ^ 7 * 10 := by rw [show 8 = 7 + 1 from rfl, Nat.pow_succ]
    _ = 10000000 * 10 := by rw [ten_pow_seven]
    _ = 100000000 := by decide

theorem ten_pow_nine : 10 ^ 9 = 1000000000 := by
  calc
    10 ^ 9 = 10 ^ 8 * 10 := by rw [show 9 = 8 + 1 from rfl, Nat.pow_succ]
    _ = 100000000 * 10 := by rw [ten_pow_eight]
    _ = 1000000000 := by decide

theorem ten_pow_ten : 10 ^ 10 = 10000000000 := by
  calc
    10 ^ 10 = 10 ^ 9 * 10 := by rw [show 10 = 9 + 1 from rfl, Nat.pow_succ]
    _ = 1000000000 * 10 := by rw [ten_pow_nine]
    _ = 10000000000 := by decide

theorem size_gap_eight : ∀ t, 5 ≤ t → (t + 1) * 40320 < 8 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hstep : (t + 1 + 1) * 40320 = (t + 1) * 40320 + 40320 := Nat.succ_mul _ _
    have hsucc : (t + 1) * 40320 + 1 ≤ 8 * 10 ^ t := Nat.succ_le_of_lt ih
    have hbound : (t + 1 + 1) * 40320 ≤ 8 * 10 ^ t + 40319 := by
      rw [hstep]
      exact Nat.add_le_add_right (Nat.le_of_succ_le_succ (by
        simpa [Nat.succ_eq_add_one] using hsucc)) 40319
    have hpowge : 10 ^ 5 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 40319 < 72 * 10 ^ t := by
      have hmul : 72 * 10 ^ 5 ≤ 72 * 10 ^ t := Nat.mul_le_mul_left 72 hpowge
      have hbase : 40319 < 72 * 10 ^ 5 := by decide
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 8 * 10 ^ t * 10 = 8 * 10 ^ t + 72 * 10 ^ t := by
      ring
    have hgap : 8 * 10 ^ t + 40319 < 8 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 1) * 40320 < 8 * 10 ^ (t + 1) := by
      have hrw : 8 * 10 ^ (t + 1) = 8 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    simpa [Nat.add_assoc] using hlt

theorem size_gap_nine : ∀ t, 6 ≤ t → (t + 1) * 362880 < 9 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_six]
    exact (by decide : (6 + 1) * 362880 < 9 * 1000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 1) * 362880 = (t + 1) * 362880 + 362880 := Nat.succ_mul _ _
    have hsucc : (t + 1) * 362880 + 1 ≤ 9 * 10 ^ t := Nat.succ_le_of_lt ih
    have hbound : (t + 1 + 1) * 362880 ≤ 9 * 10 ^ t + 362879 := by
      rw [hstep]
      exact Nat.add_le_add_right (Nat.le_of_succ_le_succ (by
        simpa [Nat.succ_eq_add_one] using hsucc)) 362879
    have hpowge : 10 ^ 6 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 362879 < 81 * 10 ^ t := by
      have hmul : 81 * 10 ^ 6 ≤ 81 * 10 ^ t := Nat.mul_le_mul_left 81 hpowge
      have hbase : 362879 < 81 * 10 ^ 6 := by
        rw [ten_pow_six]
        exact (by decide : 362879 < 81 * 1000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 9 * 10 ^ t * 10 = 9 * 10 ^ t + 81 * 10 ^ t := by
      ring
    have hgap : 9 * 10 ^ t + 362879 < 9 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 1) * 362880 < 9 * 10 ^ (t + 1) := by
      have hrw : 9 * 10 ^ (t + 1) = 9 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    simpa [Nat.add_assoc] using hlt

theorem size_gap_ten : ∀ t, 7 ≤ t → (t + 2) * 3628800 < 10 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_seven]
    exact (by norm_num : (7 + 2) * 3628800 < 10 * 10000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 2) * 3628800 = (t + 2) * 3628800 + 3628800 := by
      have : t + 1 + 2 = Nat.succ (t + 2) := by omega
      rw [this, Nat.succ_mul]
    have hle : (t + 2) * 3628800 ≤ 10 * 10 ^ t - 1 := Nat.le_pred_of_lt ih
    have hbound : (t + 1 + 2) * 3628800 ≤ 10 * 10 ^ t + 3628799 := by
      rw [hstep]
      have : (t + 2) * 3628800 + 3628800 ≤ 10 * 10 ^ t - 1 + 3628800 :=
        Nat.add_le_add_right hle _
      have hsimp : 10 * 10 ^ t - 1 + 3628800 = 10 * 10 ^ t + 3628799 := by
        omega
      exact le_trans this (le_of_eq hsimp)
    have hpowge : 10 ^ 7 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 3628799 < 90 * 10 ^ t := by
      have hmul : 90 * 10 ^ 7 ≤ 90 * 10 ^ t := Nat.mul_le_mul_left 90 hpowge
      have hbase : 3628799 < 90 * 10 ^ 7 := by
        rw [ten_pow_seven]
        exact (by norm_num : 3628799 < 90 * 10000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 10 * 10 ^ t * 10 = 10 * 10 ^ t + 90 * 10 ^ t := by
      ring
    have hgap : 10 * 10 ^ t + 3628799 < 10 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 2) * 3628800 < 10 * 10 ^ (t + 1) := by
      have hrw : 10 * 10 ^ (t + 1) = 10 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    exact hlt

/-- Tail blocks of value `M` are the multiplicity blocks other than the leading block. -/
theorem tail_count_eq_pred {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hval : blockValue b = M) :
    (rest.filter fun c => decide (blockValue c = M)).length =
      maxBlockCount (b :: rest) M - 1 := by
  have hfilter :
      (b :: rest).filter (fun c => decide (blockValue c = M)) =
        b :: rest.filter (fun c => decide (blockValue c = M)) := by
    simp [hval]
  have hm : 1 ≤ maxBlockCount (b :: rest) M := maxBlockCount_pos hval
  simp [maxBlockCount, hfilter]

theorem tail_value_length_ge {M : ℕ} {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hblocks : ∀ c ∈ rest, IsBlock c) :
    (rest.filter fun c => decide (blockValue c = M)).length * digitLength M ≤
      ((rest.filter fun c => decide (blockValue c = M)).map List.length).sum := by
  refine length_mul_le_sum_lengths ?_
  intro c hc
  have hvalc : blockValue c = M := of_decide_eq_true (List.mem_filter.mp hc).2
  have hdigits : ∀ x ∈ c, x < 10 := (hblocks c (List.mem_filter.mp hc).1).2
  have hne : blockValue c ≠ 0 := by
    intro hz
    have : M = 0 := hvalc.symm.trans hz
    omega
  have := block_length_ge_digitLength hdigits hne
  simpa [hvalc] using this

/-- Remainder blocks occupy at most the tail digits left by the extra blocks of value `M`. -/
theorem remainder_count_le_available {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c ≠ M)).length ≤
      digitLength n - digitLength M -
        (maxBlockCount (b :: rest) M - 1) * digitLength M := by
  rw [remainder_filter_cons hval]
  let same := rest.filter fun c => decide (blockValue c = M)
  let rem := rest.filter fun c => decide (blockValue c ≠ M)
  have hblocks : ∀ c ∈ rest, IsBlock c := fun c hc => hT.2.1 c (by simp [hc])
  have hne :=
    filter_blocks_nonempty
      (bs := rest)
      (p := fun c => decide (blockValue c ≠ M))
      hblocks
  have hlen := length_le_sum_lengths hne
  have hsame := tail_value_length_ge (M := M) (rest := rest) hM hblocks
  have hdisj :
      ∀ c,
        decide (blockValue c = M) = true →
          decide (blockValue c ≠ M) = true → False := by
    intro c hp hq
    have hvalc : blockValue c = M := of_decide_eq_true hp
    have hneM : blockValue c ≠ M := of_decide_eq_true hq
    exact hneM hvalc
  have hsum :=
    sum_lengths_two_filters_le rest
      (fun c => decide (blockValue c = M))
      (fun c => decide (blockValue c ≠ M))
      hdisj
  have htail := trailing_flatten_length hT hn hval
  have hcount := tail_count_eq_pred (b := b) (rest := rest) (M := M) hval
  have htotal :
      same.length * digitLength M + rem.length ≤ digitLength n - digitLength M := by
    have hle :
        same.length * digitLength M + rem.length ≤
          (same.map List.length).sum + (rem.map List.length).sum :=
      Nat.add_le_add hsame hlen
    exact le_trans hle (le_trans hsum (le_of_eq htail))
  have hrem : rem.length ≤
      digitLength n - digitLength M - same.length * digitLength M :=
    Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using htotal)
  simpa [same, rem, hcount] using hrem

/-- The remainder is at most the available tail digits times `(M - 1)!`. -/
theorem remainder_le_available_mul {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      (digitLength n - digitLength M -
          (maxBlockCount (b :: rest) M - 1) * digitLength M) *
        Nat.factorial (M - 1) := by
  have hR := remainderSum_le_filter_length hM hL hval
  have hcount := remainder_count_le_available (by omega) hT hn hval
  exact le_trans hR (Nat.mul_le_mul_right _ hcount)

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

/-- Count occurrences of one decimal digit. -/
def digitCount (d : ℕ) (c : List ℕ) : ℕ :=
  (c.filter fun x => decide (x = d)).length

theorem digitCount_append (d : ℕ) (a b : List ℕ) :
    digitCount d (a ++ b) = digitCount d a + digitCount d b := by
  simp [digitCount, List.filter_append]

theorem digitCount_flatten (d : ℕ) (bs : List (List ℕ)) :
    digitCount d bs.flatten = (bs.map (digitCount d)).sum := by
  induction bs with
  | nil => simp [digitCount]
  | cons c cs ih =>
    simp [List.flatten_cons, digitCount_append, ih]

theorem digitCount_replicate_zero (d z : ℕ) (hd : d ≠ 0) :
    digitCount d (List.replicate z 0) = 0 := by
  induction z with
  | zero => simp [digitCount]
  | succ z ih =>
    simp [List.replicate_succ, digitCount, hd.symm]

theorem blockValue_cons_zero (c : List ℕ) :
    blockValue (0 :: c) = blockValue c := by
  simp [blockValue, List.reverse_cons, Nat.ofDigits_append]

theorem blockValue_replicate_zero_append (z : ℕ) (c : List ℕ) :
    blockValue (List.replicate z 0 ++ c) = blockValue c := by
  induction z with
  | zero => simp
  | succ z ih =>
    simp [List.replicate_succ, blockValue_cons_zero, ih]

theorem blockValue_eq_zero_of_all_zero {c : List ℕ}
    (h : ∀ x ∈ c, x = 0) : blockValue c = 0 := by
  induction c with
  | nil => simp [blockValue]
  | cons d ds ih =>
    have hd : d = 0 := h d (by simp)
    have hds : ∀ x ∈ ds, x = 0 := fun x hx => h x (by simp [hx])
    subst hd
    simpa [blockValue_cons_zero] using ih hds

/-- Number of leading zero digits. -/
def leadingZeroCount : List ℕ → ℕ
  | [] => 0
  | d :: ds => if d = 0 then leadingZeroCount ds + 1 else 0

/-- Digits after the leading zeros. -/
def dropLeadingZeros : List ℕ → List ℕ
  | [] => []
  | d :: ds => if d = 0 then dropLeadingZeros ds else d :: ds

theorem leadingZeros_eq_replicate_append (c : List ℕ) :
    c = List.replicate (leadingZeroCount c) 0 ++ dropLeadingZeros c := by
  induction c with
  | nil => simp [leadingZeroCount, dropLeadingZeros]
  | cons d ds ih =>
    by_cases hd : d = 0
    · subst hd
      change 0 :: ds =
        List.replicate (leadingZeroCount ds + 1) 0 ++ dropLeadingZeros ds
      rw [List.replicate_succ, List.cons_append, ← ih]
    · simp [leadingZeroCount, dropLeadingZeros, hd]

theorem dropLeadingZeros_head_ne_zero {c : List ℕ}
    (hne : dropLeadingZeros c ≠ []) :
    ∃ d ds, dropLeadingZeros c = d :: ds ∧ d ≠ 0 := by
  induction c with
  | nil => simp [dropLeadingZeros] at hne
  | cons d ds ih =>
    by_cases hd : d = 0
    · subst hd
      have hne' : dropLeadingZeros ds ≠ [] := by
        simpa [dropLeadingZeros] using hne
      simpa [dropLeadingZeros] using ih hne'
    · refine ⟨d, ds, ?_, hd⟩
      simp [dropLeadingZeros, hd]

theorem block_eq_decimalDigits_of_head_ne_zero {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10)
    (hhead : ∃ d ds, c = d :: ds ∧ d ≠ 0) :
    c = decimalDigits (blockValue c) := by
  obtain ⟨d, ds, hc, hd⟩ := hhead
  have hlt : ∀ x ∈ c.reverse, x < 10 := by
    intro x hx
    exact hdigits x (by simpa using hx)
  have hlast : ∀ hne : c.reverse ≠ [], c.reverse.getLast hne ≠ 0 := by
    intro hne
    have : c.reverse.getLast hne = d := by
      subst hc
      simp
    simpa [this] using hd
  have hdigits' : Nat.digits 10 (Nat.ofDigits 10 c.reverse) = c.reverse :=
    Nat.digits_ofDigits 10 (by decide) c.reverse hlt hlast
  change c = (Nat.digits 10 (blockValue c)).reverse
  rw [show blockValue c = Nat.ofDigits 10 c.reverse from rfl, hdigits', List.reverse_reverse]

/-- A nonzero block is leading zeros followed by the canonical digits of its value. -/
theorem block_eq_zeros_append_decimalDigits {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10)
    (hv : blockValue c ≠ 0) :
    ∃ z, c = List.replicate z 0 ++ decimalDigits (blockValue c) := by
  have hc' : c = List.replicate (leadingZeroCount c) 0 ++ dropLeadingZeros c :=
    leadingZeros_eq_replicate_append c
  have hval : blockValue (dropLeadingZeros c) = blockValue c := by
    have hrep := blockValue_replicate_zero_append (leadingZeroCount c) (dropLeadingZeros c)
    exact hrep.symm.trans (congrArg blockValue hc'.symm)
  have hc'ne : dropLeadingZeros c ≠ [] := by
    intro hnil
    have hall : ∀ x ∈ c, x = 0 := by
      intro x hx
      have hrep : c = List.replicate (leadingZeroCount c) 0 :=
        hc'.trans (by rw [hnil, List.append_nil])
      have hx' : x ∈ List.replicate (leadingZeroCount c) 0 :=
        hrep ▸ hx
      exact List.eq_of_mem_replicate hx'
    exact hv (blockValue_eq_zero_of_all_zero hall)
  have hhead := dropLeadingZeros_head_ne_zero hc'ne
  have hdigits' : ∀ x ∈ dropLeadingZeros c, x < 10 := by
    intro x hx
    have hmem : x ∈ c := by
      rw [hc']
      exact List.mem_append_right _ hx
    exact hdigits x hmem
  have heq := block_eq_decimalDigits_of_head_ne_zero hdigits' hhead
  refine ⟨leadingZeroCount c, ?_⟩
  calc
    c = List.replicate (leadingZeroCount c) 0 ++ dropLeadingZeros c := hc'
    _ = List.replicate (leadingZeroCount c) 0 ++
          decimalDigits (blockValue (dropLeadingZeros c)) :=
        congrArg (List.replicate (leadingZeroCount c) 0 ++ ·) heq
    _ = List.replicate (leadingZeroCount c) 0 ++ decimalDigits (blockValue c) :=
        congrArg (List.replicate (leadingZeroCount c) 0 ++ ·)
          (congrArg decimalDigits hval)

theorem decimalDigits_twelve : decimalDigits 12 = [1, 2] := by
  decide

theorem decimalDigits_thirteen : decimalDigits 13 = [1, 3] := by
  decide

theorem digitCount_one_of_twelve_or_thirteen {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10)
    (hv : blockValue c = 12 ∨ blockValue c = 13) :
    1 ≤ digitCount 1 c := by
  have hvne : blockValue c ≠ 0 := by
    rcases hv with h | h <;> omega
  obtain ⟨z, hz⟩ := block_eq_zeros_append_decimalDigits hdigits hvne
  have hcount : digitCount 1 c =
      digitCount 1 (decimalDigits (blockValue c)) := by
    conv_lhs => rw [hz]
    rw [digitCount_append, digitCount_replicate_zero 1 z (by decide)]
    simp
  rcases hv with h | h
  · rw [hcount, h, decimalDigits_twelve]
    decide
  · rw [hcount, h, decimalDigits_thirteen]
    decide

theorem digitCount_flatten_ge_twelve_thirteen {bs : List (List ℕ)}
    (hdigits : ∀ c ∈ bs, ∀ x ∈ c, x < 10) :
    ((bs.filter fun c => decide (blockValue c = 12 ∨ blockValue c = 13)).length) ≤
      digitCount 1 bs.flatten := by
  induction bs with
  | nil => simp [digitCount]
  | cons c cs ih =>
    have hcs : ∀ d ∈ cs, ∀ x ∈ d, x < 10 := fun d hd => hdigits d (by simp [hd])
    have ih' := ih hcs
    have hc : ∀ x ∈ c, x < 10 := hdigits c (by simp)
    by_cases hv : blockValue c = 12 ∨ blockValue c = 13
    · have hfilter :
          ((c :: cs).filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13)) =
            c :: cs.filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13) := by
        simp [hv]
      rw [hfilter, List.length_cons, List.flatten_cons, digitCount_append]
      have hone := digitCount_one_of_twelve_or_thirteen hc hv
      have := Nat.add_le_add ih' hone
      simpa [Nat.add_comm] using this
    · have hfilter :
          ((c :: cs).filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13)) =
            cs.filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13) := by
        simp [hv]
      rw [hfilter, List.flatten_cons, digitCount_append]
      exact le_trans ih' (Nat.le_add_left _ _)

theorem blockValue_le_nine_of_length_one {c : List ℕ}
    (hlen : c.length = 1) (hdigits : ∀ x ∈ c, x < 10) :
    blockValue c ≤ 9 := by
  have hc : c = [blockValue c] := eq_singleton_of_length_one hlen
  have hlt : blockValue c < 10 := by
    have hmem : blockValue c ∈ c := by
      rw [hc]
      exact List.mem_singleton.mpr rfl
    exact hdigits _ hmem
  omega

theorem factorial_le_nine_of_length_one {c : List ℕ}
    (hlen : c.length = 1) (hdigits : ∀ x ∈ c, x < 10) :
    blockFactorial c ≤ 362880 := by
  have hv := blockValue_le_nine_of_length_one hlen hdigits
  have := Nat.factorial_le hv
  simpa [blockFactorial, factorial_nine] using this

theorem factorial_le_eleven_of_value_le {c : List ℕ}
    (hv : blockValue c ≤ 11) :
    blockFactorial c ≤ 39916800 := by
  have := Nat.factorial_le hv
  simpa [blockFactorial, factorial_eleven] using this

/-- Blocks of value at most `11` occupying at most three digits have factorial sum at most
`11! + 9!`. -/
theorem factorial_sum_le_of_length_le_three {bs : List (List ℕ)}
    (hblocks : ∀ c ∈ bs, IsBlock c)
    (hval : ∀ c ∈ bs, blockValue c ≤ 11)
    (hlen : (bs.map List.length).sum ≤ 3) :
    (bs.map blockFactorial).sum ≤ 39916800 + 362880 := by
  by_cases hlong : ∃ c ∈ bs, 2 ≤ c.length
  · obtain ⟨c, hc, hc2⟩ := hlong
    let restBlocks := bs.erase c
    -- use a direct bound instead of erase, by splitting the list at the long block
    have hsplit :
        (bs.map blockFactorial).sum ≤ 39916800 + 362880 := by
      -- bound the long block by 11!, and the remaining length by at most 1
      have hcmem : c ∈ bs := hc
      have hcle : blockFactorial c ≤ 39916800 := factorial_le_eleven_of_value_le (hval c hcmem)
      have hsumlen := sum_lengths_eq_flatten_length bs
      -- remaining length after removing one occurrence of c
      have hlen_c : c.length + ((bs.erase c).map List.length).sum = (bs.map List.length).sum := by
        have hperm : List.Perm bs (c :: bs.erase c) := List.perm_cons_erase hc
        have hsum := (hperm.map List.length).sum_eq
        rw [List.map_cons, List.sum_cons] at hsum
        exact hsum.symm
      have hrestlen : ((bs.erase c).map List.length).sum ≤ 1 := by
        have : c.length + ((bs.erase c).map List.length).sum ≤ 3 := by
          simpa [hlen_c] using hlen
        omega
      have hrestbound : ((bs.erase c).map blockFactorial).sum ≤ 362880 := by
        have hrestblocks : ∀ d ∈ bs.erase c, IsBlock d := fun d hd =>
          hblocks d (List.mem_of_mem_erase hd)
        by_cases hnil : bs.erase c = []
        · simp [hnil]
        · have hrestpos : 1 ≤ ((bs.erase c).map List.length).sum := by
            have hne : ∀ d ∈ bs.erase c, d ≠ [] := fun d hd => (hrestblocks d hd).1
            have := length_le_flatten_length hne
            have hpos : 1 ≤ (bs.erase c).length :=
              Nat.succ_le_of_lt (List.length_pos_iff.mpr hnil)
            have hflat : ((bs.erase c).map List.length).sum = (bs.erase c).flatten.length :=
              sum_lengths_eq_flatten_length _
            have hlenle : (bs.erase c).length ≤ ((bs.erase c).map List.length).sum := by
              rw [hflat]
              exact this
            exact le_trans hpos hlenle
          have hrestlen1 : ((bs.erase c).map List.length).sum = 1 := by omega
          have hlenone : (bs.erase c).length = 1 := by
            have hne : ∀ d ∈ bs.erase c, d ≠ [] := fun d hd => (hrestblocks d hd).1
            have hle := length_le_flatten_length hne
            have hflat : ((bs.erase c).map List.length).sum = (bs.erase c).flatten.length :=
              sum_lengths_eq_flatten_length _
            have : (bs.erase c).length ≤ 1 := by
              have hlenle : (bs.erase c).length ≤ ((bs.erase c).map List.length).sum := by
                rw [hflat]
                exact hle
              omega
            have : 1 ≤ (bs.erase c).length :=
              Nat.succ_le_of_lt (List.length_pos_iff.mpr hnil)
            omega
          obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlenone
          have hdmem : d ∈ bs.erase c := by
            rw [hd]
            simp
          have hdlen : d.length = 1 := by
            have : d.length ≤ ((bs.erase c).map List.length).sum := by
              rw [hd]
              simp
            have : 1 ≤ d.length :=
              List.length_pos_iff.mpr (hrestblocks d hdmem).1
            omega
          have hfac := factorial_le_nine_of_length_one hdlen (hrestblocks d hdmem).2
          rw [hd]
          simpa using hfac
      have hsum :
          (bs.map blockFactorial).sum =
            blockFactorial c + ((bs.erase c).map blockFactorial).sum := by
        have hperm : List.Perm bs (c :: bs.erase c) := List.perm_cons_erase hc
        have hsum := (hperm.map blockFactorial).sum_eq
        rw [List.map_cons, List.sum_cons] at hsum
        exact hsum
      rw [hsum]
      exact Nat.add_le_add hcle hrestbound
    exact hsplit
  · have hall : ∀ c ∈ bs, c.length = 1 := by
      intro c hc
      have hpos : 1 ≤ c.length := List.length_pos_iff.mpr (hblocks c hc).1
      have hnot : ¬ 2 ≤ c.length := fun h2 => hlong ⟨c, hc, h2⟩
      omega
    have hcount : bs.length = (bs.map List.length).sum := by
      have : (bs.map List.length).sum = (bs.map fun _ => 1).sum := by
        congr 1
        apply List.map_congr_left
        intro c hc
        exact hall c hc
      simpa using this.symm
    have hle : (bs.map blockFactorial).sum ≤ bs.length * 362880 := by
      refine sum_map_le_length_mul bs blockFactorial 362880 ?_
      intro c hc
      exact factorial_le_nine_of_length_one (hall c hc) (hblocks c hc).2
    have hlen3 : bs.length ≤ 3 := by
      simpa [hcount] using hlen
    have : bs.length * 362880 ≤ 3 * 362880 := Nat.mul_le_mul_right _ hlen3
    have hsmall : 3 * 362880 ≤ 39916800 + 362880 := by decide
    exact le_trans hle (le_trans this hsmall)

theorem length_eq_thirteen_twelve_other (bs : List (List ℕ)) :
    (bs.filter fun c => decide (blockValue c = 12 ∨ blockValue c = 13)).length =
      (bs.filter fun c => decide (blockValue c = 12)).length +
        (bs.filter fun c => decide (blockValue c = 13)).length := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    have hsame :
        (cs.filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13)).length =
          (cs.filter fun d =>
              decide (blockValue d = 12) || decide (blockValue d = 13)).length := by
      congr 1
      apply List.filter_congr
      intro d hd
      by_cases h12 : blockValue d = 12
      · simp [h12]
      · by_cases h13 : blockValue d = 13
        · simp [h12, h13]
        · simp [h12, h13]
    by_cases h12 : blockValue c = 12
    · have hne : blockValue c ≠ 13 := by omega
      have hkeep12 : decide (blockValue c = 12) = true := by simp [h12]
      have hkeepOr :
          (decide (blockValue c = 12) || decide (blockValue c = 13)) = true := by
        simp [h12]
      simp [hkeep12, hkeepOr, hne]
      omega
    · by_cases h13 : blockValue c = 13
      · have hkeep13 : decide (blockValue c = 13) = true := by simp [h13]
        have hkeepOr :
            (decide (blockValue c = 12) || decide (blockValue c = 13)) = true := by
          simp [h13]
        have hdrop12 : decide (blockValue c = 12) = false := by simp [h12]
        simp [hkeep13, hkeepOr, hdrop12]
        omega
      · have hdrop12 : decide (blockValue c = 12) = false := by simp [h12]
        have hdrop13 : decide (blockValue c = 13) = false := by simp [h13]
        have hdropOr :
            (decide (blockValue c = 12) || decide (blockValue c = 13)) = false := by
          simp [h12, h13]
        simp [hdrop12, hdrop13, hdropOr]
        omega

theorem sum_lengths_eq_thirteen_split (bs : List (List ℕ)) :
    (bs.map List.length).sum =
      ((bs.filter fun c => decide (blockValue c = 13)).map List.length).sum +
        ((bs.filter fun c => decide (blockValue c = 12)).map List.length).sum +
          ((bs.filter fun c =>
              decide (blockValue c ≠ 13 ∧ blockValue c ≠ 12)).map List.length).sum := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    by_cases h13 : blockValue c = 13
    · have h12 : blockValue c ≠ 12 := by omega
      simp [h13, ih]
      omega
    · by_cases h12 : blockValue c = 12
      · simp [h12, h13, ih]
        omega
      · simp [h13, h12, ih]
        omega

theorem length_ge_two_of_value_twelve {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10) (hv : blockValue c = 12) :
    2 ≤ c.length := by
  have hne : blockValue c ≠ 0 := by omega
  have := block_length_ge_digitLength hdigits hne
  simpa [hv, digitLength_twelve] using this

theorem length_ge_two_of_value_thirteen {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10) (hv : blockValue c = 13) :
    2 ≤ c.length := by
  have hne : blockValue c ≠ 0 := by omega
  have := block_length_ge_digitLength hdigits hne
  simpa [hv, digitLength_thirteen] using this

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
