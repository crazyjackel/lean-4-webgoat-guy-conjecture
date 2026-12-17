import Project.Workspace.Common.Digits
import Project.Workspace.Common.Bounds
import Project.Workspace.Common.FactorialCompare
import Project.Workspace.LeadingLargest.Basic
import Project.Workspace.LeadingLargest.Value

/-!
# Large remainders of leading-largest witnesses

The remainder of a leading-largest witness is bounded by the tail length times
`(M - 1)!`. That bound stays below the trailing place value in the cases proved
here. The remaining comparison is recorded as a named claim.
-/

namespace A182478

theorem trailing_flatten_length {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M) :
    rest.flatten.length = digitLength n - digitLength M := by
  have hlen : b.length = digitLength M := leading_block_length_eq_digitLength hT hn hval
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  have hD : digitLength n = b.length + rest.flatten.length := by
    simp [digitLength, ← hflat]
  rw [hD, hlen, Nat.add_sub_cancel_left]

theorem trailing_blocks_length_le {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) :
    rest.length ≤ rest.flatten.length := by
  have hne : ∀ c ∈ rest, c ≠ [] := fun c hc => (hT.2.1 c (by simp [hc])).1
  exact length_le_flatten_length hne

theorem remainder_filter_cons {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c ≠ M)) =
      rest.filter fun c => decide (blockValue c ≠ M) := by
  simp [hval]

/-- Remainder blocks lie in the tail, so there are at most as many as the tail has digits. -/
theorem remainder_blocks_le_tail {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c ≠ M)).length ≤
      digitLength n - digitLength M := by
  rw [remainder_filter_cons hval]
  have hfilter :
      (rest.filter fun c => decide (blockValue c ≠ M)).length ≤ rest.length :=
    List.length_filter_le _ _
  have hrest := trailing_blocks_length_le hT
  have htail := trailing_flatten_length hT hn hval
  exact le_trans hfilter (le_trans hrest (le_of_eq htail))

theorem remainderSum_le_filter_length {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hM : 2 ≤ M)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      ((b :: rest).filter fun c => decide (blockValue c ≠ M)).length *
        Nat.factorial (M - 1) := by
  have hvals : ∀ c ∈ b :: rest, blockValue c ≤ M := by
    intro c hc
    have := blockValue_le_of_leading_largest hL (by simpa [hval] using hM) hc
    simpa [hval] using this
  have hle :
      ∀ c ∈ (b :: rest).filter fun c => decide (blockValue c ≠ M),
        blockFactorial c ≤ Nat.factorial (M - 1) := by
    intro c hc
    have hcmem : c ∈ b :: rest := (List.mem_filter.mp hc).1
    have hne : blockValue c ≠ M := of_decide_eq_true (List.mem_filter.mp hc).2
    have hleM : blockValue c ≤ M := hvals c hcmem
    have hpred : blockValue c ≤ M - 1 := Nat.le_pred_of_lt (lt_of_le_of_ne hleM hne)
    exact Nat.factorial_le hpred
  have hsum :=
    sum_map_le_length_mul
      ((b :: rest).filter fun c => decide (blockValue c ≠ M))
      blockFactorial (Nat.factorial (M - 1)) hle
  simpa [remainderSum] using hsum

/-- For `M ≥ 2`, the remainder is at most the tail length times `(M - 1)!`. -/
theorem remainder_le_tail_mul {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      (digitLength n - digitLength M) * Nat.factorial (M - 1) := by
  have hR := remainderSum_le_filter_length hM hL hval
  have hcount := remainder_blocks_le_tail hT hn hval
  exact le_trans hR (Nat.mul_le_mul_right _ hcount)

theorem remainder_lt_place_of_tail_mul_lt {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hsmall :
      (digitLength n - digitLength M) * Nat.factorial (M - 1) < leadingPlace n M) :
    remainderSum (b :: rest) M < leadingPlace n M :=
  lt_of_le_of_lt (remainder_le_tail_mul hM hT hn hL hval) hsmall

theorem large_remainder_impossible_of_tail_mul_lt {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hsmall :
      (digitLength n - digitLength M) * Nat.factorial (M - 1) < leadingPlace n M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False :=
  (Nat.not_lt_of_ge hR) (remainder_lt_place_of_tail_mul_lt hM hT hn hL hval hsmall)

theorem tail_mul_lt_place_of_equal_length {n M : ℕ}
    (heq : digitLength n = digitLength M) :
    (digitLength n - digitLength M) * Nat.factorial (M - 1) < leadingPlace n M := by
  simp [leadingPlace, heq]

/-- If the number has the same length as its leading block, a remainder at least as large
as the place value cannot occur. -/
theorem large_remainder_impossible_of_equal_length {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (heq : digitLength n = digitLength M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False :=
  large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval
    (tail_mul_lt_place_of_equal_length heq) hR

theorem factorial_pred_le_nine_of_le_four {M : ℕ} (hM : 2 ≤ M) (hM4 : M ≤ 4) :
    Nat.factorial (M - 1) ≤ 9 := by
  have hcases : M = 2 ∨ M = 3 ∨ M = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  · decide
  · decide
  · decide

theorem mul_lt_ten_pow_of_le_nine {C t : ℕ} (hC : C ≤ 9) (ht : 1 ≤ t) :
    t * C < 10 ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    simpa using lt_of_le_of_lt hC (by decide : 9 < 10)
  | succ t ht ih =>
    have hstep : (t + 1) * C = t * C + C := Nat.succ_mul t C
    have hlt : t * C + C < 10 ^ t + C := Nat.add_lt_add_right ih C
    have hsum : 10 ^ t + C ≤ 10 ^ t + 9 := Nat.add_le_add_left hC _
    have hstrict : 10 ^ t + 9 < 10 ^ (t + 1) := by
      have hten : 10 ≤ 10 ^ t := by
        have : 10 ^ 1 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
        simpa using this
      have hgap : 9 < 9 * 10 ^ t := by
        have : 9 * 1 < 9 * 10 ^ t :=
          Nat.mul_lt_mul_of_pos_left
            (lt_of_lt_of_le (by decide : 1 < 10) hten) (by decide : 0 < 9)
        simpa using this
      have hadd : 10 ^ t + 9 < 10 ^ t + 9 * 10 ^ t := Nat.add_lt_add_left hgap _
      have heq : 10 ^ t + 9 * 10 ^ t = 10 ^ (t + 1) := by
        calc
          10 ^ t + 9 * 10 ^ t = 1 * 10 ^ t + 9 * 10 ^ t := by rw [Nat.one_mul]
          _ = (1 + 9) * 10 ^ t := by rw [← Nat.add_mul]
          _ = 10 * 10 ^ t := rfl
          _ = 10 ^ t * 10 := Nat.mul_comm _ _
          _ = 10 ^ (t + 1) := (Nat.pow_succ _ _).symm
      simpa [heq] using hadd
    have : t * C + C < 10 ^ (t + 1) :=
      lt_of_lt_of_le hlt (le_trans hsum (le_of_lt hstrict))
    simpa [hstep] using this

theorem mul_lt_ten_pow_of_ge {C t0 t : ℕ}
    (hbase : t0 * C < 10 ^ t0)
    (hC : C < 9 * 10 ^ t0)
    (ht : t0 ≤ t) :
    t * C < 10 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => exact hbase
  | succ t ht ih =>
    have hstep : (t + 1) * C = t * C + C := Nat.succ_mul t C
    have hlt : t * C + C < 10 ^ t + C := Nat.add_lt_add_right ih C
    have hpow : 10 ^ t0 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hClt : C < 9 * 10 ^ t :=
      lt_of_lt_of_le hC (Nat.mul_le_mul_left 9 hpow)
    have hbound : 10 ^ t + C < 10 ^ (t + 1) := by
      have hadd : 10 ^ t + C < 10 ^ t + 9 * 10 ^ t := Nat.add_lt_add_left hClt _
      have heq : 10 ^ t + 9 * 10 ^ t = 10 ^ (t + 1) := by
        calc
          10 ^ t + 9 * 10 ^ t = 1 * 10 ^ t + 9 * 10 ^ t := by rw [Nat.one_mul]
          _ = (1 + 9) * 10 ^ t := by rw [← Nat.add_mul]
          _ = 10 * 10 ^ t := rfl
          _ = 10 ^ t * 10 := Nat.mul_comm _ _
          _ = 10 ^ (t + 1) := (Nat.pow_succ _ _).symm
      simpa [heq] using hadd
    have : t * C + C < 10 ^ (t + 1) := lt_trans hlt hbound
    simpa [hstep] using this

theorem digitLength_of_pos_lt_ten {M : ℕ} (h1 : 1 ≤ M) (h10 : M < 10) :
    digitLength M = 1 := by
  have hne : M ≠ 0 := Nat.ne_of_gt h1
  have hpos : 0 < digitLength M := digitLength_pos_of_ne_zero hne
  have hle : digitLength M ≤ 1 := by
    have hlt : M < 10 ^ 1 := by simpa using h10
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) M).mpr hlt
    simpa [digitLength_eq_digits_length] using this
  omega

theorem large_remainder_impossible_of_leading_le_four {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M) (hM4 : M ≤ 4)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False := by
  let t := digitLength n - digitLength M
  by_cases ht : t = 0
  · have hsmall :
        t * Nat.factorial (M - 1) < leadingPlace n M := by
      simp [t, ht, leadingPlace]
    exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval hsmall hR
  · have ht1 : 1 ≤ t := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ht)
    have hC : Nat.factorial (M - 1) ≤ 9 := factorial_pred_le_nine_of_le_four hM hM4
    have hsmall : t * Nat.factorial (M - 1) < 10 ^ t :=
      mul_lt_ten_pow_of_le_nine hC ht1
    have hplace : leadingPlace n M = 10 ^ t := rfl
    exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval
      (by simpa [t, hplace] using hsmall) hR

/-- A witness cannot exist when the prefix window lies entirely below `M!`. -/
theorem false_of_factorial_ge_window {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (h : (M + 1) * leadingPlace n M ≤ Nat.factorial M) : False := by
  have hle : Nat.factorial M ≤ n := factorial_le_of_leading_value hS hval
  have hlt : n < (M + 1) * leadingPlace n M := by
    simpa [leadingPlace] using (prefix_window hT hn hval).2.2
  exact (Nat.not_lt_of_ge hle) (lt_of_lt_of_le hlt h)

theorem factorial_four : Nat.factorial 4 = 24 := by decide

theorem factorial_five : Nat.factorial 5 = 120 := by decide

theorem large_remainder_impossible_of_leading_five {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 5)
    (hR : leadingPlace n 5 ≤ remainderSum (b :: rest) 5) : False := by
  let t := digitLength n - digitLength 5
  have hM : 2 ≤ 5 := by decide
  by_cases ht0 : t = 0
  · have hsmall : t * Nat.factorial (5 - 1) < leadingPlace n 5 := by
      simp [t, ht0, leadingPlace]
    exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval hsmall hR
  · by_cases ht1 : t = 1
    · have hplace : leadingPlace n 5 = 10 := by
        simp [leadingPlace, t] at ht1 ⊢
        simp [ht1]
      have hwin : (5 + 1) * leadingPlace n 5 ≤ Nat.factorial 5 := by
        simp [hplace, factorial_five]
      exact false_of_factorial_ge_window hT hS hn hval hwin
    · have ht2 : 2 ≤ t := by omega
      have hbase : 2 * Nat.factorial 4 < 10 ^ 2 := by
        simp [factorial_four]
      have hC : Nat.factorial 4 < 9 * 10 ^ 2 := by
        simp [factorial_four]
      have hsmall : t * Nat.factorial 4 < 10 ^ t :=
        mul_lt_ten_pow_of_ge hbase hC ht2
      have hplace : leadingPlace n 5 = 10 ^ t := rfl
      exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval
        (by simpa [t, hplace] using hsmall) hR

theorem large_remainder_impossible_of_leading_six {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 6)
    (hR : leadingPlace n 6 ≤ remainderSum (b :: rest) 6) : False := by
  let t := digitLength n - digitLength 6
  have hM : 2 ≤ 6 := by decide
  by_cases ht0 : t = 0
  · have hsmall : t * Nat.factorial (6 - 1) < leadingPlace n 6 := by
      simp [t, ht0, leadingPlace]
    exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval hsmall hR
  · by_cases htsmall : t ≤ 2
    · have htpos : 1 ≤ t := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ht0)
      have hplace : leadingPlace n 6 = 10 ^ t := rfl
      have hwin : (6 + 1) * leadingPlace n 6 ≤ Nat.factorial 6 := by
        have hcases : t = 1 ∨ t = 2 := by omega
        have hfac : Nat.factorial 6 = 720 := by decide
        rcases hcases with ht | ht
        · simp [hplace, ht, hfac]
        · simp [hplace, ht, hfac]
      exact false_of_factorial_ge_window hT hS hn hval hwin
    · have ht3 : 3 ≤ t := by omega
      have hbase : 3 * Nat.factorial 5 < 10 ^ 3 := by
        simp [factorial_five]
      have hC : Nat.factorial 5 < 9 * 10 ^ 3 := by
        simp [factorial_five]
      have hsmall : t * Nat.factorial 5 < 10 ^ t :=
        mul_lt_ten_pow_of_ge hbase hC ht3
      have hplace : leadingPlace n 6 = 10 ^ t := rfl
      exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval
        (by simpa [t, hplace] using hsmall) hR

/-- For leading values from `2` through `6`, a remainder at least as large as the place
value cannot occur. -/
theorem large_remainder_impossible_of_leading_le_six {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M) (hM6 : M ≤ 6)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False := by
  by_cases h4 : M ≤ 4
  · exact large_remainder_impossible_of_leading_le_four hM h4 hT hn hL hval hR
  · have hcases : M = 5 ∨ M = 6 := by omega
    rcases hcases with rfl | rfl
    · exact large_remainder_impossible_of_leading_five hT hS hn hL hval hR
    · exact large_remainder_impossible_of_leading_six hT hS hn hL hval hR

/-- If the remainder reaches the place value, the multiplicity times `(M - 1)!` is
strictly smaller than that place value. -/
theorem place_gt_count_mul_pred_factorial {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) :
    maxBlockCount (b :: rest) M * Nat.factorial (M - 1) < leadingPlace n M := by
  let m := maxBlockCount (b :: rest) M
  let P := leadingPlace n M
  let R := remainderSum (b :: rest) M
  have hsplit : n = m * Nat.factorial M + R := by
    simpa [m, R, hS] using truncationSum_eq_count_add_remainder (b :: rest) M
  have hnlt : n < (M + 1) * P := by
    simpa [P, leadingPlace] using (prefix_window hT hn hval).2.2
  have hsum : m * Nat.factorial M + P ≤ n := by
    rw [hsplit]
    exact Nat.add_le_add_left hR _
  have hlt : m * Nat.factorial M + P < (M + 1) * P := lt_of_le_of_lt hsum hnlt
  have hlt' : m * Nat.factorial M + P < M * P + P := by
    have : (M + 1) * P = M * P + P := by rw [Nat.succ_mul]
    simpa [this] using hlt
  have hmul : m * Nat.factorial M < M * P := Nat.lt_of_add_lt_add_right hlt'
  have hMne : M ≠ 0 := by omega
  have hF : Nat.factorial M = M * Nat.factorial (M - 1) :=
    (Nat.mul_factorial_pred hMne).symm
  have hmul' : m * (M * Nat.factorial (M - 1)) < M * P := by
    simpa [hF] using hmul
  have hmul'' : M * (m * Nat.factorial (M - 1)) < M * P := by
    convert hmul' using 1
    ac_rfl
  exact Nat.lt_of_mul_lt_mul_left hmul''

/-- If the leading multiplicity is one and the prefix lower bound already exceeds the
tail remainder bound, no such witness exists. -/
theorem false_of_count_one_remainder_too_small {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hm : maxBlockCount (b :: rest) M = 1)
    (hbig :
      (digitLength n - digitLength M) * Nat.factorial (M - 1) <
        M * leadingPlace n M - Nat.factorial M) : False := by
  let P := leadingPlace n M
  let R := remainderSum (b :: rest) M
  let t := digitLength n - digitLength M
  have hsplit : n = Nat.factorial M + R := by
    have := truncationSum_eq_count_add_remainder (b :: rest) M
    simpa [hm, hS] using this
  have hge : M * P ≤ n := by
    simpa [P, leadingPlace] using (prefix_window hT hn hval).2.1
  have hRle : R ≤ t * Nat.factorial (M - 1) :=
    remainder_le_tail_mul hM hT hn hL hval
  have hdiff : M * P - Nat.factorial M ≤ R := by
    have hR : R = n - Nat.factorial M := by
      rw [hsplit, Nat.add_sub_cancel_left]
    rw [hR]
    exact Nat.sub_le_sub_right hge _
  have : M * P - Nat.factorial M ≤ t * Nat.factorial (M - 1) :=
    le_trans hdiff hRle
  exact (Nat.not_lt_of_ge this) hbig

theorem sum_lengths_eq_flatten_length (bs : List (List ℕ)) :
    (bs.map List.length).sum = bs.flatten.length := by
  induction bs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]

theorem sum_lengths_filter_le (rest : List (List ℕ)) (p : List ℕ → Bool) :
    ((rest.filter p).map List.length).sum ≤ rest.flatten.length := by
  induction rest with
  | nil => simp
  | cons c cs ih =>
    by_cases h : p c = true
    · have hfilter : (c :: cs).filter p = c :: cs.filter p := by
        simp [List.filter, h]
      rw [hfilter]
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
      exact Nat.add_le_add_left ih _
    · have hf : p c = false := by
        cases hp : p c
        · rfl
        · exact (h hp).elim
      have hfilter : (c :: cs).filter p = cs.filter p := by
        simp [List.filter, hf]
      rw [hfilter]
      simp only [List.flatten_cons, List.length_append]
      exact le_trans ih (Nat.le_add_left _ _)

theorem length_mul_le_sum_lengths {bs : List (List ℕ)} {d : ℕ}
    (h : ∀ c ∈ bs, d ≤ c.length) :
    bs.length * d ≤ (bs.map List.length).sum := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    have hc : d ≤ c.length := h c (by simp)
    have hcs : ∀ x ∈ cs, d ≤ x.length := fun x hx => h x (by simp [hx])
    have ih' := ih hcs
    have hleft : (cs.length + 1) * d = d + cs.length * d := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [List.length_cons, List.map_cons, List.sum_cons, hleft]
    exact Nat.add_le_add hc ih'

theorem length_le_sum_lengths {bs : List (List ℕ)}
    (h : ∀ c ∈ bs, c ≠ []) :
    bs.length ≤ (bs.map List.length).sum := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    have hc : 1 ≤ c.length := List.length_pos_iff.mpr (h c (by simp))
    have hcs : ∀ x ∈ cs, x ≠ [] := fun x hx => h x (by simp [hx])
    have ih' := ih hcs
    have hleft : cs.length + 1 = 1 + cs.length := Nat.add_comm _ _
    rw [List.length_cons, List.map_cons, List.sum_cons, hleft]
    exact Nat.add_le_add hc ih'

theorem block_length_ge_digitLength {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10) (_hv : blockValue c ≠ 0) :
    digitLength (blockValue c) ≤ c.length := by
  have hlt : blockValue c < 10 ^ c.length := by
    have hrev : ∀ x ∈ c.reverse, x < 10 := by
      intro x hx
      exact hdigits x (by simpa using hx)
    simpa [blockValue, List.length_reverse] using
      Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) hrev
  have hlen : (Nat.digits 10 (blockValue c)).length ≤ c.length :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) (blockValue c)).mpr hlt
  simpa [digitLength_eq_digits_length] using hlen

/-- Remainder bound obtained by packing blocks of value `M - 1`. -/
def packedRemainderBound (M t : ℕ) : ℕ :=
  (t / digitLength (M - 1)) * Nat.factorial (M - 1) + t * Nat.factorial (M - 2)

theorem remainderSum_split_pred {bs : List (List ℕ)} {M : ℕ} (hM : 1 ≤ M) :
    remainderSum bs M =
      ((bs.filter fun c => decide (blockValue c = M - 1)).map blockFactorial).sum +
        ((bs.filter fun c =>
            decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).map blockFactorial).sum := by
  induction bs with
  | nil => simp [remainderSum]
  | cons c cs ih =>
    by_cases hvalM : blockValue c = M
    · have hnePred : blockValue c ≠ M - 1 := by
        intro h
        have : M = M - 1 := hvalM.symm.trans h
        omega
      have hrem : remainderSum (c :: cs) M = remainderSum cs M := by
        simp [remainderSum, hvalM]
      have hpred :
          ((c :: cs).filter fun c => decide (blockValue c = M - 1)) =
            cs.filter fun c => decide (blockValue c = M - 1) := by
        simp [hnePred]
      have hlow :
          ((c :: cs).filter fun c =>
              decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)) =
            cs.filter fun c =>
              decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1) := by
        simp [hvalM]
      rw [hrem, hpred, hlow]
      exact ih
    · by_cases hpred : blockValue c = M - 1
      · have hrem :
            remainderSum (c :: cs) M = blockFactorial c + remainderSum cs M := by
          simp [remainderSum, hvalM, blockFactorial]
        have hpredF :
            ((c :: cs).filter fun c => decide (blockValue c = M - 1)) =
              c :: cs.filter fun c => decide (blockValue c = M - 1) := by
          simp [hpred]
        have hlow :
            ((c :: cs).filter fun c =>
                decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)) =
              cs.filter fun c =>
                decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1) := by
          simp [hpred]
        rw [hrem, hpredF, hlow, ih]
        simp [List.map_cons, List.sum_cons, Nat.add_assoc]
      · have hrem :
            remainderSum (c :: cs) M = blockFactorial c + remainderSum cs M := by
          simp [remainderSum, hvalM, blockFactorial]
        have hpredF :
            ((c :: cs).filter fun c => decide (blockValue c = M - 1)) =
              cs.filter fun c => decide (blockValue c = M - 1) := by
          simp [hpred]
        have hlow :
            ((c :: cs).filter fun c =>
                decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)) =
              c :: cs.filter fun c =>
                decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1) := by
          simp [hvalM, hpred]
        rw [hrem, hpredF, hlow, ih]
        simp [List.map_cons, List.sum_cons, Nat.add_left_comm]

theorem pred_filter_cons {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hM : 2 ≤ M) (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c = M - 1)) =
      rest.filter fun c => decide (blockValue c = M - 1) := by
  have hne : blockValue b ≠ M - 1 := by
    intro h
    have : M = M - 1 := hval.symm.trans h
    omega
  simp [hne]

theorem lower_filter_cons {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)) =
      rest.filter fun c => decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1) := by
  simp [hval]

theorem filter_blocks_nonempty {bs : List (List ℕ)} {p : List ℕ → Bool}
    (hT : ∀ c ∈ bs, IsBlock c) :
    ∀ c ∈ bs.filter p, c ≠ [] := by
  intro c hc
  exact (hT c (List.mem_filter.mp hc).1).1

/-- Blocks of value `M - 1` each occupy at least `digitLength (M - 1)` digits. -/
theorem pred_count_mul_digitLength_le {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length *
        digitLength (M - 1) ≤
      digitLength n - digitLength M := by
  have hfilter :=
    pred_filter_cons (b := b) (rest := rest) (M := M)
      (le_trans (by decide : 2 ≤ 3) hM) hval
  rw [hfilter]
  let pred := rest.filter fun c => decide (blockValue c = M - 1)
  have hblocks : ∀ c ∈ rest, IsBlock c := fun c hc => hT.2.1 c (by simp [hc])
  have hlen :
      ∀ c ∈ pred, digitLength (M - 1) ≤ c.length := by
    intro c hc
    have hvalc : blockValue c = M - 1 := of_decide_eq_true (List.mem_filter.mp hc).2
    have hdigits : ∀ x ∈ c, x < 10 := (hblocks c (List.mem_filter.mp hc).1).2
    have hne : blockValue c ≠ 0 := by
      intro hz
      have : M - 1 = 0 := hvalc.symm.trans hz
      omega
    have := block_length_ge_digitLength hdigits hne
    simpa [hvalc] using this
  have hmul := length_mul_le_sum_lengths hlen
  have hsum := sum_lengths_filter_le rest (fun c => decide (blockValue c = M - 1))
  have htail := trailing_flatten_length hT hn hval
  exact le_trans hmul (le_trans hsum (le_of_eq htail))

theorem pred_count_le_div {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length ≤
      (digitLength n - digitLength M) / digitLength (M - 1) := by
  have hmul := pred_count_mul_digitLength_le hM hT hn hval
  have hpos : 0 < digitLength (M - 1) :=
    digitLength_pos_of_ne_zero (by omega : M - 1 ≠ 0)
  exact (Nat.le_div_iff_mul_le hpos).mpr hmul

theorem lower_count_le_tail {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c =>
        decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length ≤
      digitLength n - digitLength M := by
  rw [lower_filter_cons hval]
  have hblocks : ∀ c ∈ rest, IsBlock c := fun c hc => hT.2.1 c (by simp [hc])
  have hne :=
    filter_blocks_nonempty
      (bs := rest)
      (p := fun c => decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1))
      hblocks
  have hlen := length_le_sum_lengths hne
  have hsum := sum_lengths_filter_le rest
    (fun c => decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1))
  have htail := trailing_flatten_length hT hn hval
  exact le_trans hlen (le_trans hsum (le_of_eq htail))

theorem pred_factorial_sum {bs : List (List ℕ)} {M : ℕ} :
    ((bs.filter fun c => decide (blockValue c = M - 1)).map blockFactorial).sum =
      ((bs.filter fun c => decide (blockValue c = M - 1)).length) *
        Nat.factorial (M - 1) := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    by_cases h : blockValue c = M - 1
    · simp [h, blockFactorial, ih]
      rw [Nat.succ_mul, Nat.add_comm]
    · simp [h, ih]

theorem lower_factorial_sum_le {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hM : 3 ≤ M)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    (((b :: rest).filter fun c =>
        decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).map blockFactorial).sum ≤
      ((b :: rest).filter fun c =>
        decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length *
          Nat.factorial (M - 2) := by
  have hvals : ∀ c ∈ b :: rest, blockValue c ≤ M := by
    intro c hc
    have := blockValue_le_of_leading_largest hL (by simpa [hval] using
      (le_trans (by decide : 2 ≤ 3) hM)) hc
    simpa [hval] using this
  have hle :
      ∀ c ∈ (b :: rest).filter fun c =>
          decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1),
        blockFactorial c ≤ Nat.factorial (M - 2) := by
    intro c hc
    have hcmem : c ∈ b :: rest := (List.mem_filter.mp hc).1
    have hboth : blockValue c ≠ M ∧ blockValue c ≠ M - 1 :=
      of_decide_eq_true (List.mem_filter.mp hc).2
    have hleM : blockValue c ≤ M := hvals c hcmem
    have hlePred : blockValue c ≤ M - 1 :=
      Nat.le_pred_of_lt (lt_of_le_of_ne hleM hboth.1)
    have hleTwo : blockValue c ≤ M - 2 :=
      Nat.le_pred_of_lt (lt_of_le_of_ne hlePred hboth.2)
    exact Nat.factorial_le hleTwo
  exact sum_map_le_length_mul _ blockFactorial (Nat.factorial (M - 2)) hle

/-- For `M ≥ 3`, the remainder is at most the packed bound from blocks of value `M - 1`
and the smaller factorials. -/
theorem remainder_le_packed {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      packedRemainderBound M (digitLength n - digitLength M) := by
  let t := digitLength n - digitLength M
  have hsplit := remainderSum_split_pred (bs := b :: rest) (M := M) (by omega)
  have hpred := pred_factorial_sum (bs := b :: rest) (M := M)
  have hlower := lower_factorial_sum_le hM hL hval
  have hcount := pred_count_le_div hM hT hn hval
  have hlow := lower_count_le_tail hT hn hval
  have hpredLe :
      ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length *
          Nat.factorial (M - 1) ≤
        (t / digitLength (M - 1)) * Nat.factorial (M - 1) :=
    Nat.mul_le_mul_right _ hcount
  have hlowLe :
      ((b :: rest).filter fun c =>
          decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length *
            Nat.factorial (M - 2) ≤
        t * Nat.factorial (M - 2) :=
    Nat.mul_le_mul_right _ hlow
  have hsum :
      remainderSum (b :: rest) M ≤
        ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length *
            Nat.factorial (M - 1) +
          ((b :: rest).filter fun c =>
              decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length *
            Nat.factorial (M - 2) := by
    rw [hsplit, hpred]
    exact Nat.add_le_add_left hlower _
  have hbound :
      ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length *
            Nat.factorial (M - 1) +
          ((b :: rest).filter fun c =>
              decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length *
            Nat.factorial (M - 2) ≤
        packedRemainderBound M t := by
    simp only [packedRemainderBound]
    exact Nat.add_le_add hpredLe hlowLe
  exact le_trans hsum hbound

theorem large_remainder_impossible_of_packed_lt {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hsmall : packedRemainderBound M (digitLength n - digitLength M) < leadingPlace n M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False :=
  (Nat.not_lt_of_ge hR)
    (lt_of_le_of_lt (remainder_le_packed hM hT hn hL hval) hsmall)

/-- Packed remainder bound that charges the smaller factorials only against the leftover tail digits. -/
def tightPackedRemainderBound (M t : ℕ) : ℕ :=
  let d := digitLength (M - 1)
  (t / d) * Nat.factorial (M - 1) + (t % d) * Nat.factorial (M - 2)

theorem sum_lengths_two_filters_le (rest : List (List ℕ)) (p q : List ℕ → Bool)
    (hdisj : ∀ c, p c = true → q c = true → False) :
    ((rest.filter p).map List.length).sum + ((rest.filter q).map List.length).sum ≤
      rest.flatten.length := by
  induction rest with
  | nil => simp
  | cons c cs ih =>
    by_cases hp : p c = true
    · have hq : q c = false := by
        cases hqc : q c
        · rfl
        · exact (hdisj c hp hqc).elim
      have hpF : (c :: cs).filter p = c :: cs.filter p := by
        simp [List.filter, hp]
      have hqF : (c :: cs).filter q = cs.filter q := by
        simp [List.filter, hq]
      rw [hpF, hqF]
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
      have := Nat.add_le_add_left ih c.length
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    · have hpF : (c :: cs).filter p = cs.filter p := by
        have hf : p c = false := by
          cases hpc : p c
          · rfl
          · exact (hp hpc).elim
        simp [List.filter, hf]
      by_cases hq : q c = true
      · have hqF : (c :: cs).filter q = c :: cs.filter q := by
          simp [List.filter, hq]
        rw [hpF, hqF]
        simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
        have := Nat.add_le_add_left ih c.length
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
      · have hqF : (c :: cs).filter q = cs.filter q := by
          have hf : q c = false := by
            cases hqc : q c
            · rfl
            · exact (hq hqc).elim
          simp [List.filter, hf]
        rw [hpF, hqF]
        simp only [List.flatten_cons, List.length_append]
        exact le_trans ih (Nat.le_add_left _ _)

theorem pred_length_ge {n M : ℕ} {rest : List (List ℕ)} {b : List ℕ}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest)) :
    ((rest.filter fun c => decide (blockValue c = M - 1)).length) *
        digitLength (M - 1) ≤
      ((rest.filter fun c => decide (blockValue c = M - 1)).map List.length).sum := by
  have hblocks : ∀ c ∈ rest, IsBlock c := fun c hc => hT.2.1 c (by simp [hc])
  refine length_mul_le_sum_lengths ?_
  intro c hc
  have hvalc : blockValue c = M - 1 := of_decide_eq_true (List.mem_filter.mp hc).2
  have hdigits : ∀ x ∈ c, x < 10 := (hblocks c (List.mem_filter.mp hc).1).2
  have hne : blockValue c ≠ 0 := by
    intro hz
    have : M - 1 = 0 := hvalc.symm.trans hz
    omega
  have := block_length_ge_digitLength hdigits hne
  simpa [hvalc] using this

theorem lower_count_le_leftover {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c =>
        decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length ≤
      digitLength n - digitLength M -
        ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length *
          digitLength (M - 1) := by
  have hpredF :=
    pred_filter_cons (b := b) (rest := rest) (M := M)
      (le_trans (by decide : 2 ≤ 3) hM) hval
  have hlowF := lower_filter_cons (b := b) (rest := rest) (M := M) hval
  rw [hpredF, hlowF]
  have hblocks : ∀ c ∈ rest, IsBlock c := fun c hc => hT.2.1 c (by simp [hc])
  have hne :=
    filter_blocks_nonempty
      (bs := rest)
      (p := fun c => decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1))
      hblocks
  have hlen := length_le_sum_lengths hne
  have hpredLen := pred_length_ge (n := n) (M := M) (rest := rest) (b := b) hM hT
  have hdisj :
      ∀ c,
        decide (blockValue c = M - 1) = true →
          decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1) = true → False := by
    intro c hp hq
    have hvalc : blockValue c = M - 1 := of_decide_eq_true hp
    have hboth : blockValue c ≠ M ∧ blockValue c ≠ M - 1 := of_decide_eq_true hq
    exact hboth.2 hvalc
  have hsum :=
    sum_lengths_two_filters_le rest
      (fun c => decide (blockValue c = M - 1))
      (fun c => decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1))
      hdisj
  have htail := trailing_flatten_length hT hn hval
  have htotal :
      ((rest.filter fun c => decide (blockValue c = M - 1)).length) *
          digitLength (M - 1) +
        (rest.filter fun c =>
            decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length ≤
        digitLength n - digitLength M := by
    have hle :
        ((rest.filter fun c => decide (blockValue c = M - 1)).length) *
            digitLength (M - 1) +
          (rest.filter fun c =>
              decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length ≤
          ((rest.filter fun c => decide (blockValue c = M - 1)).map List.length).sum +
            ((rest.filter fun c =>
                decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).map List.length).sum :=
      Nat.add_le_add hpredLen hlen
    exact le_trans hle (le_trans hsum (le_of_eq htail))
  exact Nat.le_sub_of_add_le (by
    simpa [Nat.add_comm] using htotal)

theorem tight_packed_mono {M t r : ℕ} (hM : 3 ≤ M)
    (hr : r ≤ t / digitLength (M - 1)) :
    r * Nat.factorial (M - 1) +
        (t - r * digitLength (M - 1)) * Nat.factorial (M - 2) ≤
      tightPackedRemainderBound M t := by
  let d := digitLength (M - 1)
  let F1 := Nat.factorial (M - 1)
  let F2 := Nat.factorial (M - 2)
  have hkd : (t / d) * d ≤ t := Nat.div_mul_le_self t d
  have hdiv : (t / d) * d = r * d + (t / d - r) * d := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hr]
  have hrd : r * d ≤ (t / d) * d := Nat.mul_le_mul_right d hr
  have hsplit : t - r * d = t % d + (t / d - r) * d := by
    have ht : t = (t / d) * d + t % d := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod t d).symm
    have h1 : t - r * d = ((t / d) * d + t % d) - r * d := by
      conv_lhs => rw [ht]
    have h2 : ((t / d) * d + t % d) - r * d = (t % d + (t / d) * d) - r * d := by
      rw [Nat.add_comm]
    have h3 : (t % d + (t / d) * d) - r * d = t % d + ((t / d) * d - r * d) :=
      Nat.add_sub_assoc hrd _
    have h4 : t % d + ((t / d) * d - r * d) = t % d + (t / d - r) * d := by
      rw [hdiv, Nat.add_sub_cancel_left]
    exact h1.trans (h2.trans (h3.trans h4))
  have hdle : d ≤ M - 1 := digitLength_le_self (by omega : 1 ≤ M - 1)
  have hF : d * F2 ≤ F1 := by
    have hpred : F1 = (M - 1) * F2 := by
      have hne : M - 1 ≠ 0 := by omega
      have := (Nat.mul_factorial_pred hne).symm
      simpa [F1, F2, Nat.sub_sub] using this
    rw [hpred]
    exact Nat.mul_le_mul_right F2 hdle
  have hleft :
      r * F1 + (t - r * d) * F2 =
        r * F1 + (t % d) * F2 + (t / d - r) * (d * F2) := by
    rw [hsplit, Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  have hright :
      (t / d) * F1 + (t % d) * F2 =
        r * F1 + (t / d - r) * F1 + (t % d) * F2 := by
    have hq : t / d = r + (t / d - r) := (Nat.add_sub_of_le hr).symm
    rw [hq, Nat.add_mul, Nat.add_sub_cancel_left]
  have hcmp : (t / d - r) * (d * F2) ≤ (t / d - r) * F1 :=
    Nat.mul_le_mul_left _ hF
  simp only [tightPackedRemainderBound]
  change r * F1 + (t - r * d) * F2 ≤ (t / d) * F1 + (t % d) * F2
  rw [hleft, hright]
  omega

/-- For `M ≥ 3`, the remainder is at most the tighter packed bound that charges smaller
factorials only against the leftover tail digits. -/
theorem remainder_le_tight_packed {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) := by
  let t := digitLength n - digitLength M
  let r := ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length
  let s := ((b :: rest).filter fun c =>
    decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length
  have hsplit := remainderSum_split_pred (bs := b :: rest) (M := M) (by omega)
  have hpred := pred_factorial_sum (bs := b :: rest) (M := M)
  have hlower := lower_factorial_sum_le hM hL hval
  have hcount := pred_count_le_div hM hT hn hval
  have hlow := lower_count_le_leftover hM hT hn hval
  have hsum :
      remainderSum (b :: rest) M ≤
        r * Nat.factorial (M - 1) + s * Nat.factorial (M - 2) := by
    rw [hsplit, hpred]
    exact Nat.add_le_add_left hlower _
  have hslow : s * Nat.factorial (M - 2) ≤
      (t - r * digitLength (M - 1)) * Nat.factorial (M - 2) :=
    Nat.mul_le_mul_right _ hlow
  have hle :
      r * Nat.factorial (M - 1) + s * Nat.factorial (M - 2) ≤
        r * Nat.factorial (M - 1) +
          (t - r * digitLength (M - 1)) * Nat.factorial (M - 2) :=
    Nat.add_le_add_left hslow _
  exact le_trans hsum (le_trans hle (tight_packed_mono hM hcount))

theorem large_remainder_impossible_of_tight_packed_lt {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hsmall :
      tightPackedRemainderBound M (digitLength n - digitLength M) < leadingPlace n M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False :=
  (Nat.not_lt_of_ge hR)
    (lt_of_le_of_lt (remainder_le_tight_packed hM hT hn hL hval) hsmall)

/-- If the prefix window forces the remainder above the packed bound, no such witness exists. -/
theorem false_of_window_remainder_gt_packed {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hbig :
      tightPackedRemainderBound M (digitLength n - digitLength M) <
        M * leadingPlace n M -
          maxBlockCount (b :: rest) M * Nat.factorial M) : False := by
  let m := maxBlockCount (b :: rest) M
  let P := leadingPlace n M
  let R := remainderSum (b :: rest) M
  let packed := tightPackedRemainderBound M (digitLength n - digitLength M)
  have hsplit : n = m * Nat.factorial M + R := by
    simpa [m, R, hS] using truncationSum_eq_count_add_remainder (b :: rest) M
  have hge : M * P ≤ n := by
    simpa [P, leadingPlace] using (prefix_window hT hn hval).2.1
  have hRle : R ≤ packed := remainder_le_tight_packed hM hT hn hL hval
  have hdiff : M * P - m * Nat.factorial M ≤ R := by
    have hR : R = n - m * Nat.factorial M := by
      rw [hsplit, Nat.add_sub_cancel_left]
    rw [hR]
    exact Nat.sub_le_sub_right hge _
  have : M * P - m * Nat.factorial M ≤ packed := le_trans hdiff hRle
  exact (Nat.not_lt_of_ge this) hbig

/-- The count-one lower bound also excludes a witness when it exceeds the tighter packed bound. -/
theorem false_of_count_one_gt_tight_packed {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hm : maxBlockCount (b :: rest) M = 1)
    (hbig :
      tightPackedRemainderBound M (digitLength n - digitLength M) <
        M * leadingPlace n M - Nat.factorial M) : False := by
  have hbig' :
      tightPackedRemainderBound M (digitLength n - digitLength M) <
        M * leadingPlace n M -
          maxBlockCount (b :: rest) M * Nat.factorial M := by
    simpa [hm] using hbig
  exact false_of_window_remainder_gt_packed hM hT hS hn hL hval hbig'

theorem blockValue_singleton (d : ℕ) : blockValue [d] = d := by
  simp [blockValue]

theorem eq_singleton_of_length_one {c : List ℕ} (h : c.length = 1) :
    c = [blockValue c] := by
  cases c with
  | nil => simp at h
  | cons d ds =>
    cases ds with
    | nil => simp [blockValue_singleton]
    | cons _ _ => simp at h

theorem factorial_six : Nat.factorial 6 = 720 := by decide

theorem factorial_seven : Nat.factorial 7 = 5040 := by decide

theorem decimalDigits_seven : decimalDigits 7 = [7] := by
  have hlen : (decimalDigits 7).length = 1 := by
    have hD : digitLength 7 = 1 := digitLength_of_pos_lt_ten (by decide) (by decide)
    simpa [digitLength] using hD
  cases h : decimalDigits 7 with
  | nil => simp [h] at hlen
  | cons d ds =>
    have hds : ds = [] := by
      cases ds with
      | nil => rfl
      | cons _ _ => simp [h] at hlen
    subst hds
    have hrepr := ofDigits_decimalDigits 7
    rw [h] at hrepr
    have hd : d = 7 := by
      simpa [Nat.ofDigits] using hrepr
    simp [hd]

theorem length_eq_one_of_sum_lengths {c0 c1 c2 : List ℕ}
    (h0 : c0 ≠ []) (h1 : c1 ≠ []) (h2 : c2 ≠ [])
    (hsum : c0.length + (c1.length + c2.length) = 3) :
    c0.length = 1 ∧ c1.length = 1 ∧ c2.length = 1 := by
  have hp0 : 1 ≤ c0.length := List.length_pos_iff.mpr h0
  have hp1 : 1 ≤ c1.length := List.length_pos_iff.mpr h1
  have hp2 : 1 ≤ c2.length := List.length_pos_iff.mpr h2
  omega

/-- For leading value `7`, a remainder at least as large as the place value cannot occur. -/
theorem large_remainder_impossible_of_leading_seven {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = 7)
    (hR : leadingPlace n 7 ≤ remainderSum (b :: rest) 7) : False := by
  let t := digitLength n - digitLength 7
  have hM : 2 ≤ 7 := by decide
  have hLdig : digitLength 7 = 1 := digitLength_of_pos_lt_ten (by decide) (by decide)
  by_cases hsmall : t * Nat.factorial 6 < 10 ^ t
  · have hplace : leadingPlace n 7 = 10 ^ t := rfl
    exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval
      (by simpa [t, hplace, factorial_six] using hsmall) hR
  · have htpos : 1 ≤ t := by
      by_contra ht
      have ht0 : t = 0 := by omega
      have : t * Nat.factorial 6 < 10 ^ t := by
        simp [ht0]
      exact hsmall this
    by_cases ht4 : 4 ≤ t
    · have hbase : 4 * Nat.factorial 6 < 10 ^ 4 := by
        simp [factorial_six]
      have hC : Nat.factorial 6 < 9 * 10 ^ 4 := by
        simp [factorial_six]
      have : t * Nat.factorial 6 < 10 ^ t :=
        mul_lt_ten_pow_of_ge hbase hC ht4
      exact hsmall this
    · have htcases : t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases htcases with ht | ht | ht
      · have hplace : leadingPlace n 7 = 10 := by
          simp [leadingPlace, t] at ht ⊢
          simp [ht]
        have hwin : (7 + 1) * leadingPlace n 7 ≤ Nat.factorial 7 := by
          simp [hplace, factorial_seven]
        exact false_of_factorial_ge_window hT hS hn hval hwin
      · have hplace : leadingPlace n 7 = 100 := by
          simp [leadingPlace, t] at ht ⊢
          simp [ht]
        have hwin : (7 + 1) * leadingPlace n 7 ≤ Nat.factorial 7 := by
          simp [hplace, factorial_seven]
        exact false_of_factorial_ge_window hT hS hn hval hwin
      · have hplace : leadingPlace n 7 = 1000 := by
          simp [leadingPlace, t] at ht ⊢
          simp [ht]
        have hD : digitLength n = 4 := by
          have : digitLength n - digitLength 7 = 3 := by
            simpa [t] using ht
          omega
        have hwin := prefix_window hT hn hval
        have hnlo : 7000 ≤ n := by
          have : 7 * leadingPlace n 7 ≤ n := by
            simpa [leadingPlace] using hwin.2.1
          simpa [hplace] using this
        have hnhi : n < 8000 := by
          have : n < (7 + 1) * leadingPlace n 7 := by
            simpa [leadingPlace] using hwin.2.2
          simpa [hplace] using this
        let m := maxBlockCount (b :: rest) 7
        have hmpos : 1 ≤ m := maxBlockCount_pos hval
        have hsplit : n = m * Nat.factorial 7 + remainderSum (b :: rest) 7 := by
          simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) 7
        have hm1 : m = 1 := by
          have hmle : m * 5040 ≤ n := by
            have : m * Nat.factorial 7 ≤ n := by
              rw [hsplit]
              exact Nat.le_add_right _ _
            simpa [factorial_seven] using this
          have : m ≤ 1 := by
            by_contra hgt
            have hm2 : 2 ≤ m := by omega
            have : 10080 ≤ m * 5040 := by
              have : 2 * 5040 ≤ m * 5040 := Nat.mul_le_mul_right 5040 hm2
              simpa using this
            omega
          omega
        have hRge : 1960 ≤ remainderSum (b :: rest) 7 := by
          have hReq : remainderSum (b :: rest) 7 = n - 5040 := by
            have : n = 5040 + remainderSum (b :: rest) 7 := by
              simpa [hm1, factorial_seven] using hsplit
            omega
          omega
        have htail := trailing_flatten_length hT hn hval
        have hflatlen : rest.flatten.length = 3 := by
          simpa [hD, hLdig] using htail
        have hrestle : rest.length ≤ 3 := by
          have := trailing_blocks_length_le hT
          omega
        have hvals : ∀ c ∈ b :: rest, blockValue c ≤ 7 := by
          intro c hc
          have := blockValue_le_of_leading_largest hL (by simp [hval]) hc
          simpa [hval] using this
        have htail_ne_seven : ∀ c ∈ rest, blockValue c ≠ 7 := by
          intro c hc hv
          have hfilter :
              (b :: rest).filter (fun c => decide (blockValue c = 7)) =
                b :: rest.filter (fun c => decide (blockValue c = 7)) := by
            simp [hval]
          have hmem : c ∈ rest.filter (fun c => decide (blockValue c = 7)) := by
            simp [hc, hv]
          have hpos : 1 ≤ (rest.filter (fun c => decide (blockValue c = 7))).length :=
            List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
          have : 2 ≤ maxBlockCount (b :: rest) 7 := by
            simp [maxBlockCount, hfilter]
            omega
          omega
        have hrestlen : rest.length = 3 := by
          by_contra hneLen
          have hle2 : rest.length ≤ 2 := by omega
          have hfilter :
              rest.filter (fun c => decide (blockValue c ≠ 7)) = rest := by
            refine List.filter_eq_self.mpr ?_
            intro c hc
            simp [htail_ne_seven c hc]
          have hcount :
              ((b :: rest).filter fun c => decide (blockValue c ≠ 7)).length =
                rest.length := by
            rw [remainder_filter_cons hval, hfilter]
          have hRle := remainderSum_le_filter_length hM hL hval
          have hle : remainderSum (b :: rest) 7 ≤ rest.length * 720 := by
            have hbound := hRle
            rw [hcount, factorial_six] at hbound
            exact hbound
          have : remainderSum (b :: rest) 7 ≤ 1440 :=
            le_trans hle (by
              have := Nat.mul_le_mul_right 720 hle2
              simpa using this)
          omega
        have hne : ∀ c ∈ rest, c ≠ [] := fun c hc => (hT.2.1 c (by simp [hc])).1
        cases rest with
        | nil => simp at hrestlen
        | cons c0 cs =>
          cases cs with
          | nil => simp at hrestlen
          | cons c1 cs2 =>
            cases cs2 with
            | nil => simp at hrestlen
            | cons c2 cs3 =>
              cases cs3 with
              | cons _ _ => simp at hrestlen
              | nil =>
                have hsumlen : c0.length + (c1.length + c2.length) = 3 := by
                  simpa [List.flatten_cons, List.length_append] using hflatlen
                have hparts :=
                  length_eq_one_of_sum_lengths
                    (hne c0 (by simp)) (hne c1 (by simp)) (hne c2 (by simp)) hsumlen
                have hle6 : ∀ c ∈ [c0, c1, c2], blockValue c ≤ 6 := by
                  intro c hc
                  have hle7 : blockValue c ≤ 7 := hvals c (by simp [hc])
                  have hne7 : blockValue c ≠ 7 := htail_ne_seven c (by simp [hc])
                  omega
                have hfac_le : ∀ c ∈ [c0, c1, c2], blockFactorial c ≤ 720 := by
                  intro c hc
                  exact le_trans (Nat.factorial_le (hle6 c hc)) (by simp [factorial_six])
                have hrem :
                    remainderSum (b :: [c0, c1, c2]) 7 =
                      blockFactorial c0 + blockFactorial c1 + blockFactorial c2 := by
                  have hn0 : blockValue c0 ≠ 7 := htail_ne_seven c0 (by simp)
                  have hn1 : blockValue c1 ≠ 7 := htail_ne_seven c1 (by simp)
                  have hn2 : blockValue c2 ≠ 7 := htail_ne_seven c2 (by simp)
                  simp [remainderSum, hval, hn0, hn1, hn2, Nat.add_assoc]
                have hsmall_of_le_five :
                    ∀ c ∈ [c0, c1, c2], blockValue c ≤ 5 → blockFactorial c ≤ 120 := by
                  intro c _ hc5
                  exact le_trans (Nat.factorial_le hc5) (by decide)
                have hall6 : blockValue c0 = 6 ∧ blockValue c1 = 6 ∧ blockValue c2 = 6 := by
                  by_cases h0 : blockValue c0 ≤ 5
                  · have := hsmall_of_le_five c0 (by simp) h0
                    have := hfac_le c1 (by simp)
                    have := hfac_le c2 (by simp)
                    have : remainderSum (b :: [c0, c1, c2]) 7 ≤ 1560 := by
                      rw [hrem]
                      omega
                    omega
                  · by_cases h1 : blockValue c1 ≤ 5
                    · have := hsmall_of_le_five c1 (by simp) h1
                      have := hfac_le c0 (by simp)
                      have := hfac_le c2 (by simp)
                      have : remainderSum (b :: [c0, c1, c2]) 7 ≤ 1560 := by
                        rw [hrem]
                        omega
                      omega
                    · by_cases h2 : blockValue c2 ≤ 5
                      · have := hsmall_of_le_five c2 (by simp) h2
                        have := hfac_le c0 (by simp)
                        have := hfac_le c1 (by simp)
                        have : remainderSum (b :: [c0, c1, c2]) 7 ≤ 1560 := by
                          rw [hrem]
                          omega
                        omega
                      · have hv0 : blockValue c0 = 6 := by
                          have := hle6 c0 (by simp)
                          omega
                        have hv1 : blockValue c1 = 6 := by
                          have := hle6 c1 (by simp)
                          omega
                        have hv2 : blockValue c2 = 6 := by
                          have := hle6 c2 (by simp)
                          omega
                        exact ⟨hv0, hv1, hv2⟩
                have hc0 : c0 = [6] := by
                  have := eq_singleton_of_length_one hparts.1
                  simpa [hall6.1] using this
                have hc1 : c1 = [6] := by
                  have := eq_singleton_of_length_one hparts.2.1
                  simpa [hall6.2.1] using this
                have hc2 : c2 = [6] := by
                  have := eq_singleton_of_length_one hparts.2.2
                  simpa [hall6.2.2] using this
                have hb : b = decimalDigits 7 := by
                  simpa [hval] using leading_block_eq_decimalDigits hT hn
                have hflat : b ++ [c0, c1, c2].flatten = decimalDigits n := by
                  simpa using hT.2.2
                have hdigits : decimalDigits n = [7, 6, 6, 6] := by
                  rw [← hflat, hb, decimalDigits_seven, hc0, hc1, hc2]
                  simp
                have hnval : n = 7666 := by
                  have hrepr := ofDigits_decimalDigits n
                  rw [hdigits] at hrepr
                  have : Nat.ofDigits 10 [6, 6, 6, 7] = n := by
                    simpa using hrepr
                  have hcalc : Nat.ofDigits 10 [6, 6, 6, 7] = 7666 := by
                    decide
                  omega
                have hsum7200 : truncationSum (b :: [c0, c1, c2]) = 7200 := by
                  simp [truncationSum, blockFactorial, hval, hc0, hc1, hc2,
                    blockValue_singleton, factorial_seven, factorial_six]
                have : n = 7200 := by
                  simpa [hsum7200] using hS.symm
                omega

/-- The remaining large-remainder comparison, after the tail bound, the prefix window,
and the packed remainder bound have been applied. -/
def LargeRemainderResidual : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    7 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength n ≤ 2 * M ^ 2 + 2 →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
    leadingPlace n M ≤
      (digitLength n - digitLength M) * Nat.factorial (M - 1) →
    Nat.factorial M < (M + 1) * leadingPlace n M →
    leadingPlace n M ≤ packedRemainderBound M (digitLength n - digitLength M) →
      False

theorem largeRemainderCannotChangeLeadingDigits_of_residual
    (hres : LargeRemainderResidual) : LargeRemainderCannotChangeLeadingDigits := by
  intro n M b rest hM hT hS hL hval _hD hR
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  by_cases hsmallM : M ≤ 6
  · exact large_remainder_impossible_of_leading_le_six hM hsmallM hT hS hn hL hval hR
  · have hM7 : 7 ≤ M := by omega
    have hM3 : 3 ≤ M := le_trans (by decide : 3 ≤ 7) hM7
    by_cases htail :
        (digitLength n - digitLength M) * Nat.factorial (M - 1) < leadingPlace n M
    · exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval htail hR
    · have htailGe :
          leadingPlace n M ≤
            (digitLength n - digitLength M) * Nat.factorial (M - 1) :=
        Nat.le_of_not_gt htail
      by_cases hwin : (M + 1) * leadingPlace n M ≤ Nat.factorial M
      · exact false_of_factorial_ge_window hT hS hn hval hwin
      · have hwinLt : Nat.factorial M < (M + 1) * leadingPlace n M :=
          Nat.lt_of_not_ge hwin
        by_cases hpack :
            packedRemainderBound M (digitLength n - digitLength M) < leadingPlace n M
        · exact large_remainder_impossible_of_packed_lt hM3 hT hn hL hval hpack hR
        · have hpackGe :
              leadingPlace n M ≤
                packedRemainderBound M (digitLength n - digitLength M) :=
            Nat.le_of_not_gt hpack
          exact hres n M b rest hM7 hT hS hL hval _hD hR htailGe hwinLt hpackGe

/-- The remaining large-remainder cases after the tighter packed bound, the forced
remainder comparison, and the leading-value `7` exclusion. -/
def LargeRemainderResidualTight : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    8 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength n ≤ 2 * M ^ 2 + 2 →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
    leadingPlace n M ≤
      (digitLength n - digitLength M) * Nat.factorial (M - 1) →
    Nat.factorial M < (M + 1) * leadingPlace n M →
    leadingPlace n M ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) →
    M * leadingPlace n M -
        maxBlockCount (b :: rest) M * Nat.factorial M ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) →
    maxBlockCount (b :: rest) M * Nat.factorial (M - 1) < leadingPlace n M →
      False

theorem largeRemainderResidual_of_tight
    (h : LargeRemainderResidualTight) : LargeRemainderResidual := by
  intro n M b rest hM7 hT hS hL hval hD hR htail hwin _hpack
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  by_cases h7 : M = 7
  · subst h7
    exact large_remainder_impossible_of_leading_seven hT hS hn hL hval hR
  · have hM8 : 8 ≤ M := by omega
    have hM3 : 3 ≤ M := by omega
    have hM2 : 2 ≤ M := by omega
    have hcount :
        maxBlockCount (b :: rest) M * Nat.factorial (M - 1) < leadingPlace n M :=
      place_gt_count_mul_pred_factorial hM2 hT hS hn hval hR
    by_cases htight :
        tightPackedRemainderBound M (digitLength n - digitLength M) < leadingPlace n M
    · exact large_remainder_impossible_of_tight_packed_lt hM3 hT hn hL hval htight hR
    · have htightGe :
          leadingPlace n M ≤
            tightPackedRemainderBound M (digitLength n - digitLength M) :=
        Nat.le_of_not_gt htight
      by_cases hforce :
          tightPackedRemainderBound M (digitLength n - digitLength M) <
            M * leadingPlace n M -
              maxBlockCount (b :: rest) M * Nat.factorial M
      · exact false_of_window_remainder_gt_packed hM3 hT hS hn hL hval hforce
      · have hforceLe :
            M * leadingPlace n M -
                maxBlockCount (b :: rest) M * Nat.factorial M ≤
              tightPackedRemainderBound M (digitLength n - digitLength M) :=
          Nat.le_of_not_gt hforce
        by_cases hm1 : maxBlockCount (b :: rest) M = 1
        · by_cases hcountOne :
              (digitLength n - digitLength M) * Nat.factorial (M - 1) <
                M * leadingPlace n M - Nat.factorial M
          · exact false_of_count_one_remainder_too_small hM2 hT hS hn hL hval hm1 hcountOne
          · by_cases hcountTight :
                tightPackedRemainderBound M (digitLength n - digitLength M) <
                  M * leadingPlace n M - Nat.factorial M
            · exact false_of_count_one_gt_tight_packed hM3 hT hS hn hL hval hm1 hcountTight
            · exact h n M b rest hM8 hT hS hL hval hD hR htail hwin htightGe hforceLe hcount
        · exact h n M b rest hM8 hT hS hL hval hD hR htail hwin htightGe hforceLe hcount

theorem largeRemainderCannotChangeLeadingDigits_of_residualTight
    (h : LargeRemainderResidualTight) : LargeRemainderCannotChangeLeadingDigits :=
  largeRemainderCannotChangeLeadingDigits_of_residual (largeRemainderResidual_of_tight h)

/-- `RemainderBelowPlace` and `LeadingPartBounded` bound the leading value of every
witness that is longer than its leading block. -/
theorem prefixWindowBoundsLeadingValue_of_remainder_and_leadingPart
    (hR : RemainderBelowPlace) (hB : LeadingPartBounded) :
    PrefixWindowBoundsLeadingValue := by
  obtain ⟨M0, hR⟩ := hR
  obtain ⟨B, hB⟩ := hB
  refine ⟨max (max M0 B) 1, ?_⟩
  intro n M b rest hT hS hL hval _hlt
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hne0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  by_cases hsmall : M < M0
  · exact le_trans (Nat.le_of_lt hsmall) (le_trans (le_max_left _ _) (le_max_left _ _))
  · have hge : M0 ≤ M := Nat.le_of_not_gt hsmall
    have hbelow : remainderSum (b :: rest) M < leadingPlace n M :=
      hR n M b rest hge hT hS hL hval
    exact le_trans (hB n M b rest hT hS hL hval hbelow)
      (le_trans (le_max_right _ _) (le_max_left _ _))

/-- If large remainders cannot change the leading digits, then `LeadingPartBounded`
bounds the leading value of every witness that is longer than its leading block. -/
theorem prefixWindowBoundsLeadingValue_of_largeRemainder_and_leadingPart
    (hLrg : LargeRemainderCannotChangeLeadingDigits)
    (hB : LeadingPartBounded) : PrefixWindowBoundsLeadingValue := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨max B 1, ?_⟩
  intro n M b rest hT hS hL hval _hlt
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hne0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  by_cases hM1 : M ≤ 1
  · exact le_trans hM1 (le_max_right _ _)
  · have hM2 : 2 ≤ M := by omega
    have hMge1 : 1 ≤ M := by omega
    have hD : digitLength n ≤ 2 * M ^ 2 + 2 := digitLength_le_two_mul_sq hmem hMge1
    by_cases hbelow : remainderSum (b :: rest) M < leadingPlace n M
    · exact le_trans (hB n M b rest hT hS hL hval hbelow) (le_max_left _ _)
    · exact (hLrg n M b rest hM2 hT hS hL hval hD (Nat.le_of_not_gt hbelow)).elim

/-- Leading values are bounded when the witness is longer than its leading block and
the remainder is at least the trailing place value. -/
def PrefixWindowLargeRemainderBounded : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength M < digitLength n →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
      M ≤ B

theorem prefixWindowLargeRemainderBounded_of_largeRemainder
    (hLrg : LargeRemainderCannotChangeLeadingDigits) :
    PrefixWindowLargeRemainderBounded := by
  refine ⟨1, ?_⟩
  intro n M b rest hT hS hL hval _hlt hR
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hne0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  by_cases hM1 : M ≤ 1
  · exact hM1
  · have hM2 : 2 ≤ M := by omega
    have hD : digitLength n ≤ 2 * M ^ 2 + 2 :=
      digitLength_le_two_mul_sq hmem (by omega)
    exact (hLrg n M b rest hM2 hT hS hL hval hD hR).elim

/-- The longer-than-block bound follows from a bound on the small-remainder case and a
bound on the large-remainder case. -/
theorem prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound
    (hB : LeadingPartBounded) (hLrg : PrefixWindowLargeRemainderBounded) :
    PrefixWindowBoundsLeadingValue := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨C, hC⟩ := hLrg
  refine ⟨max B C, ?_⟩
  intro n M b rest hT hS hL hval hlt
  by_cases hbelow : remainderSum (b :: rest) M < leadingPlace n M
  · exact le_trans (hB n M b rest hT hS hL hval hbelow) (le_max_left _ _)
  · exact le_trans
      (hC n M b rest hT hS hL hval hlt (Nat.le_of_not_gt hbelow))
      (le_max_right _ _)

/-- If the tail bound is below the place value at one tail length, and the factorial is
small enough relative to that place value, every longer tail stays below the place value. -/
theorem tail_mul_lt_place_of_ge {M t0 t : ℕ}
    (hbase : t0 * Nat.factorial (M - 1) < 10 ^ t0)
    (hC : Nat.factorial (M - 1) < 9 * 10 ^ t0)
    (ht : t0 ≤ t) :
    t * Nat.factorial (M - 1) < 10 ^ t :=
  mul_lt_ten_pow_of_ge hbase hC ht

theorem large_remainder_impossible_of_tail_ge {n M t0 : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hbase : t0 * Nat.factorial (M - 1) < 10 ^ t0)
    (hC : Nat.factorial (M - 1) < 9 * 10 ^ t0)
    (ht : t0 ≤ digitLength n - digitLength M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False := by
  have hsmall : (digitLength n - digitLength M) * Nat.factorial (M - 1) < leadingPlace n M := by
    simpa [leadingPlace] using tail_mul_lt_place_of_ge hbase hC ht
  exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval hsmall hR

/-- A tail whose length is at least the digit length of the tail plus the digit length of
`(M - 1)!` has tail bound below the place value. -/
theorem tail_mul_lt_place_of_digitLength_le {M t : ℕ}
    (_hM : 2 ≤ M) (ht : 1 ≤ t)
    (hle : digitLength t + digitLength (Nat.factorial (M - 1)) ≤ t) :
    t * Nat.factorial (M - 1) < 10 ^ t := by
  have _htpos : 0 < t := ht
  have htlt : t < 10 ^ digitLength t := lt_pow_digitLength t
  have hClt : Nat.factorial (M - 1) < 10 ^ digitLength (Nat.factorial (M - 1)) :=
    lt_pow_digitLength _
  have hmul :
      t * Nat.factorial (M - 1) <
        10 ^ digitLength t * 10 ^ digitLength (Nat.factorial (M - 1)) :=
    Nat.mul_lt_mul_of_lt_of_le htlt (Nat.le_of_lt hClt) (Nat.pow_pos (by decide))
  have hpow :
      10 ^ digitLength t * 10 ^ digitLength (Nat.factorial (M - 1)) =
        10 ^ (digitLength t + digitLength (Nat.factorial (M - 1))) :=
    (Nat.pow_add _ _ _).symm
  have hlepow :
      10 ^ (digitLength t + digitLength (Nat.factorial (M - 1))) ≤ 10 ^ t :=
    Nat.pow_le_pow_right (by decide) hle
  exact lt_of_lt_of_le (by simpa [hpow] using hmul) hlepow

theorem large_remainder_impossible_of_long_tail {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (ht : 1 ≤ digitLength n - digitLength M)
    (hle :
      digitLength (digitLength n - digitLength M) +
          digitLength (Nat.factorial (M - 1)) ≤
        digitLength n - digitLength M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) : False := by
  have hsmall :
      (digitLength n - digitLength M) * Nat.factorial (M - 1) < leadingPlace n M := by
    simpa [leadingPlace] using tail_mul_lt_place_of_digitLength_le hM ht hle
  exact large_remainder_impossible_of_tail_mul_lt hM hT hn hL hval hsmall hR

/-- A residual large remainder has tail length below the digit-length cutoff. -/
theorem tail_lt_digitLength_cutoff_of_large_remainder {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) :
    digitLength n - digitLength M <
      digitLength (digitLength n - digitLength M) +
        digitLength (Nat.factorial (M - 1)) ∨
      digitLength n - digitLength M = 0 := by
  by_cases ht0 : digitLength n - digitLength M = 0
  · exact Or.inr ht0
  · have ht : 1 ≤ digitLength n - digitLength M :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero ht0)
    by_cases hle :
        digitLength (digitLength n - digitLength M) +
            digitLength (Nat.factorial (M - 1)) ≤
          digitLength n - digitLength M
    · exact (large_remainder_impossible_of_long_tail hM hT hn hL hval ht hle hR).elim
    · exact Or.inl (Nat.lt_of_not_ge hle)

/-- A short tail puts the prefix window below `M!`. -/
theorem window_below_factorial_of_short_tail {M t : ℕ}
    (_hM : 1 ≤ M)
    (ht : t + digitLength (M + 1) ≤ digitLength (Nat.factorial M) - 1) :
    (M + 1) * 10 ^ t ≤ Nat.factorial M := by
  have hfacne : Nat.factorial M ≠ 0 := Nat.factorial_ne_zero M
  have hpow : 10 ^ (digitLength (Nat.factorial M) - 1) ≤ Nat.factorial M :=
    pow_digitLength_le hfacne
  have hMlt : M + 1 < 10 ^ digitLength (M + 1) := lt_pow_digitLength (M + 1)
  have hmul : (M + 1) * 10 ^ t < 10 ^ digitLength (M + 1) * 10 ^ t :=
    Nat.mul_lt_mul_of_pos_right hMlt (Nat.pow_pos (by decide))
  have hpow2 :
      10 ^ digitLength (M + 1) * 10 ^ t = 10 ^ (digitLength (M + 1) + t) :=
    (Nat.pow_add _ _ _).symm
  have hle : digitLength (M + 1) + t ≤ digitLength (Nat.factorial M) - 1 := by
    simpa [Nat.add_comm] using ht
  have hpowle :
      10 ^ (digitLength (M + 1) + t) ≤
        10 ^ (digitLength (Nat.factorial M) - 1) :=
    Nat.pow_le_pow_right (by decide) hle
  have hlt : (M + 1) * 10 ^ t < Nat.factorial M :=
    lt_of_lt_of_le (by simpa [hpow2] using hmul) (le_trans hpowle hpow)
  exact Nat.le_of_lt hlt

theorem false_of_short_tail {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (ht :
      (digitLength n - digitLength M) + digitLength (M + 1) ≤
        digitLength (Nat.factorial M) - 1) : False := by
  have hwin : (M + 1) * leadingPlace n M ≤ Nat.factorial M := by
    simpa [leadingPlace] using window_below_factorial_of_short_tail hM ht
  exact false_of_factorial_ge_window hT hS hn hval hwin

/-- A leading-value witness has tail length above the short-tail cutoff. -/
theorem short_tail_cutoff_lt_of_witness {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    digitLength (Nat.factorial M) - 1 <
      (digitLength n - digitLength M) + digitLength (M + 1) := by
  by_contra hle
  exact false_of_short_tail hM hT hS hn hval (Nat.le_of_not_gt hle)

/-- If the place value is at most twice `(M - 1)!`, a large remainder forces multiplicity one. -/
theorem count_eq_one_of_place_le_two_pred_factorial {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M)
    (hplace : leadingPlace n M ≤ 2 * Nat.factorial (M - 1)) :
    maxBlockCount (b :: rest) M = 1 := by
  have hlt := place_gt_count_mul_pred_factorial hM hT hS hn hval hR
  have hmpos : 1 ≤ maxBlockCount (b :: rest) M := maxBlockCount_pos hval
  by_contra hne
  have hm2 : 2 ≤ maxBlockCount (b :: rest) M := by omega
  have hmul :
      2 * Nat.factorial (M - 1) ≤
        maxBlockCount (b :: rest) M * Nat.factorial (M - 1) :=
    Nat.mul_le_mul_right _ hm2
  have : leadingPlace n M ≤
      maxBlockCount (b :: rest) M * Nat.factorial (M - 1) :=
    le_trans hplace hmul
  exact (Nat.not_lt_of_ge this) hlt

theorem false_of_forced_count_one {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M)
    (hplace : leadingPlace n M ≤ 2 * Nat.factorial (M - 1))
    (hbig :
      tightPackedRemainderBound M (digitLength n - digitLength M) <
        M * leadingPlace n M - Nat.factorial M) : False := by
  have hm : maxBlockCount (b :: rest) M = 1 :=
    count_eq_one_of_place_le_two_pred_factorial (by omega) hT hS hn hval hR hplace
  exact false_of_count_one_gt_tight_packed hM hT hS hn hL hval hm hbig

theorem false_of_forced_count_one_tail {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M)
    (hplace : leadingPlace n M ≤ 2 * Nat.factorial (M - 1))
    (hbig :
      (digitLength n - digitLength M) * Nat.factorial (M - 1) <
        M * leadingPlace n M - Nat.factorial M) : False := by
  have hm : maxBlockCount (b :: rest) M = 1 :=
    count_eq_one_of_place_le_two_pred_factorial hM hT hS hn hval hR hplace
  exact false_of_count_one_remainder_too_small hM hT hS hn hL hval hm hbig

/-- The tighter packed bound is at most the tail length times `(M - 1)!`. -/
theorem tight_packed_le_tail_mul {M t : ℕ} (hM : 3 ≤ M) :
    tightPackedRemainderBound M t ≤ t * Nat.factorial (M - 1) := by
  let d := digitLength (M - 1)
  have hd : 1 ≤ d := by
    have hne : M - 1 ≠ 0 := by omega
    exact Nat.succ_le_of_lt (digitLength_pos_of_ne_zero hne)
  have hdiv : t / d ≤ t := Nat.div_le_self t d
  have hmod : t % d ≤ t := Nat.mod_le t d
  have hF : Nat.factorial (M - 2) ≤ Nat.factorial (M - 1) :=
    Nat.factorial_le (by omega)
  have hsum :
      t / d + t % d ≤ t := by
    have hdivd : t / d ≤ (t / d) * d := Nat.le_mul_of_pos_right _ hd
    have hsplit : (t / d) * d + t % d = t := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod t d
    omega
  have hbound :
      (t / d) * Nat.factorial (M - 1) + (t % d) * Nat.factorial (M - 2) ≤
        (t / d + t % d) * Nat.factorial (M - 1) := by
    have hlow : (t % d) * Nat.factorial (M - 2) ≤
        (t % d) * Nat.factorial (M - 1) :=
      Nat.mul_le_mul_left _ hF
    have := Nat.add_le_add_left hlow ((t / d) * Nat.factorial (M - 1))
    simpa [Nat.add_mul] using this
  have hle : (t / d + t % d) * Nat.factorial (M - 1) ≤
      t * Nat.factorial (M - 1) :=
    Nat.mul_le_mul_right _ hsum
  simp only [tightPackedRemainderBound]
  exact le_trans hbound hle

/-- The remaining large-remainder cases in the middle tail band, for every leading value
at least `8`. -/
def LargeRemainderMiddleBand : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    8 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength n ≤ 2 * M ^ 2 + 2 →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
    leadingPlace n M ≤
      (digitLength n - digitLength M) * Nat.factorial (M - 1) →
    Nat.factorial M < (M + 1) * leadingPlace n M →
    leadingPlace n M ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) →
    M * leadingPlace n M -
        maxBlockCount (b :: rest) M * Nat.factorial M ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) →
    maxBlockCount (b :: rest) M * Nat.factorial (M - 1) < leadingPlace n M →
    digitLength (Nat.factorial M) - 1 <
      (digitLength n - digitLength M) + digitLength (M + 1) →
    digitLength n - digitLength M <
      digitLength (digitLength n - digitLength M) +
        digitLength (Nat.factorial (M - 1)) →
    (leadingPlace n M ≤ 2 * Nat.factorial (M - 1) →
      maxBlockCount (b :: rest) M = 1) →
    (maxBlockCount (b :: rest) M = 1 →
      M * leadingPlace n M - Nat.factorial M ≤
        (digitLength n - digitLength M) * Nat.factorial (M - 1)) →
    (maxBlockCount (b :: rest) M = 1 →
      M * leadingPlace n M - Nat.factorial M ≤
        tightPackedRemainderBound M (digitLength n - digitLength M)) →
      False

theorem largeRemainderResidualTight_of_middleBand
    (h : LargeRemainderMiddleBand) : LargeRemainderResidualTight := by
  intro n M b rest hM8 hT hS hL hval hD hR htail hwin htight hforce hcount
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have hshort := short_tail_cutoff_lt_of_witness hM1 hT hS hn hval
  have hlong :
      digitLength n - digitLength M <
        digitLength (digitLength n - digitLength M) +
          digitLength (Nat.factorial (M - 1)) := by
    have hcut :=
      tail_lt_digitLength_cutoff_of_large_remainder hM2 hT hn hL hval hR
    rcases hcut with hlt | ht0
    · exact hlt
    · have hplace : leadingPlace n M = 1 := by
        simp [leadingPlace, ht0]
      have hsmall :
          (digitLength n - digitLength M) * Nat.factorial (M - 1) < leadingPlace n M := by
        simp [ht0, hplace]
      exact (large_remainder_impossible_of_tail_mul_lt hM2 hT hn hL hval hsmall hR).elim
  have hforced :
      leadingPlace n M ≤ 2 * Nat.factorial (M - 1) →
        maxBlockCount (b :: rest) M = 1 :=
    fun hplace =>
      count_eq_one_of_place_le_two_pred_factorial hM2 hT hS hn hval hR hplace
  by_cases hm1 : maxBlockCount (b :: rest) M = 1
  · by_cases hcountOne :
        (digitLength n - digitLength M) * Nat.factorial (M - 1) <
          M * leadingPlace n M - Nat.factorial M
    · exact false_of_count_one_remainder_too_small hM2 hT hS hn hL hval hm1 hcountOne
    · have hcountOneGe :
          M * leadingPlace n M - Nat.factorial M ≤
            (digitLength n - digitLength M) * Nat.factorial (M - 1) :=
        Nat.le_of_not_gt hcountOne
      by_cases hcountTight :
          tightPackedRemainderBound M (digitLength n - digitLength M) <
            M * leadingPlace n M - Nat.factorial M
      · exact false_of_count_one_gt_tight_packed hM3 hT hS hn hL hval hm1 hcountTight
      · have hcountTightGe :
            M * leadingPlace n M - Nat.factorial M ≤
              tightPackedRemainderBound M (digitLength n - digitLength M) :=
          Nat.le_of_not_gt hcountTight
        exact h n M b rest hM8 hT hS hL hval hD hR htail hwin htight hforce hcount
          hshort hlong hforced (fun _ => hcountOneGe) (fun _ => hcountTightGe)
  · have hcountOneGe :
        maxBlockCount (b :: rest) M = 1 →
          M * leadingPlace n M - Nat.factorial M ≤
            (digitLength n - digitLength M) * Nat.factorial (M - 1) :=
      fun hm => (hm1 hm).elim
    have hcountTightGe :
        maxBlockCount (b :: rest) M = 1 →
          M * leadingPlace n M - Nat.factorial M ≤
            tightPackedRemainderBound M (digitLength n - digitLength M) :=
      fun hm => (hm1 hm).elim
    exact h n M b rest hM8 hT hS hL hval hD hR htail hwin htight hforce hcount
      hshort hlong hforced hcountOneGe hcountTightGe

theorem largeRemainderCannotChangeLeadingDigits_of_middleBand
    (h : LargeRemainderMiddleBand) : LargeRemainderCannotChangeLeadingDigits :=
  largeRemainderCannotChangeLeadingDigits_of_residualTight
    (largeRemainderResidualTight_of_middleBand h)

/-- Large remainders cannot occur once the leading value is large enough. -/
def LargeRemainderEventuallyImpossible : Prop :=
  ∃ M0 : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    M0 ≤ M →
    2 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength n ≤ 2 * M ^ 2 + 2 →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
      False

theorem largeRemainderEventuallyImpossible_of_middleBand
    (h : LargeRemainderMiddleBand) : LargeRemainderEventuallyImpossible := by
  refine ⟨8, ?_⟩
  intro n M b rest hM0 hM hT hS hL hval hD hR
  have hLrg := largeRemainderCannotChangeLeadingDigits_of_middleBand h
  exact hLrg n M b rest hM hT hS hL hval hD hR

/-- If large remainders cannot occur from some leading value onward, the large-remainder
side of the longer-than-block case is bounded. -/
theorem prefixWindowLargeRemainderBounded_of_eventually
    (h : LargeRemainderEventuallyImpossible) :
    PrefixWindowLargeRemainderBounded := by
  obtain ⟨M0, hM0⟩ := h
  refine ⟨max M0 1, ?_⟩
  intro n M b rest hT hS hL hval _hlt hR
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hne0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  by_cases hsmall : M < M0
  · exact le_trans (Nat.le_of_lt hsmall) (le_max_left _ _)
  · have hge : M0 ≤ M := Nat.le_of_not_gt hsmall
    by_cases hM1 : M ≤ 1
    · exact le_trans hM1 (le_max_right _ _)
    · have hM2 : 2 ≤ M := by omega
      have hD : digitLength n ≤ 2 * M ^ 2 + 2 :=
        digitLength_le_two_mul_sq hmem (by omega)
      exact (hM0 n M b rest hge hM2 hT hS hL hval hD hR).elim

/-- Eventual exclusion of large remainders, together with `LeadingPartBounded`, bounds
the leading value of every witness that is longer than its leading block. -/
theorem prefixWindowBoundsLeadingValue_of_eventually_and_leadingPart
    (h : LargeRemainderEventuallyImpossible) (hB : LeadingPartBounded) :
    PrefixWindowBoundsLeadingValue :=
  prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound hB
    (prefixWindowLargeRemainderBounded_of_eventually h)

/-- If the leading part of `m * M!` is bounded whenever the remainder is below the place
value, then `LeadingPartBounded` holds. -/
theorem leadingPartBounded_of_quotient_bound
    (hB : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤ B) :
    LeadingPartBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B + 1, ?_⟩
  intro n M b rest hT hS hL hval hR
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hcases :=
    leading_value_eq_leading_part_or_succ hT hS hn hval
      (by simpa [leadingPlace] using hR)
  have hquot := hB n M b rest hT hS hL hval hR
  rcases hcases with h | h
  · have hM :
        M = (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M := by
      simpa [leadingPlace] using h
    omega
  · have hM :
        M = (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M + 1 := by
      simpa [leadingPlace] using h
    omega

theorem le_factorial_self {M : ℕ} (hM : 1 ≤ M) : M ≤ Nat.factorial M := by
  cases M with
  | zero => omega
  | succ M =>
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos M)

/-- A leading-value witness is at least `M!`, so its digit length is at least the digit
length of `M!`. -/
theorem digitLength_ge_factorial_of_leading_value {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hS : truncationSum (b :: rest) = n)
    (hval : blockValue b = M) :
    digitLength (Nat.factorial M) ≤ digitLength n :=
  digitLength_mono (factorial_le_of_leading_value hS hval)

/-- The tail of a leading-value witness is at least the digit length of `M!` minus the
digit length of `M`. -/
theorem tail_length_ge_factorial_digits {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    digitLength (Nat.factorial M) - digitLength M ≤
      digitLength n - digitLength M := by
  have hD := digitLength_ge_factorial_of_leading_value hS hval
  have hMle : digitLength M ≤ digitLength (Nat.factorial M) :=
    digitLength_mono (le_factorial_self hM)
  have hlead := digitLength_leading_le hT hn hval
  omega

/-- A large remainder bounds the multiplicity by the place value divided by `(M - 1)!`. -/
theorem count_le_place_div_pred_factorial {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) :
    maxBlockCount (b :: rest) M ≤
      leadingPlace n M / Nat.factorial (M - 1) := by
  have hlt := place_gt_count_mul_pred_factorial hM hT hS hn hval hR
  have hle :
      maxBlockCount (b :: rest) M * Nat.factorial (M - 1) ≤ leadingPlace n M :=
    Nat.le_of_lt hlt
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos (M - 1))).mpr hle

/-- The multiplicity times `M!` is smaller than `(M + 1)` times the place value. -/
theorem count_mul_factorial_lt_window {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    maxBlockCount (b :: rest) M * Nat.factorial M <
      (M + 1) * leadingPlace n M := by
  have hsplit := truncationSum_eq_count_add_remainder (b :: rest) M
  have hle :
      maxBlockCount (b :: rest) M * Nat.factorial M ≤ n := by
    have : maxBlockCount (b :: rest) M * Nat.factorial M ≤
        truncationSum (b :: rest) := by
      rw [hsplit]
      exact Nat.le_add_right _ _
    simpa [hS] using this
  have hlt : n < (M + 1) * leadingPlace n M := by
    simpa [leadingPlace] using (prefix_window hT hn hval).2.2
  exact lt_of_le_of_lt hle hlt

theorem count_le_window_div_factorial {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    maxBlockCount (b :: rest) M ≤
      ((M + 1) * leadingPlace n M - 1) / Nat.factorial M := by
  have hlt := count_mul_factorial_lt_window hT hS hn hval
  have hle :
      maxBlockCount (b :: rest) M * Nat.factorial M ≤
        (M + 1) * leadingPlace n M - 1 :=
    Nat.le_sub_one_of_lt hlt
  exact (Nat.le_div_iff_mul_le (Nat.factorial_pos M)).mpr hle

/-- Multiplicity at least `2` can occur with a large remainder only when the place value
is larger than twice `(M - 1)!`. -/
theorem place_gt_two_pred_factorial_of_count_ge_two {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M)
    (hm : 2 ≤ maxBlockCount (b :: rest) M) :
    2 * Nat.factorial (M - 1) < leadingPlace n M := by
  have hlt := place_gt_count_mul_pred_factorial hM hT hS hn hval hR
  have hmul :
      2 * Nat.factorial (M - 1) ≤
        maxBlockCount (b :: rest) M * Nat.factorial (M - 1) :=
    Nat.mul_le_mul_right _ hm
  exact lt_of_le_of_lt hmul hlt

theorem remainder_le_lower_of_no_pred {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hM : 3 ≤ M)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hnone :
      ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length = 0) :
    remainderSum (b :: rest) M ≤
      ((b :: rest).filter fun c =>
          decide (blockValue c ≠ M ∧ blockValue c ≠ M - 1)).length *
        Nat.factorial (M - 2) := by
  have hsplit := remainderSum_split_pred (bs := b :: rest) (M := M) (by omega)
  have hpred := pred_factorial_sum (bs := b :: rest) (M := M)
  have hlower := lower_factorial_sum_le hM hL hval
  rw [hsplit, hpred, hnone]
  simpa using hlower

/-- If the smaller factorials cannot reach the place value, a large remainder needs a
block of value `M - 1`. -/
theorem exists_pred_block_of_large_remainder {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hsmall :
      (digitLength n - digitLength M) * Nat.factorial (M - 2) < leadingPlace n M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) :
    1 ≤ ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length := by
  by_contra hnone
  have hzero :
      ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length = 0 := by
    omega
  have hle := remainder_le_lower_of_no_pred hM hL hval hzero
  have hcount := lower_count_le_tail hT hn hval
  have hbound :
      remainderSum (b :: rest) M ≤
        (digitLength n - digitLength M) * Nat.factorial (M - 2) :=
    le_trans hle (Nat.mul_le_mul_right _ hcount)
  exact (Nat.not_lt_of_ge hR) (lt_of_le_of_lt hbound hsmall)

/-- The remainder of a middle-band witness lies between the place value and the tighter
packed bound, and also above the forced window difference. -/
theorem remainder_mem_middle_interval {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M) :
    leadingPlace n M ≤ remainderSum (b :: rest) M ∧
      M * leadingPlace n M -
          maxBlockCount (b :: rest) M * Nat.factorial M ≤
        remainderSum (b :: rest) M ∧
      remainderSum (b :: rest) M ≤
        tightPackedRemainderBound M (digitLength n - digitLength M) := by
  let m := maxBlockCount (b :: rest) M
  let P := leadingPlace n M
  let R := remainderSum (b :: rest) M
  have hsplit : n = m * Nat.factorial M + R := by
    simpa [m, R, hS] using truncationSum_eq_count_add_remainder (b :: rest) M
  have hge : M * P ≤ n := by
    simpa [P, leadingPlace] using (prefix_window hT hn hval).2.1
  have hdiff : M * P - m * Nat.factorial M ≤ R := by
    have hReq : R = n - m * Nat.factorial M := by
      rw [hsplit, Nat.add_sub_cancel_left]
    rw [hReq]
    exact Nat.sub_le_sub_right hge _
  exact ⟨hR, hdiff, remainder_le_tight_packed hM hT hn hL hval⟩

theorem false_of_middle_interval_empty {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hR : leadingPlace n M ≤ remainderSum (b :: rest) M)
    (hempty :
      tightPackedRemainderBound M (digitLength n - digitLength M) <
        max (leadingPlace n M)
          (M * leadingPlace n M -
            maxBlockCount (b :: rest) M * Nat.factorial M)) : False := by
  obtain ⟨hplace, hdiff, hpack⟩ :=
    remainder_mem_middle_interval hM hT hS hn hL hval hR
  have hlow :
      max (leadingPlace n M)
          (M * leadingPlace n M -
            maxBlockCount (b :: rest) M * Nat.factorial M) ≤
        remainderSum (b :: rest) M :=
    max_le hplace hdiff
  exact (Nat.not_lt_of_ge (le_trans hlow hpack)) hempty

/-- The remaining middle-band cases after the tail-length lower bound, the multiplicity
bounds, and the remainder interval. -/
def LargeRemainderMiddleBandTight : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    8 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength n ≤ 2 * M ^ 2 + 2 →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
    leadingPlace n M ≤
      (digitLength n - digitLength M) * Nat.factorial (M - 1) →
    Nat.factorial M < (M + 1) * leadingPlace n M →
    leadingPlace n M ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) →
    M * leadingPlace n M -
        maxBlockCount (b :: rest) M * Nat.factorial M ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) →
    maxBlockCount (b :: rest) M * Nat.factorial (M - 1) < leadingPlace n M →
    digitLength (Nat.factorial M) - 1 <
      (digitLength n - digitLength M) + digitLength (M + 1) →
    digitLength n - digitLength M <
      digitLength (digitLength n - digitLength M) +
        digitLength (Nat.factorial (M - 1)) →
    (leadingPlace n M ≤ 2 * Nat.factorial (M - 1) →
      maxBlockCount (b :: rest) M = 1) →
    (maxBlockCount (b :: rest) M = 1 →
      M * leadingPlace n M - Nat.factorial M ≤
        (digitLength n - digitLength M) * Nat.factorial (M - 1)) →
    (maxBlockCount (b :: rest) M = 1 →
      M * leadingPlace n M - Nat.factorial M ≤
        tightPackedRemainderBound M (digitLength n - digitLength M)) →
    digitLength (Nat.factorial M) - digitLength M ≤
      digitLength n - digitLength M →
    maxBlockCount (b :: rest) M ≤
      leadingPlace n M / Nat.factorial (M - 1) →
    maxBlockCount (b :: rest) M ≤
      ((M + 1) * leadingPlace n M - 1) / Nat.factorial M →
    maxBlockCount (b :: rest) M ≤ digitLength n →
    (2 ≤ maxBlockCount (b :: rest) M →
      2 * Nat.factorial (M - 1) < leadingPlace n M) →
    ((digitLength n - digitLength M) * Nat.factorial (M - 2) < leadingPlace n M →
      1 ≤ ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length) →
    max (leadingPlace n M)
        (M * leadingPlace n M -
          maxBlockCount (b :: rest) M * Nat.factorial M) ≤
      tightPackedRemainderBound M (digitLength n - digitLength M) →
      False

theorem largeRemainderMiddleBand_of_tight
    (h : LargeRemainderMiddleBandTight) : LargeRemainderMiddleBand := by
  intro n M b rest hM8 hT hS hL hval hD hR htail hwin htight hforce hcount
    hshort hlong hforced hcountOne hcountTight
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hM3 : 3 ≤ M := by omega
  have htailLo := tail_length_ge_factorial_digits hM1 hT hS hn hval
  have hcountDiv := count_le_place_div_pred_factorial hM2 hT hS hn hval hR
  have hcountWin := count_le_window_div_factorial hT hS hn hval
  have hcountLen := maxBlockCount_le_digitLength hT M
  have hcountTwo :
      2 ≤ maxBlockCount (b :: rest) M →
        2 * Nat.factorial (M - 1) < leadingPlace n M :=
    fun hm => place_gt_two_pred_factorial_of_count_ge_two hM2 hT hS hn hval hR hm
  have hpred :
      (digitLength n - digitLength M) * Nat.factorial (M - 2) < leadingPlace n M →
        1 ≤ ((b :: rest).filter fun c => decide (blockValue c = M - 1)).length :=
    fun hsmall => exists_pred_block_of_large_remainder hM3 hT hn hL hval hsmall hR
  by_cases hempty :
      tightPackedRemainderBound M (digitLength n - digitLength M) <
        max (leadingPlace n M)
          (M * leadingPlace n M -
            maxBlockCount (b :: rest) M * Nat.factorial M)
  · exact false_of_middle_interval_empty hM3 hT hS hn hL hval hR hempty
  · have hinterval :
        max (leadingPlace n M)
            (M * leadingPlace n M -
              maxBlockCount (b :: rest) M * Nat.factorial M) ≤
          tightPackedRemainderBound M (digitLength n - digitLength M) :=
      Nat.le_of_not_gt hempty
    exact h n M b rest hM8 hT hS hL hval hD hR htail hwin htight hforce hcount
      hshort hlong hforced hcountOne hcountTight htailLo hcountDiv hcountWin
      hcountLen hcountTwo hpred hinterval

theorem largeRemainderResidualTight_of_middleBandTight
    (h : LargeRemainderMiddleBandTight) : LargeRemainderResidualTight :=
  largeRemainderResidualTight_of_middleBand (largeRemainderMiddleBand_of_tight h)

theorem largeRemainderCannotChangeLeadingDigits_of_middleBandTight
    (h : LargeRemainderMiddleBandTight) : LargeRemainderCannotChangeLeadingDigits :=
  largeRemainderCannotChangeLeadingDigits_of_middleBand
    (largeRemainderMiddleBand_of_tight h)

theorem blockValue_decimalDigits (k : ℕ) : blockValue (decimalDigits k) = k := by
  simp [blockValue, decimalDigits, Nat.ofDigits_digits]

theorem blockFactorial_decimalDigits (k : ℕ) :
    blockFactorial (decimalDigits k) = Nat.factorial k := by
  simp [blockFactorial, blockValue_decimalDigits]

/-- Blocks of value `M - 1`, one for each full group of `digitLength (M - 1)` tail digits. -/
def predBlocks (M t : ℕ) : List (List ℕ) :=
  List.replicate (t / digitLength (M - 1)) (decimalDigits (M - 1))

/-- Leftover blocks of value `M - 2`, one for each leftover tail digit. -/
def leftoverBlocks (M t : ℕ) : List (List ℕ) :=
  List.replicate (t % digitLength (M - 1)) (decimalDigits (M - 2))

theorem sum_blockFactorial_replicate (n : ℕ) (b : List ℕ) :
    ((List.replicate n b).map blockFactorial).sum = n * blockFactorial b := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ((List.replicate (n + 1) b).map blockFactorial).sum
          = blockFactorial b + ((List.replicate n b).map blockFactorial).sum := by
            simp [List.replicate_succ]
      _ = blockFactorial b + n * blockFactorial b := by rw [ih]
      _ = n * blockFactorial b + blockFactorial b := Nat.add_comm _ _
      _ = (n + 1) * blockFactorial b := by rw [Nat.succ_mul, Nat.add_comm]

/-- The leading factorial term of the tighter packed bound is attained by blocks of value `M - 1`. -/
theorem leading_packed_term_attained {M t : ℕ} (_hM : 3 ≤ M) :
    ((predBlocks M t).map blockFactorial).sum =
      (t / digitLength (M - 1)) * Nat.factorial (M - 1) := by
  simp [predBlocks, blockFactorial_decimalDigits]

theorem leftover_packed_term_attained {M t : ℕ} (_hM : 3 ≤ M) :
    ((leftoverBlocks M t).map blockFactorial).sum =
      (t % digitLength (M - 1)) * Nat.factorial (M - 2) := by
  simp [leftoverBlocks, blockFactorial_decimalDigits]

/-- The tighter packed bound is attained by the packed configuration of blocks of value
`M - 1` and leftover blocks of value `M - 2`. -/
theorem packed_configuration_sum {M t : ℕ} (hM : 3 ≤ M) :
    ((predBlocks M t ++ leftoverBlocks M t).map blockFactorial).sum =
      tightPackedRemainderBound M t := by
  simp [List.map_append, List.sum_append, leading_packed_term_attained hM,
    leftover_packed_term_attained hM, tightPackedRemainderBound]

/-- The packed configuration occupies exactly the tail length when each leftover block
of value `M - 2` has length `1`. -/
theorem packed_configuration_length {M t : ℕ} (_hM : 3 ≤ M)
    (hleft : (decimalDigits (M - 2)).length = 1) :
    ((predBlocks M t ++ leftoverBlocks M t).map List.length).sum = t := by
  have hd : digitLength (M - 1) = (decimalDigits (M - 1)).length := rfl
  have hpred :
      ((predBlocks M t).map List.length).sum =
        (t / digitLength (M - 1)) * digitLength (M - 1) := by
    simp [predBlocks, hd, Nat.mul_comm]
  have hlo :
      ((leftoverBlocks M t).map List.length).sum = t % digitLength (M - 1) := by
    simp [leftoverBlocks, hleft]
  have hsplit : t = (t / digitLength (M - 1)) * digitLength (M - 1) +
      t % digitLength (M - 1) := by
    have hdpos : 0 < digitLength (M - 1) :=
      digitLength_pos_of_ne_zero (by omega : M - 1 ≠ 0)
    have := Nat.div_add_mod t (digitLength (M - 1))
    rw [Nat.mul_comm]
    exact this.symm
  simp [List.map_append, List.sum_append, hpred, hlo]
  omega

/-- If the remainder equals the tighter packed bound, it equals the packed configuration sum. -/
theorem remainder_eq_packed_configuration_of_eq_tight_packed {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 3 ≤ M)
    (heq :
      remainderSum (b :: rest) M =
        tightPackedRemainderBound M (digitLength n - digitLength M)) :
    remainderSum (b :: rest) M =
      ((predBlocks M (digitLength n - digitLength M) ++
        leftoverBlocks M (digitLength n - digitLength M)).map blockFactorial).sum := by
  rw [heq, packed_configuration_sum hM]

/-- If the remainder equals the tighter packed bound, it is at least the leading packed term. -/
theorem remainder_eq_tight_packed_ge_leading {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (_hM : 3 ≤ M)
    (heq :
      remainderSum (b :: rest) M =
        tightPackedRemainderBound M (digitLength n - digitLength M)) :
    (digitLength n - digitLength M) / digitLength (M - 1) *
        Nat.factorial (M - 1) ≤
      remainderSum (b :: rest) M := by
  rw [heq]
  simp [tightPackedRemainderBound]

/-- If the remainder equals the tighter packed bound, the leftover term is the remaining slack
above the leading packed term. -/
theorem remainder_eq_tight_packed_leftover {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (heq :
      remainderSum (b :: rest) M =
        tightPackedRemainderBound M (digitLength n - digitLength M)) :
    remainderSum (b :: rest) M -
        ((digitLength n - digitLength M) / digitLength (M - 1)) *
          Nat.factorial (M - 1) =
      ((digitLength n - digitLength M) % digitLength (M - 1)) *
        Nat.factorial (M - 2) := by
  rw [heq]
  simp [tightPackedRemainderBound]

end A182478
