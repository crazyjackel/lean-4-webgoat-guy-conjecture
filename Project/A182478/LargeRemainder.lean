import Project.A182478.LeadingValue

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

end A182478
