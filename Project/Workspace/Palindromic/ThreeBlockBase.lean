import Project.Workspace.Palindromic.TwoBlockBase

/-!
# Three-block palindromic base

The remaining three-block leading-largest witnesses are split by block length.
Short blocks are already bounded. A long trailing block forces the trailing
value to be the digit reversal of the leading value, and the residue then
bounds the leading value except when that reversal is `1` or `2`.
-/

namespace A182478

theorem three_block_digitLength_eq {n : ℕ} {b m c : List ℕ}
    (hT : IsTruncation n [b, m, c]) :
    digitLength n = b.length + m.length + c.length := by
  have hflat : b ++ m ++ c = decimalDigits n := by
    simpa [List.append_assoc] using hT.2.2
  simp [digitLength, ← hflat, List.length_append, Nat.add_assoc]

theorem self_lt_ten_pow_div_five {T : ℕ} (hT : 15 ≤ T) :
    T < 10 ^ (T / 5) := by
  have hdiv : 3 ≤ T / 5 := by
    have : 15 / 5 ≤ T / 5 := Nat.div_le_div_right hT
    simpa using this
  have hten : 10 * (T / 5) ≤ 10 ^ (T / 5) := by
    have hbase : ∀ m, 2 ≤ m → 10 * m ≤ 10 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have : 10 * (m + 1) = 10 * m + 10 := by ring
        have hpow : 10 ^ (m + 1) = 10 ^ m * 10 := Nat.pow_succ _ _
        have : 10 * m + 10 ≤ 10 ^ m * 10 := by
          have : 10 ≤ 9 * 10 ^ m := by
            have : 1 ≤ 10 ^ m := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
            omega
          omega
        omega
    exact hbase (T / 5) (by omega)
  have hle : T ≤ 5 * (T / 5) + 4 := by
    have := Nat.div_add_mod T 5
    have : T % 5 ≤ 4 := Nat.le_of_lt_succ (Nat.mod_lt T (by decide))
    omega
  have hlt : 5 * (T / 5) + 4 < 10 * (T / 5) := by omega
  omega

theorem factorial_values_of_le_four {U : ℕ} (hU : U ≤ 4) :
    Nat.factorial U = 1 ∨ Nat.factorial U = 2 ∨
      Nat.factorial U = 6 ∨ Nat.factorial U = 24 := by
  have : U = 0 ∨ U = 1 ∨ U = 2 ∨ U = 3 ∨ U = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl (by decide)))
  · exact Or.inr (Or.inr (Or.inr (by decide)))

theorem factorial_mod_ten_of_le_four {U : ℕ} (hU : U ≤ 4) :
    Nat.factorial U % 10 = 1 ∨ Nat.factorial U % 10 = 2 ∨
      Nat.factorial U % 10 = 6 ∨ Nat.factorial U % 10 = 4 := by
  rcases factorial_values_of_le_four hU with h | h | h | h <;> simp [h]

theorem mod_pow_eq_of_mod_pow_eq {x y d e : ℕ} (he : e ≤ d)
    (h : x % 10 ^ d = y % 10 ^ d) :
    x % 10 ^ e = y % 10 ^ e := by
  have hdvd : 10 ^ e ∣ 10 ^ d := Nat.pow_dvd_pow 10 he
  have hx : x % 10 ^ e = (x % 10 ^ d) % 10 ^ e :=
    (Nat.mod_mod_of_dvd x hdvd).symm
  have hy : y % 10 ^ e = (y % 10 ^ d) % 10 ^ e :=
    (Nat.mod_mod_of_dvd y hdvd).symm
  rw [hx, hy, h]

theorem three_block_mod_ten_eq_residue {n M U T : ℕ} {b m c : List ℕ}
    (_hmem : n ∈ PalindromicMembers)
    (_hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 10 ≤ M) :
    n % 10 = (Nat.factorial U + Nat.factorial T) % 10 := by
  have hsum := three_block_sum_eq hS hval hU hTval
  have h10 : 10 ∣ Nat.factorial M :=
    Nat.dvd_trans (ten_dvd_factorial_of_five_le (by omega))
      (Nat.factorial_dvd_factorial (by omega : 5 ≤ M))
  rw [hsum, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd h10]
  simp

theorem three_block_mod_hundred_eq_residue {n M U T : ℕ} {b m c : List ℕ}
    (hS : truncationSum [b, m, c] = n)
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 10 ≤ M) :
    n % 100 = (Nat.factorial U + Nat.factorial T) % 100 := by
  have hsum := three_block_sum_eq hS hval hU hTval
  have h100 : 100 ∣ Nat.factorial M := hundred_dvd_factorial_of_ten_le hM
  rw [hsum, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd h100]
  simp

theorem three_block_long_trailing_middle_le_four {n M U T : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 10 ≤ M)
    (hT5 : 5 ≤ T) : U ≤ 4 := by
  by_contra hgt
  have hU5 : 5 ≤ U := by omega
  exact three_block_not_both_values_ge_five hmem hT hS hval hU hTval hM ⟨hU5, hT5⟩

theorem three_block_long_trailing_ge_fifteen {n M U T : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M)
    (hlen : b.length ≤ c.length)
    (hT5 : 5 ≤ T) : 15 ≤ T := by
  have hUle := three_block_long_trailing_middle_le_four
    hmem hT hS hval hU hTval (by omega) hT5
  have hTeq := three_block_trailing_eq_digitReversal_of_length_ge
    hmem hT hS hL hval hTval hlen
  have hres := three_block_residue_of_ge_hundred hmem hT hS hval hU hTval hM
  have hcong : (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M = T := by
    simpa [hTeq] using hres
  have hd : 3 ≤ digitLength M := digitLength_ge_three_of_ge_hundred hM
  by_cases hsmall : T ≤ 9
  · have h10T : 10 ∣ Nat.factorial T := ten_dvd_factorial_of_five_le hT5
    have hnmod := three_block_mod_ten_eq_residue
      hmem hT hS hval hU hTval (by omega)
    have hsummod : (Nat.factorial U + Nat.factorial T) % 10 = Nat.factorial U % 10 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h10T]
      simp
    have hnT : n % 10 = T % 10 := by
      have : n % 10 = (n % 10 ^ digitLength M) % 10 := by
        have hdvd : 10 ∣ 10 ^ digitLength M := by
          have : 10 ^ 1 ∣ 10 ^ digitLength M :=
            Nat.pow_dvd_pow 10 (by omega)
          simpa using this
        exact (Nat.mod_mod_of_dvd n hdvd).symm
      have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading
        (rest := [m, c]) hmem hT hval
      rw [this, hsuf, ← hTeq]
    have hTlt : T < 10 := by omega
    have hnU : n % 10 = Nat.factorial U % 10 := by
      rw [hnmod, hsummod]
    have hTU : T = Nat.factorial U % 10 := by
      have : T % 10 = T := Nat.mod_eq_of_lt hTlt
      omega
    have hvals := factorial_mod_ten_of_le_four hUle
    have hT6 : T = 6 := by
      rcases hvals with h | h | h | h <;> omega
    have hU3 : Nat.factorial U = 6 := by
      have : Nat.factorial U % 10 = 6 := by omega
      rcases factorial_values_of_le_four hUle with h | h | h | h <;> simp [h] at this ⊢
    have hsumeq : Nat.factorial U + Nat.factorial T = 726 := by
      have h6 : Nat.factorial 6 = 720 := by decide
      have hT6' : Nat.factorial T = 720 := by simpa [hT6] using h6
      omega
    have hlt : Nat.factorial U + Nat.factorial T < 10 ^ digitLength M := by
      have : 1000 ≤ 10 ^ digitLength M :=
        thousand_le_ten_pow_digitLength_of_ge_hundred hM
      omega
    have : Nat.factorial U + Nat.factorial T = T := by
      simpa [Nat.mod_eq_of_lt hlt] using hcong
    omega
  · have hT10 : 10 ≤ T := by omega
    by_cases hle14 : T ≤ 14
    · have h100T : 100 ∣ Nat.factorial T := hundred_dvd_factorial_of_ten_le hT10
      have hnmod := three_block_mod_hundred_eq_residue hS hval hU hTval (by omega)
      have hsummod : (Nat.factorial U + Nat.factorial T) % 100 = Nat.factorial U % 100 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h100T]
        simp
      have hn100 : n % 100 = T % 100 := by
        have : n % 100 = (n % 10 ^ digitLength M) % 100 := by
          have hdvd : 100 ∣ 10 ^ digitLength M := by
            have : 10 ^ 2 ∣ 10 ^ digitLength M :=
              Nat.pow_dvd_pow 10 (by omega)
            simpa using this
          simpa using (Nat.mod_mod_of_dvd n hdvd).symm
        have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading
          (rest := [m, c]) hmem hT hval
        rw [this, hsuf, ← hTeq]
      have hTlt : T < 100 := by omega
      have hUfac : Nat.factorial U ≤ 24 := factorial_le_twentyfour_of_le_four hUle
      have hUmod : Nat.factorial U % 100 = Nat.factorial U :=
        Nat.mod_eq_of_lt (by omega)
      have : T = Nat.factorial U := by
        have : T % 100 = T := Nat.mod_eq_of_lt hTlt
        omega
      have hvals := factorial_values_of_le_four hUle
      omega
    · omega

theorem three_block_long_trailing_eq_middle_factorial {n M U T : ℕ}
    {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M)
    (hlen : b.length ≤ c.length)
    (hT5 : 5 ≤ T) :
    T = Nat.factorial U := by
  have hUle := three_block_long_trailing_middle_le_four
    hmem hT hS hval hU hTval (by omega) hT5
  have hT15 := three_block_long_trailing_ge_fifteen
    hmem hT hS hL hval hU hTval hM hlen hT5
  have hTeq := three_block_trailing_eq_digitReversal_of_length_ge
    hmem hT hS hL hval hTval hlen
  have hres := three_block_residue_of_ge_hundred hmem hT hS hval hU hTval hM
  have hcong : (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M = T := by
    simpa [hTeq] using hres
  have hdvdT : 10 ^ (T / 5) ∣ Nat.factorial T :=
    ten_pow_div_five_dvd_factorial (by omega)
  have hTltpow : T < 10 ^ (T / 5) := self_lt_ten_pow_div_five hT15
  have hUfac : Nat.factorial U ≤ 24 := factorial_le_twentyfour_of_le_four hUle
  have hUpow : Nat.factorial U < 10 ^ (T / 5) := by
    have : 3 ≤ T / 5 := by
      have : 15 / 5 ≤ T / 5 := Nat.div_le_div_right hT15
      simpa using this
    have : 1000 ≤ 10 ^ (T / 5) := by
      have : 10 ^ 3 ≤ 10 ^ (T / 5) :=
        Nat.pow_le_pow_right (by decide : 0 < 10) this
      simpa using this
    omega
  have hTltM : T < 10 ^ digitLength M := by
    have := digitReversal_lt_pow (M := M)
    simpa [hTeq] using this
  by_cases hle : T / 5 ≤ digitLength M
  · have hcong' :
        (Nat.factorial U + Nat.factorial T) % 10 ^ (T / 5) = T % 10 ^ (T / 5) :=
      mod_pow_eq_of_mod_pow_eq hle (by
        have : T % 10 ^ digitLength M = T := Nat.mod_eq_of_lt hTltM
        simpa [this] using hcong)
    have hmod : (Nat.factorial U + Nat.factorial T) % 10 ^ (T / 5) =
        Nat.factorial U % 10 ^ (T / 5) := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvdT]
      simp
    have : Nat.factorial U % 10 ^ (T / 5) = T := by
      have : T % 10 ^ (T / 5) = T := Nat.mod_eq_of_lt hTltpow
      omega
    have : Nat.factorial U = T := by
      have : Nat.factorial U % 10 ^ (T / 5) = Nat.factorial U :=
        Nat.mod_eq_of_lt hUpow
      omega
    exact this.symm
  · have hge : digitLength M < T / 5 := Nat.lt_of_not_ge hle
    have hdvd : 10 ^ digitLength M ∣ Nat.factorial T :=
      dvd_trans (Nat.pow_dvd_pow 10 (Nat.le_of_lt hge)) hdvdT
    have hmod : (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M =
        Nat.factorial U % 10 ^ digitLength M := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
      simp
    have hUlt : Nat.factorial U < 10 ^ digitLength M := by
      have : 1000 ≤ 10 ^ digitLength M :=
        thousand_le_ten_pow_digitLength_of_ge_hundred hM
      omega
    have : Nat.factorial U = T := by
      have : Nat.factorial U % 10 ^ digitLength M = Nat.factorial U :=
        Nat.mod_eq_of_lt hUlt
      omega
    exact this.symm

theorem ten_pow_five_not_dvd_factorial_twentyfour :
    ¬ 10 ^ 5 ∣ Nat.factorial 24 := by
  decide

theorem three_block_long_trailing_ge_five_leading_value_le {n M T : ℕ}
    {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlen : b.length ≤ c.length)
    (hT5 : 5 ≤ T) :
    M ≤ 9999 := by
  by_cases hMlt : M < 100
  · omega
  · have hM : 100 ≤ M := Nat.le_of_not_gt hMlt
    let U := blockValue m
    have heq := three_block_long_trailing_eq_middle_factorial
      hmem hT hS hL hval rfl hTval hM hlen hT5
    have hUle := three_block_long_trailing_middle_le_four
      hmem hT hS hval rfl hTval (by omega) hT5
    have hT15 := three_block_long_trailing_ge_fifteen
      hmem hT hS hL hval rfl hTval hM hlen hT5
    have hT24 : T = 24 := by
      have hvals := factorial_values_of_le_four hUle
      rcases hvals with h | h | h | h <;> omega
    have hU24 : Nat.factorial U = 24 := by
      have heq' : T = Nat.factorial (blockValue m) := heq
      have : Nat.factorial (blockValue m) = 24 := by
        rw [← heq', hT24]
      simpa [U] using this
    have hres := three_block_residue_of_ge_hundred hmem hT hS hval rfl hTval hM
    have hTeq := three_block_trailing_eq_digitReversal_of_length_ge
      hmem hT hS hL hval hTval hlen
    have hcong : (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M = T := by
      simpa [hTeq] using hres
    have hfac : Nat.factorial T = Nat.factorial 24 := by simp [hT24]
    have hdvd : 10 ^ digitLength M ∣ Nat.factorial 24 := by
      have hsum : (24 + Nat.factorial 24) % 10 ^ digitLength M = 24 := by
        simpa [hU24, hfac, hT24] using hcong
      have hlt : 24 < 10 ^ digitLength M := by
        have : 1000 ≤ 10 ^ digitLength M :=
          thousand_le_ten_pow_digitLength_of_ge_hundred hM
        omega
      have hzero : Nat.factorial 24 % 10 ^ digitLength M = 0 := by
        have hmod : (24 + Nat.factorial 24) % 10 ^ digitLength M =
            (24 + Nat.factorial 24 % 10 ^ digitLength M) % 10 ^ digitLength M := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
        have hsum' :
            (24 + Nat.factorial 24 % 10 ^ digitLength M) % 10 ^ digitLength M = 24 := by
          rw [← hmod, hsum]
        have hr : Nat.factorial 24 % 10 ^ digitLength M < 10 ^ digitLength M :=
          Nat.mod_lt _ (Nat.pow_pos (by decide))
        by_cases hsmall : 24 + Nat.factorial 24 % 10 ^ digitLength M < 10 ^ digitLength M
        · have : 24 + Nat.factorial 24 % 10 ^ digitLength M = 24 := by
            rwa [Nat.mod_eq_of_lt hsmall] at hsum'
          omega
        · have hge : 10 ^ digitLength M ≤ 24 + Nat.factorial 24 % 10 ^ digitLength M :=
            Nat.le_of_not_gt hsmall
          have hsub :
              (24 + Nat.factorial 24 % 10 ^ digitLength M) % 10 ^ digitLength M =
                24 + Nat.factorial 24 % 10 ^ digitLength M - 10 ^ digitLength M := by
            have hlt2 : 24 + Nat.factorial 24 % 10 ^ digitLength M <
                2 * 10 ^ digitLength M := by omega
            rw [Nat.mod_eq_sub_mod hge]
            exact Nat.mod_eq_of_lt (by omega)
          have : 24 + Nat.factorial 24 % 10 ^ digitLength M - 10 ^ digitLength M = 24 := by
            rw [← hsub, hsum']
          omega
      exact Nat.dvd_of_mod_eq_zero hzero
    have hdle : digitLength M ≤ 4 := by
      by_contra hgt
      have h5 : 5 ≤ digitLength M := by omega
      have : 10 ^ 5 ∣ Nat.factorial 24 :=
        dvd_trans (Nat.pow_dvd_pow 10 h5) hdvd
      exact ten_pow_five_not_dvd_factorial_twentyfour this
    have hMltpow : M < 10 ^ digitLength M := lt_pow_digitLength M
    have : 10 ^ digitLength M ≤ 10 ^ 4 :=
      Nat.pow_le_pow_right (by decide : 0 < 10) hdle
    have : M < 10000 := lt_of_lt_of_le hMltpow (by simpa using this)
    omega

theorem three_block_long_trailing_three_impossible {n M U : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = 3)
    (hM : 100 ≤ M)
    (hlen : b.length ≤ c.length)
    (hU5 : 5 ≤ U) : False := by
  have hTeq := three_block_trailing_eq_digitReversal_of_length_ge
    hmem hT hS hL hval hTval hlen
  have hnmod := three_block_mod_ten_eq_residue
    hmem hT hS hval hU hTval (by omega)
  have h10U : 10 ∣ Nat.factorial U := ten_dvd_factorial_of_five_le hU5
  have hsummod : (Nat.factorial U + Nat.factorial 3) % 10 = 6 := by
    have : Nat.factorial 3 = 6 := by decide
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h10U, this]
  have hn6 : n % 10 = 6 := by
    rw [hnmod, hsummod]
  have hn3 : n % 10 = 3 := by
    have hd : 1 ≤ digitLength M := by
      have := digitLength_ge_three_of_ge_hundred hM
      omega
    have : n % 10 = (n % 10 ^ digitLength M) % 10 := by
      have hdvd : 10 ∣ 10 ^ digitLength M := by
        have : 10 ^ 1 ∣ 10 ^ digitLength M := Nat.pow_dvd_pow 10 hd
        simpa using this
      exact (Nat.mod_mod_of_dvd n hdvd).symm
    have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading
      (rest := [m, c]) hmem hT hval
    rw [this, hsuf, ← hTeq]
  omega

theorem three_block_long_trailing_four_impossible {n M U : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = 4)
    (hM : 100 ≤ M)
    (hlen : b.length ≤ c.length)
    (hU5 : 5 ≤ U) : False := by
  have hTeq := three_block_trailing_eq_digitReversal_of_length_ge
    hmem hT hS hL hval hTval hlen
  have hn100 : n % 100 = 4 := by
    have hd : 2 ≤ digitLength M := by
      have := digitLength_ge_three_of_ge_hundred hM
      omega
    have : n % 100 = (n % 10 ^ digitLength M) % 100 := by
      have hdvd : 100 ∣ 10 ^ digitLength M := by
        have : 10 ^ 2 ∣ 10 ^ digitLength M := Nat.pow_dvd_pow 10 hd
        simpa using this
      simpa using (Nat.mod_mod_of_dvd n hdvd).symm
    have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading
      (rest := [m, c]) hmem hT hval
    rw [this, hsuf, ← hTeq]
  have hnmod := three_block_mod_hundred_eq_residue hS hval hU hTval (by omega)
  have hfac4 : Nat.factorial 4 = 24 := by decide
  by_cases hU10 : 10 ≤ U
  · have h100U : 100 ∣ Nat.factorial U := hundred_dvd_factorial_of_ten_le hU10
    have : (Nat.factorial U + Nat.factorial 4) % 100 = 24 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h100U, hfac4]
    omega
  · have hUle : U ≤ 9 := by omega
    have hUcases : U = 5 ∨ U = 6 ∨ U = 7 ∨ U = 8 ∨ U = 9 := by omega
    rcases hUcases with rfl | rfl | rfl | rfl | rfl
    · have : (Nat.factorial 5 + Nat.factorial 4) % 100 = 44 := by decide
      omega
    · have : (Nat.factorial 6 + Nat.factorial 4) % 100 = 44 := by decide
      omega
    · have : (Nat.factorial 7 + Nat.factorial 4) % 100 = 64 := by decide
      omega
    · have : (Nat.factorial 8 + Nat.factorial 4) % 100 = 44 := by decide
      omega
    · have hres := three_block_residue_of_ge_hundred hmem hT hS hval hU hTval hM
      have hcong : (Nat.factorial 9 + Nat.factorial 4) % 10 ^ digitLength M = 4 := by
        simpa [hTeq] using hres
      have hd : 3 ≤ digitLength M := digitLength_ge_three_of_ge_hundred hM
      have hmod1000 : (Nat.factorial 9 + Nat.factorial 4) % 1000 = 4 := by
        have hle : 3 ≤ digitLength M := hd
        have h4 : (4 : ℕ) % 10 ^ digitLength M = 4 := by
          have : 4 < 10 ^ digitLength M := by
            have : 1000 ≤ 10 ^ digitLength M :=
              thousand_le_ten_pow_digitLength_of_ge_hundred hM
            omega
          exact Nat.mod_eq_of_lt this
        have hcong' :
            (Nat.factorial 9 + Nat.factorial 4) % 10 ^ digitLength M =
              4 % 10 ^ digitLength M := by
          rw [h4]
          exact hcong
        have := mod_pow_eq_of_mod_pow_eq (e := 3) hle hcong'
        have h4' : (4 : ℕ) % 1000 = 4 := by decide
        simpa [h4'] using this
      have : (Nat.factorial 9 + Nat.factorial 4) % 1000 = 904 := by decide
      omega

/-- Three-block leading-largest witnesses whose trailing block is at least as
long as the leading block, whose trailing value is `1` or `2`, and whose
middle value is at least `5`. -/
def PalindromicThreeBlockLongTrailingSmallReversal : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b m c, IsTruncation n [b, m, c] ∧ truncationSum [b, m, c] = n ∧
        LeadingIsLargest [b, m, c] ∧ b.length ≤ c.length ∧
        (blockValue c = 1 ∨ blockValue c = 2) ∧ 5 ≤ blockValue m }

/-- Three-block leading-largest witnesses whose middle block is longer than the
leading block and whose trailing block is shorter than the leading block. -/
def PalindromicThreeBlockLongMiddleShortTrailing : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b m c, IsTruncation n [b, m, c] ∧ truncationSum [b, m, c] = n ∧
        LeadingIsLargest [b, m, c] ∧ b.length < m.length ∧ c.length < b.length }

/-- Leading values of the remaining three-block witnesses are bounded. -/
def PalindromicThreeBlockRemainingLengthValueBounded : Prop :=
  ∃ B : ℕ, ∀ n b m c,
    (n ∈ PalindromicThreeBlockLongTrailingSmallReversal ∨
      n ∈ PalindromicThreeBlockLongMiddleShortTrailing) →
    IsTruncation n [b, m, c] →
    truncationSum [b, m, c] = n →
    LeadingIsLargest [b, m, c] →
    blockValue b ≤ B

theorem three_block_leading_value_le_of_remaining {n M B : ℕ} {b m c : List ℕ}
    (hB : ∀ n b m c,
      (n ∈ PalindromicThreeBlockLongTrailingSmallReversal ∨
        n ∈ PalindromicThreeBlockLongMiddleShortTrailing) →
      IsTruncation n [b, m, c] →
      truncationSum [b, m, c] = n →
      LeadingIsLargest [b, m, c] →
      blockValue b ≤ B)
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M) :
    M ≤ max B 9999 := by
  by_cases hshort : m.length ≤ b.length ∧ c.length ≤ b.length
  · have hM : M ≤ 11 :=
      three_block_short_length_leading_value_le_eleven
        hmem hT hS hL hval hshort.1 hshort.2
    omega
  · by_cases hlong : b.length ≤ c.length
    · by_cases hMlt : M ≤ 99
      · omega
      · have hM : 100 ≤ M := by omega
        let U := blockValue m
        let T := blockValue c
        have hTeq := three_block_trailing_eq_digitReversal_of_length_ge
          hmem hT hS hL hval rfl hlong
        by_cases hT5 : 5 ≤ T
        · have : M ≤ 9999 :=
            three_block_long_trailing_ge_five_leading_value_le
              hmem hT hS hL hval rfl hlong hT5
          omega
        · have hTle : T ≤ 4 := by omega
          by_cases hUle : U ≤ 4
          · have : M ≤ 99 :=
              three_block_long_trailing_small_values_le_ninetynine
                hmem hT hS hL hval hlong hUle hTle
            omega
          · have hU5 : 5 ≤ U := by omega
            have hTne : T ≠ 0 := three_block_trailing_value_ne_zero hmem hT rfl
            have hTpos : 1 ≤ T := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hTne)
            have hTcases : T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 4 := by omega
            rcases hTcases with h1 | h2 | h3 | h4
            · have hmem' : n ∈ PalindromicThreeBlockLongTrailingSmallReversal :=
                ⟨hmem.2, b, m, c, hT, hS, hL, hlong, Or.inl h1, hU5⟩
              have hleB : blockValue b ≤ B := hB n b m c (Or.inl hmem') hT hS hL
              have : M ≤ B := by simpa [hval] using hleB
              omega
            · have hmem' : n ∈ PalindromicThreeBlockLongTrailingSmallReversal :=
                ⟨hmem.2, b, m, c, hT, hS, hL, hlong, Or.inr h2, hU5⟩
              have hleB : blockValue b ≤ B := hB n b m c (Or.inl hmem') hT hS hL
              have : M ≤ B := by simpa [hval] using hleB
              omega
            · exact (three_block_long_trailing_three_impossible
                hmem hT hS hL hval rfl (by simpa [T] using h3) hM hlong hU5).elim
            · exact (three_block_long_trailing_four_impossible
                hmem hT hS hL hval rfl (by simpa [T] using h4) hM hlong hU5).elim
    · have hclt : c.length < b.length := Nat.lt_of_not_ge hlong
      have hmlt : b.length < m.length := by
        have : ¬ m.length ≤ b.length := by
          intro hmle
          exact hshort ⟨hmle, Nat.le_of_lt hclt⟩
        exact Nat.lt_of_not_ge this
      have hmem' : n ∈ PalindromicThreeBlockLongMiddleShortTrailing :=
        ⟨hmem.2, b, m, c, hT, hS, hL, hmlt, hclt⟩
      have hleB : blockValue b ≤ B := hB n b m c (Or.inr hmem') hT hS hL
      have : M ≤ B := by simpa [hval] using hleB
      omega

theorem palindromicThreeBlockLeadingValueBounded_of_remaining
    (hrem : PalindromicThreeBlockRemainingLengthValueBounded) :
    PalindromicThreeBlockLeadingValueBounded := by
  obtain ⟨B, hB⟩ := hrem
  refine ⟨max B 9999, ?_⟩
  intro n b m c hmem hT hS hL
  have hpal : digitReversal n = n := hmem.1
  have hmem' : n ∈ PalindromicMembers := ⟨⟨[b, m, c], hT, hS⟩, hpal⟩
  exact three_block_leading_value_le_of_remaining hB hmem' hT hS hL rfl

theorem palindromicBlockCountLeadingValueBounded_three_of_bound
    (hB : PalindromicThreeBlockLeadingValueBounded) :
    PalindromicBlockCountLeadingValueBounded 3 := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro n bs b rest hmem hT hS hL hlen hbs
  obtain ⟨b', m, c, hshape⟩ : ∃ b' m c, bs = [b', m, c] := by
    cases bs with
    | nil =>
      simp at hlen
    | cons x xs =>
      cases xs with
      | nil =>
        simp at hlen
      | cons y ys =>
        cases ys with
        | nil =>
          simp at hlen
        | cons z zs =>
          cases zs with
          | nil => exact ⟨x, y, z, rfl⟩
          | cons _ _ =>
            simp at hlen
  have hb : b = b' := by
    have : b :: rest = [b', m, c] := by simpa [hbs] using hshape
    exact (List.cons.inj this).1
  have hT' : IsTruncation n [b', m, c] := by simpa [hshape] using hT
  have hS' : truncationSum [b', m, c] = n := by simpa [hshape] using hS
  have hL' : LeadingIsLargest [b', m, c] := by simpa [hshape] using hL
  have hmem' : n ∈ PalindromicThreeBlockLeadingMembers :=
    ⟨hmem.1, b', m, c, hT', hS', hL'⟩
  have : blockValue b' ≤ B := hB n b' m c hmem' hT' hS' hL'
  simpa [hb] using this

theorem palindromicThreeBlockLeadingFinite_of_remaining
    (hrem : PalindromicThreeBlockRemainingLengthValueBounded) :
    PalindromicThreeBlockLeadingFinite :=
  palindromicThreeBlockLeadingFinite_of_bound
    (palindromicThreeBlockLeadingValueBounded_of_remaining hrem)

end A182478
