import Project.Workspace.Palindromic.TwoBlock

/-!
# Palindromic ThreeBlock
-/

namespace A182478

/-- Palindromic members with a three-block leading-largest witness. -/
def PalindromicThreeBlockLeadingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b m c, IsTruncation n [b, m, c] ∧ truncationSum [b, m, c] = n ∧
        LeadingIsLargest [b, m, c] }

/-- Sum of the factorials of the blocks between the leading block and the trailing block. -/
def middleFactorialSum (bs : List (List ℕ)) : ℕ :=
  (bs.map blockFactorial).sum

theorem middleFactorialSum_singleton (m : List ℕ) :
    middleFactorialSum [m] = Nat.factorial (blockValue m) := by
  simp [middleFactorialSum, blockFactorial]

theorem three_block_sum_eq {n M U T : ℕ} {b m c : List ℕ}
    (hS : truncationSum [b, m, c] = n)
    (hM : blockValue b = M) (hU : blockValue m = U) (hTval : blockValue c = T) :
    n = Nat.factorial M + Nat.factorial U + Nat.factorial T := by
  simpa [truncationSum, blockFactorial, hM, hU, hTval, Nat.add_assoc] using hS.symm

theorem three_block_sum_eq_middle {n M T : ℕ} {b m c : List ℕ}
    (hS : truncationSum [b, m, c] = n)
    (hM : blockValue b = M) (hTval : blockValue c = T) :
    n = Nat.factorial M + middleFactorialSum [m] + Nat.factorial T := by
  have hsum := three_block_sum_eq hS hM rfl hTval
  simpa [middleFactorialSum_singleton] using hsum

theorem three_block_digitLength_ge_three {n : ℕ} {b m c : List ℕ}
    (hT : IsTruncation n [b, m, c]) : 3 ≤ digitLength n := by
  have hb : 1 ≤ b.length := List.length_pos_iff.mpr (hT.2.1 b (by simp)).1
  have hm : 1 ≤ m.length := List.length_pos_iff.mpr (hT.2.1 m (by simp)).1
  have hc : 1 ≤ c.length := List.length_pos_iff.mpr (hT.2.1 c (by simp)).1
  have hflat : b ++ m ++ c = decimalDigits n := by
    simpa [List.append_assoc] using hT.2.2
  have : digitLength n = b.length + m.length + c.length := by
    simp [digitLength, ← hflat, List.length_append, Nat.add_assoc]
  omega

theorem three_block_leading_value_ne_one {n : ℕ} {b m c : List ℕ}
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = 1) : False := by
  have hm : blockValue m ≤ 1 :=
    blockValue_le_one_of_leading_one (rest := [m, c]) hL hval (by simp)
  have hc : blockValue c ≤ 1 :=
    blockValue_le_one_of_leading_one (rest := [m, c]) hL hval (by simp)
  have hsum := three_block_sum_eq hS hval rfl rfl
  have hnle : n ≤ 3 := by
    have hmfac : Nat.factorial (blockValue m) ≤ 1 := by
      have : blockValue m = 0 ∨ blockValue m = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hcfac : Nat.factorial (blockValue c) ≤ 1 := by
      have : blockValue c = 0 ∨ blockValue c = 1 := by omega
      rcases this with h | h <;> simp [h]
    have h1 : Nat.factorial 1 = 1 := rfl
    omega
  have hD : 3 ≤ digitLength n := three_block_digitLength_ge_three hT
  have hn0 : n ≠ 0 := by
    intro hz
    have : digitLength n = 0 := by simp [hz, digitLength, decimalDigits]
    omega
  have : 100 ≤ n := by
    have hpow' : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn0
    have : 2 ≤ digitLength n - 1 := by omega
    have : 10 ^ 2 ≤ 10 ^ (digitLength n - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 10) this
    exact le_trans (by decide : 100 ≤ 10 ^ 2) (le_trans this hpow')
  omega

theorem palindromic_last_block_value_ne_zero {n T : ℕ}
    {init : List (List ℕ)} {c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (init ++ [c]))
    (hTval : blockValue c = T) : T ≠ 0 := by
  intro hz
  have hzero : ∀ d ∈ c, d = 0 := blockValue_eq_zero_digits (by simpa [hTval] using hz)
  have hcne : c ≠ [] := (hT.2.1 c (by simp)).1
  have hlastc : c.getLast hcne = 0 := hzero _ (List.getLast_mem hcne)
  have hn := palindromicMember_ne_zero hmem
  have hne : decimalDigits n ≠ [] := by
    intro h
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using h))
  have hflat : init.flatten ++ c = decimalDigits n := by
    simpa [List.flatten_append] using hT.2.2
  have hlastn : (decimalDigits n).getLast hne = c.getLast hcne := by
    have : (init.flatten ++ c).getLast (by simp [hcne]) = c.getLast hcne :=
      List.getLast_append_of_right_ne_nil _ _ hcne
    simpa [hflat] using this
  have hlast := last_digit_eq_mod10 hn hne
  have hmod : n % 10 = 0 := by
    rw [← hlast, hlastn, hlastc]
  exact mod_ne_zero_of_digitReversal_eq hn hmem.2 hmod

theorem three_block_leading_value_ge_two {n M : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M) : 2 ≤ M := by
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := [m, c]) hT hn
  have hM1 : M ≠ 1 := by
    intro h
    exact three_block_leading_value_ne_one hT hS hL (by simpa [hval] using h)
  omega

theorem three_block_values_le_leading {M U T : ℕ} {b m c : List ℕ}
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M) (hU : blockValue m = U) (hTval : blockValue c = T)
    (hM : 2 ≤ M) : U ≤ M ∧ T ≤ M := by
  have hUle := blockValue_le_of_leading_largest (rest := [m, c]) hL
    (by simpa [hval] using hM) (c := m) (by simp)
  have hTle := blockValue_le_of_leading_largest (rest := [m, c]) hL
    (by simpa [hval] using hM) (c := c) (by simp)
  exact ⟨by simpa [hval, hU] using hUle, by simpa [hval, hTval] using hTle⟩

theorem three_block_le_three_mul_factorial {n M U T : ℕ} {b m c : List ℕ}
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M) (hU : blockValue m = U) (hTval : blockValue c = T)
    (hM : 2 ≤ M) :
    n ≤ 3 * Nat.factorial M := by
  have hsum := three_block_sum_eq hS hval hU hTval
  have hle := three_block_values_le_leading hL hval hU hTval hM
  have hUfac : Nat.factorial U ≤ Nat.factorial M := Nat.factorial_le hle.1
  have hTfac : Nat.factorial T ≤ Nat.factorial M := Nat.factorial_le hle.2
  omega

theorem three_block_trailing_eq_digitReversal_of_length_ge {n M T : ℕ}
    {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlen : b.length ≤ c.length) :
    T = digitReversal M := by
  have hM2 := three_block_leading_value_ge_two hmem hT hS hL hval
  have hle := (three_block_values_le_leading hL hval rfl hTval hM2).2
  have hltM : M < 10 ^ digitLength M := lt_pow_digitLength M
  have hltT : T < 10 ^ digitLength M := lt_of_le_of_lt hle hltM
  have hn := palindromicMember_ne_zero hmem
  have hblen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := [m, c]) hT hn hval
  have hlen' : digitLength M ≤ c.length := by omega
  have htrail : IsTruncation n ([b, m] ++ [c]) := by
    simpa using hT
  have hmod := trailing_mod_eq_digitReversal_of_length_ge
    (rest := [m, c]) hmem hT hval htrail hTval hlen'
  have hTmod : T % 10 ^ digitLength M = T := Nat.mod_eq_of_lt hltT
  exact hTmod.symm.trans hmod

theorem three_block_equal_length_last_eq_reverse_first {n : ℕ} {b m c : List ℕ}
    (hT : IsTruncation n [b, m, c]) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hlen : b.length = c.length) :
    c = b.reverse := by
  have hsym : SymmetricBlockLengths [b, m, c] := by
    simp [SymmetricBlockLengths, hlen]
  have hlast := last_block_eq_reverse_first_of_palindrome hT hn hpal hsym
  simpa using hlast

theorem three_block_equal_length_trailing_eq_digitReversal {n M : ℕ}
    {b m c : List ℕ}
    (hT : IsTruncation n [b, m, c]) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hval : blockValue b = M) (hlen : b.length = c.length) :
    blockValue c = digitReversal M := by
  have hc := three_block_equal_length_last_eq_reverse_first hT hn hpal hlen
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits (rest := [m, c]) hT hn
  simp [hc, hb, blockValue, digitReversal]

theorem three_block_not_both_values_ge_five {n M U T : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (_hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 10 ≤ M) :
    ¬ (5 ≤ U ∧ 5 ≤ T) := by
  intro hboth
  have hsum := three_block_sum_eq hS hval hU hTval
  have h10 : 10 ∣ Nat.factorial M :=
    Nat.dvd_trans (ten_dvd_factorial_of_five_le (by omega))
      (Nat.factorial_dvd_factorial (by omega : 5 ≤ M))
  have hU10 : 10 ∣ Nat.factorial U := ten_dvd_factorial_of_five_le hboth.1
  have hT10 : 10 ∣ Nat.factorial T := ten_dvd_factorial_of_five_le hboth.2
  have hnmod : n % 10 = 0 := by
    rw [hsum]
    have hM0 : Nat.factorial M % 10 = 0 := Nat.mod_eq_zero_of_dvd h10
    have hU0 : Nat.factorial U % 10 = 0 := Nat.mod_eq_zero_of_dvd hU10
    have hT0 : Nat.factorial T % 10 = 0 := Nat.mod_eq_zero_of_dvd hT10
    simp [Nat.add_mod, hM0, hU0, hT0]
  have hn := palindromicMember_ne_zero hmem
  exact mod_ne_zero_of_digitReversal_eq hn hmem.2 hnmod

theorem three_block_residue_of_ge_hundred {n M U T : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M) :
    (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M =
      digitReversal M := by
  have hsum := three_block_sum_eq hS hval hU hTval
  have hdvd := ten_pow_dvd_factorial_of_ge_hundred hM
  have hmod : n % 10 ^ digitLength M =
      (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M := by
    rw [hsum, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
    simp
  have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading
    (rest := [m, c]) hmem hT hval
  exact hmod.symm.trans hsuf

theorem three_block_middle_factorial_dvd_of_length_eq {n M U T : ℕ}
    {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (_hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M)
    (hlen : c.length = digitLength M)
    (hfac : Nat.factorial T % 10 ^ digitLength M = T) :
    10 ^ digitLength M ∣ Nat.factorial U := by
  have hres := three_block_residue_of_ge_hundred hmem hT hS hval hU hTval hM
  have hn := palindromicMember_ne_zero hmem
  have hpal : digitReversal n = n := hmem.2
  have hTeq : T = digitReversal M := by
    have htrail : IsTruncation n ([b, m] ++ [c]) := by simpa using hT
    exact trailing_value_eq_digitReversal_of_length_eq
      hmem hT hval htrail hTval hlen
  have hcong : (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M = T := by
    simpa [hTeq] using hres
  have : (Nat.factorial U + T) % 10 ^ digitLength M = T := by
    have hTlt : T < 10 ^ digitLength M := by
      have := digitReversal_lt_pow (M := M)
      simpa [hTeq] using this
    have : (Nat.factorial U + Nat.factorial T % 10 ^ digitLength M) %
        10 ^ digitLength M = T := by
      simpa [Nat.add_mod, hfac] using hcong
    simpa [hfac] using this
  have hUmod : Nat.factorial U % 10 ^ digitLength M = 0 := by
    have hTlt : T < 10 ^ digitLength M := by
      have := digitReversal_lt_pow (M := M)
      simpa [hTeq] using this
    have hsummod : (Nat.factorial U % 10 ^ digitLength M + T) % 10 ^ digitLength M = T := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hTlt] using this
    have hUlt : Nat.factorial U % 10 ^ digitLength M < 10 ^ digitLength M :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    -- If (r + T) % modulus = T and r < modulus, then r = 0.
    by_cases hsmall : Nat.factorial U % 10 ^ digitLength M + T < 10 ^ digitLength M
    · have : Nat.factorial U % 10 ^ digitLength M + T = T := by
        simpa [Nat.mod_eq_of_lt hsmall] using hsummod
      omega
    · have hge : 10 ^ digitLength M ≤ Nat.factorial U % 10 ^ digitLength M + T :=
        Nat.le_of_not_gt hsmall
      have hsub : (Nat.factorial U % 10 ^ digitLength M + T) % 10 ^ digitLength M =
          Nat.factorial U % 10 ^ digitLength M + T - 10 ^ digitLength M := by
        have hlt2 : Nat.factorial U % 10 ^ digitLength M + T <
            2 * 10 ^ digitLength M := by
          have : T < 10 ^ digitLength M := hTlt
          omega
        rw [Nat.mod_eq_sub_mod hge]
        exact Nat.mod_eq_of_lt (by omega)
      have : Nat.factorial U % 10 ^ digitLength M + T - 10 ^ digitLength M = T := by
        simpa [hsub] using hsummod
      omega
  exact Nat.dvd_of_mod_eq_zero hUmod

theorem ten_pow_dvd_factorial_of_ge_five_mul {v d : ℕ} (_hd : 1 ≤ d)
    (hv : 5 * d ≤ v) : 10 ^ d ∣ Nat.factorial v := by
  have h5le : 5 * d ≤ v := hv
  have h2le : 2 * d ≤ v := by
    have : 2 * d ≤ 5 * d := Nat.mul_le_mul_right _ (by decide)
    exact le_trans this h5le
  have h5 := pow_dvd_factorial_of_multiples (p := 5) (by decide) h5le
  have h2 := pow_dvd_factorial_of_multiples (p := 2) (by decide) h2le
  have hcop : Nat.Coprime (2 ^ d) (5 ^ d) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have hmul : 2 ^ d * 5 ^ d ∣ Nat.factorial v :=
    hcop.mul_dvd_of_dvd_of_dvd h2 h5
  have h10 : 10 ^ d = 2 ^ d * 5 ^ d := by
    have : (10 : ℕ) = 2 * 5 := by decide
    rw [this, Nat.mul_pow]
  simpa [h10] using hmul

theorem three_block_not_both_ge_five_mul_digitLength {n M U T : ℕ}
    {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M)
    (hUge : 5 * digitLength M ≤ U)
    (hTge : 5 * digitLength M ≤ T) : False := by
  have hres := three_block_residue_of_ge_hundred hmem hT hS hval hU hTval hM
  have hd : 1 ≤ digitLength M := by
    have : 3 ≤ digitLength M := by
      have hlt : M < 10 ^ digitLength M := lt_pow_digitLength M
      by_contra h
      have : digitLength M ≤ 2 := by omega
      have : 10 ^ digitLength M ≤ 10 ^ 2 :=
        Nat.pow_le_pow_right (by decide : 0 < 10) this
      have : M < 100 := lt_of_lt_of_le hlt (by simpa using this)
      omega
    omega
  have hUdvd := ten_pow_dvd_factorial_of_ge_five_mul hd hUge
  have hTdvd := ten_pow_dvd_factorial_of_ge_five_mul hd hTge
  have hsum0 : (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M = 0 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hUdvd, Nat.mod_eq_zero_of_dvd hTdvd]
    simp
  have hrev0 : digitReversal M = 0 := by
    have hlt : digitReversal M < 10 ^ digitLength M := digitReversal_lt_pow
    have hmod0 : digitReversal M % 10 ^ digitLength M = 0 := by
      rw [← hres, Nat.mod_mod]
      exact hsum0
    rwa [Nat.mod_eq_of_lt hlt] at hmod0
  have hM0 : M ≠ 0 := by omega
  have hdigits : ∀ x ∈ decimalDigits M, x = 0 := by
    intro x hx
    exact Nat.digits_zero_of_eq_zero (by decide : 10 ≠ 0)
      (by simpa [digitReversal] using hrev0) x hx
  obtain ⟨d, ds, hdig, hdne⟩ := first_digit_ne_zero hM0
  have : d = 0 := hdigits d (by simp [hdig])
  exact hdne this

/-- Three-block palindromic leading-largest members whose middle value is at most
`4`, whose trailing block has length `digitLength M`, and whose middle factorial
is divisible by `10 ^ digitLength M` when `M ≥ 100`. -/
def PalindromicThreeBlockSmallMiddleMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b m c, IsTruncation n [b, m, c] ∧ truncationSum [b, m, c] = n ∧
        LeadingIsLargest [b, m, c] ∧ blockValue m ≤ 4 ∧
        c.length = digitLength (blockValue b) ∧
        (100 ≤ blockValue b →
          10 ^ digitLength (blockValue b) ∣ Nat.factorial (blockValue m)) }

theorem three_block_small_middle_not_ge_hundred {M U : ℕ}
    (_hM : 100 ≤ M)
    (hUle : U ≤ 4)
    (hdvd : 10 ^ digitLength M ∣ Nat.factorial U) : False := by
  have hUle24 : Nat.factorial U ≤ 24 := by
    interval_cases U <;> decide
  have hdig : 3 ≤ digitLength M := by
    have hlt : M < 10 ^ digitLength M := lt_pow_digitLength M
    by_contra h
    have : digitLength M ≤ 2 := by omega
    have : 10 ^ digitLength M ≤ 10 ^ 2 :=
      Nat.pow_le_pow_right (by decide : 0 < 10) this
    have : M < 100 := lt_of_lt_of_le hlt (by simpa using this)
    omega
  have hpow : 1000 ≤ 10 ^ digitLength M := by
    have : 10 ^ 3 ≤ 10 ^ digitLength M :=
      Nat.pow_le_pow_right (by decide : 0 < 10) hdig
    simpa using this
  have hge : 10 ^ digitLength M ≤ Nat.factorial U :=
    Nat.le_of_dvd (Nat.factorial_pos U) hdvd
  have : 1000 ≤ Nat.factorial U := le_trans hpow hge
  omega

theorem three_block_small_middle_leading_value_le_ninetynine {n M : ℕ}
    {b m c : List ℕ}
    (_hmem : n ∈ PalindromicMembers)
    (_hT : IsTruncation n [b, m, c])
    (_hS : truncationSum [b, m, c] = n)
    (_hval : blockValue b = M)
    (hUle : blockValue m ≤ 4)
    (_hlen : c.length = digitLength M)
    (hdvd : 100 ≤ M → 10 ^ digitLength M ∣ Nat.factorial (blockValue m)) :
    M ≤ 99 := by
  by_contra hgt
  have hge : 100 ≤ M := by omega
  exact three_block_small_middle_not_ge_hundred hge hUle (hdvd hge)

theorem palindromicThreeBlockSmallMiddle_finite :
    PalindromicThreeBlockSmallMiddleMembers.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, m, c, hT, hS, hL, hUle, hlen, hdvd⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨[b, m, c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 99 :=
    three_block_small_middle_leading_value_le_ninetynine hmem hT hS rfl hUle hlen hdvd
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, m, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [m, c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

theorem thousand_mul_cube_le_factorial_of_ge_twelve {M : ℕ} (hM : 12 ≤ M) :
    1000 * M ^ 3 ≤ Nat.factorial M := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ M hM ih =>
    have hsq : (M + 1) ^ 2 ≤ M ^ 3 := by
      have : (M + 1) ^ 2 ≤ 2 * M ^ 2 := by nlinarith
      have : 2 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by omega)
      have : M * M ^ 2 = M ^ 3 := by ring
      omega
    have hcube : (M + 1) ^ 3 ≤ (M + 1) * M ^ 3 := by
      have : (M + 1) ^ 3 = (M + 1) * (M + 1) ^ 2 := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ hsq
    have hmul : 1000 * (M + 1) ^ 3 ≤ (M + 1) * (1000 * M ^ 3) := by
      have := Nat.mul_le_mul_left 1000 hcube
      simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using this
    have hfac : (M + 1) * (1000 * M ^ 3) ≤ (M + 1) * Nat.factorial M :=
      Nat.mul_le_mul_left _ ih
    have : 1000 * (M + 1) ^ 3 ≤ (M + 1) * Nat.factorial M :=
      le_trans hmul hfac
    simpa [Nat.factorial_succ, Nat.mul_comm] using this

/-- Three-block palindromic leading-largest members whose middle and trailing
blocks are at most as long as the leading block, and whose middle block does
not start with zero. -/
def PalindromicThreeBlockShortMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b m c, IsTruncation n [b, m, c] ∧ truncationSum [b, m, c] = n ∧
        LeadingIsLargest [b, m, c] ∧ m.length ≤ b.length ∧ c.length ≤ b.length ∧
        ∀ hne : m ≠ [], m.head hne ≠ 0 }

theorem three_block_short_digitLength_le {n M : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hmle : m.length ≤ b.length)
    (hcle : c.length ≤ b.length)
    (hhead : ∀ hne : m ≠ [], m.head hne ≠ 0) :
    digitLength n ≤ 3 * digitLength M := by
  have hn := palindromicMember_ne_zero hmem
  have hblen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := [m, c]) hT hn hval
  have hmne : m ≠ [] := (hT.2.1 m (by simp)).1
  have hhd := hhead hmne
  have hM2 := three_block_leading_value_ge_two hmem hT hS hL hval
  have hUle : blockValue m ≤ M :=
    (three_block_values_le_leading hL hval rfl rfl hM2).1
  have hblock : IsBlock m := hT.2.1 m (by simp)
  have hcanon : m = decimalDigits (blockValue m) := by
    have hnodigits : ∀ x ∈ m.reverse, x < 10 := by
      intro x hx
      exact hblock.2 x (List.mem_reverse.mp hx)
    have hlast : ∀ hne : m.reverse ≠ [], m.reverse.getLast hne ≠ 0 := by
      intro hne
      have : m.reverse.getLast hne = m.head hmne := by
        simp [List.getLast_reverse]
      simpa [this] using hhd
    have hdigits : Nat.digits 10 (blockValue m) = m.reverse := by
      have hdig := Nat.digits_ofDigits 10 (by decide : 1 < 10) m.reverse
        hnodigits hlast
      simpa [blockValue] using hdig
    rw [decimalDigits, hdigits, List.reverse_reverse]
  have hmlen : m.length = digitLength (blockValue m) := by
    calc
      m.length = (decimalDigits (blockValue m)).length :=
        congrArg List.length hcanon
      _ = digitLength (blockValue m) := rfl
  have hU0 : blockValue m ≠ 0 := by
    intro hz
    have hzeros := blockValue_eq_zero_digits hz
    have : m.head hmne = 0 := hzeros _ (List.head_mem hmne)
    exact hhd this
  have hmono : digitLength (blockValue m) ≤ digitLength M :=
    digitLength_mono hUle
  have hflat : b ++ m ++ c = decimalDigits n := by
    simpa [List.append_assoc] using hT.2.2
  have hD : digitLength n = b.length + m.length + c.length := by
    simp [digitLength, ← hflat, List.length_append, Nat.add_assoc]
  omega

theorem three_block_short_leading_value_le_eleven {n M : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hmle : m.length ≤ b.length)
    (hcle : c.length ≤ b.length)
    (hhead : ∀ hne : m ≠ [], m.head hne ≠ 0) :
    M ≤ 11 := by
  have hD := three_block_short_digitLength_le hmem hT hS hL hval hmle hcle hhead
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := [m, c]) hT hn
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hpow : 10 ^ digitLength n ≤ 10 ^ (3 * digitLength M) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hD
  have hcube : 10 ^ (3 * digitLength M) = (10 ^ digitLength M) ^ 3 := by
    rw [Nat.mul_comm, Nat.pow_mul]
  have hbase := ten_pow_digitLength_le_ten_mul hM0
  have hle : (10 ^ digitLength M) ^ 3 ≤ (10 * M) ^ 3 :=
    Nat.pow_le_pow_left hbase 3
  have hmul : (10 * M) ^ 3 = 1000 * M ^ 3 := by
    rw [Nat.mul_pow]
  have hnlt' : n < 1000 * M ^ 3 := by
    have : n < 10 ^ (3 * digitLength M) := lt_of_lt_of_le hnlt hpow
    have : n < (10 ^ digitLength M) ^ 3 := by simpa [hcube] using this
    have : n < (10 * M) ^ 3 := lt_of_lt_of_le this hle
    simpa [hmul] using this
  have hM2 := three_block_leading_value_ge_two hmem hT hS hL hval
  have hgefac : Nat.factorial M ≤ n := by
    have hsum := three_block_sum_eq hS hval rfl rfl
    omega
  by_contra hgt
  have hge : 12 ≤ M := by omega
  have hfac := thousand_mul_cube_le_factorial_of_ge_twelve hge
  have : Nat.factorial M < 1000 * M ^ 3 := lt_of_le_of_lt hgefac hnlt'
  exact (Nat.not_lt_of_ge hfac) this

theorem palindromicThreeBlockShort_finite :
    PalindromicThreeBlockShortMembers.Finite := by
  refine (palindromicLeading_finite_of_value_le 11).subset ?_
  intro n hn
  obtain ⟨hpal, b, m, c, hT, hS, hL, hmle, hcle, hhead⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨[b, m, c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 11 :=
    three_block_short_leading_value_le_eleven hmem hT hS hL rfl hmle hcle hhead
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, m, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [m, c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Leading values of three-block palindromic leading-largest witnesses are bounded.
This remains the condition needed for finiteness of the whole three-block class. -/
def PalindromicThreeBlockLeadingValueBounded : Prop :=
  ∃ B : ℕ, ∀ n b m c,
    n ∈ PalindromicThreeBlockLeadingMembers →
    IsTruncation n [b, m, c] →
    truncationSum [b, m, c] = n →
    LeadingIsLargest [b, m, c] →
    blockValue b ≤ B

theorem palindromicThreeBlockLeading_finite_of_bound
    (hB : PalindromicThreeBlockLeadingValueBounded) :
    PalindromicThreeBlockLeadingMembers.Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicLeading_finite_of_value_le B).subset ?_
  intro n hn
  obtain ⟨hpal, b, m, c, hT, hS, hL⟩ := hn
  let M := blockValue b
  have hM : blockValue b ≤ B := hB n b m c ⟨hpal, b, m, c, hT, hS, hL⟩ hT hS hL
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, m, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [m, c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Witnesses with at least four blocks remain outside the three-block result.
The next step is the n-block case. -/
def PalindromicThreeBlockLeadingFinite : Prop :=
  PalindromicThreeBlockLeadingMembers.Finite

theorem palindromicThreeBlockLeadingFinite_of_bound
    (hB : PalindromicThreeBlockLeadingValueBounded) :
    PalindromicThreeBlockLeadingFinite :=
  palindromicThreeBlockLeading_finite_of_bound hB

theorem three_block_trailing_value_ne_zero {n T : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hTval : blockValue c = T) : T ≠ 0 :=
  palindromic_last_block_value_ne_zero (init := [b, m]) hmem (by simpa using hT) hTval

theorem three_block_short_length_digitLength_le {n M : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hval : blockValue b = M)
    (hmle : m.length ≤ b.length)
    (hcle : c.length ≤ b.length) :
    digitLength n ≤ 3 * digitLength M := by
  have hn := palindromicMember_ne_zero hmem
  have hblen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := [m, c]) hT hn hval
  have hflat : b ++ m ++ c = decimalDigits n := by
    simpa [List.append_assoc] using hT.2.2
  have hD : digitLength n = b.length + m.length + c.length := by
    simp [digitLength, ← hflat, List.length_append, Nat.add_assoc]
  omega

theorem three_block_short_length_leading_value_le_eleven {n M : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (_hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hmle : m.length ≤ b.length)
    (hcle : c.length ≤ b.length) :
    M ≤ 11 := by
  have hD := three_block_short_length_digitLength_le hmem hT hval hmle hcle
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := [m, c]) hT hn
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hpow : 10 ^ digitLength n ≤ 10 ^ (3 * digitLength M) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hD
  have hcube : 10 ^ (3 * digitLength M) = (10 ^ digitLength M) ^ 3 := by
    rw [Nat.mul_comm, Nat.pow_mul]
  have hbase := ten_pow_digitLength_le_ten_mul hM0
  have hle : (10 ^ digitLength M) ^ 3 ≤ (10 * M) ^ 3 :=
    Nat.pow_le_pow_left hbase 3
  have hmul : (10 * M) ^ 3 = 1000 * M ^ 3 := by
    rw [Nat.mul_pow]
  have hnlt' : n < 1000 * M ^ 3 := by
    have : n < 10 ^ (3 * digitLength M) := lt_of_lt_of_le hnlt hpow
    have : n < (10 ^ digitLength M) ^ 3 := by simpa [hcube] using this
    have : n < (10 * M) ^ 3 := lt_of_lt_of_le this hle
    simpa [hmul] using this
  have hgefac : Nat.factorial M ≤ n := by
    have hsum := three_block_sum_eq hS hval rfl rfl
    omega
  by_contra hgt
  have hge : 12 ≤ M := by omega
  have hfac := thousand_mul_cube_le_factorial_of_ge_twelve hge
  have : Nat.factorial M < 1000 * M ^ 3 := lt_of_le_of_lt hgefac hnlt'
  exact (Nat.not_lt_of_ge hfac) this

/-- Three-block palindromic leading-largest members whose middle and trailing
blocks are at most as long as the leading block. -/
def PalindromicThreeBlockShortLengthMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b m c, IsTruncation n [b, m, c] ∧ truncationSum [b, m, c] = n ∧
        LeadingIsLargest [b, m, c] ∧ m.length ≤ b.length ∧ c.length ≤ b.length }

theorem palindromicThreeBlockShortLength_finite :
    PalindromicThreeBlockShortLengthMembers.Finite := by
  refine (palindromicLeading_finite_of_value_le 11).subset ?_
  intro n hn
  obtain ⟨hpal, b, m, c, hT, hS, hL, hmle, hcle⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨[b, m, c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 11 :=
    three_block_short_length_leading_value_le_eleven hmem hT hS hL rfl hmle hcle
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, m, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [m, c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

theorem three_block_not_both_le_four_of_trailing_ge {n M U T : ℕ} {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hU : blockValue m = U)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M)
    (hlen : b.length ≤ c.length)
    (hUle : U ≤ 4)
    (hTle : T ≤ 4) : False := by
  have hTeq := three_block_trailing_eq_digitReversal_of_length_ge
    hmem hT hS hL hval hTval hlen
  have hres := three_block_residue_of_ge_hundred hmem hT hS hval hU hTval hM
  have hsumeq : (Nat.factorial U + Nat.factorial T) % 10 ^ digitLength M = T := by
    simpa [hTeq] using hres
  have hUle24 : Nat.factorial U ≤ 24 := by
    interval_cases U <;> decide
  have hTle24 : Nat.factorial T ≤ 24 := by
    interval_cases T <;> decide
  have hdig : 3 ≤ digitLength M := by
    have hlt : M < 10 ^ digitLength M := lt_pow_digitLength M
    by_contra h
    have : digitLength M ≤ 2 := by omega
    have : 10 ^ digitLength M ≤ 10 ^ 2 :=
      Nat.pow_le_pow_right (by decide : 0 < 10) this
    have : M < 100 := lt_of_lt_of_le hlt (by simpa using this)
    omega
  have hpow : 1000 ≤ 10 ^ digitLength M := by
    have : 10 ^ 3 ≤ 10 ^ digitLength M :=
      Nat.pow_le_pow_right (by decide : 0 < 10) hdig
    simpa using this
  have hlt : Nat.factorial U + Nat.factorial T < 10 ^ digitLength M := by
    omega
  have hsumT : Nat.factorial U + Nat.factorial T = T := by
    simpa [Nat.mod_eq_of_lt hlt] using hsumeq
  have hTne : T ≠ 0 := three_block_trailing_value_ne_zero hmem hT hTval
  have hTfac : T ≤ Nat.factorial T := Nat.self_le_factorial T
  have hUpos : 1 ≤ Nat.factorial U := Nat.succ_le_of_lt (Nat.factorial_pos U)
  omega

/-- Three-block palindromic leading-largest members whose trailing block is at
least as long as the leading block, and whose middle and trailing values are
both at most `4`. -/
def PalindromicThreeBlockLongTrailingSmallValues : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b m c, IsTruncation n [b, m, c] ∧ truncationSum [b, m, c] = n ∧
        LeadingIsLargest [b, m, c] ∧ b.length ≤ c.length ∧
        blockValue m ≤ 4 ∧ blockValue c ≤ 4 }

theorem three_block_long_trailing_small_values_le_ninetynine {n M : ℕ}
    {b m c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, m, c])
    (hS : truncationSum [b, m, c] = n)
    (hL : LeadingIsLargest [b, m, c])
    (hval : blockValue b = M)
    (hlen : b.length ≤ c.length)
    (hUle : blockValue m ≤ 4)
    (hTle : blockValue c ≤ 4) :
    M ≤ 99 := by
  by_contra hgt
  exact three_block_not_both_le_four_of_trailing_ge hmem hT hS hL hval rfl rfl
    (by omega) hlen hUle hTle

theorem palindromicThreeBlockLongTrailingSmallValues_finite :
    PalindromicThreeBlockLongTrailingSmallValues.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, m, c, hT, hS, hL, hlen, hUle, hTle⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨[b, m, c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 99 :=
    three_block_long_trailing_small_values_le_ninetynine hmem hT hS hL rfl hlen hUle hTle
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, m, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [m, c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Remaining three-block palindromic leading-largest witnesses are those whose
middle or trailing block is longer than the leading block, and whose middle and
trailing values are not both at most `4`. A bound on the leading value of the
whole three-block class remains `PalindromicThreeBlockLeadingValueBounded`.
Witnesses with at least four blocks remain outside the three-block result.
The next step is the n-block case. -/
def PalindromicThreeBlockRemainingValueBounded : Prop :=
  PalindromicThreeBlockLeadingValueBounded

theorem palindromicThreeBlockLeading_finite_of_remaining
    (hB : PalindromicThreeBlockRemainingValueBounded) :
    PalindromicThreeBlockLeadingMembers.Finite :=
  palindromicThreeBlockLeading_finite_of_bound hB

end A182478
