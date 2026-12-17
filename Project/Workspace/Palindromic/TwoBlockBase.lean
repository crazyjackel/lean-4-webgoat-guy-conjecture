import Project.Workspace.Palindromic.BlockCount

/-!
# Two-block palindromic base

Two-block palindromic members are the base case for the block-count induction.
The argument uses block length, factorial growth, and divisibility. A residue
that forces a trailing value below `10` is reused to identify that value with
the leading value.
-/

namespace A182478

/-- Palindromic members with a witnessing truncation of exactly two blocks. -/
def PalindromicTwoBlockMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b c, IsTruncation n [b, c] ∧ truncationSum [b, c] = n }

theorem list_eq_pair_of_length_two {bs : List (List ℕ)} (h : bs.length = 2) :
    ∃ b c, bs = [b, c] := by
  cases bs with
  | nil => simp at h
  | cons b rest =>
    cases rest with
    | nil => simp at h
    | cons c rest' =>
      cases rest' with
      | nil => exact ⟨b, c, rfl⟩
      | cons _ _ =>
        simp at h

theorem two_block_digitLength_eq {n : ℕ} {b c : List ℕ}
    (hT : IsTruncation n [b, c]) :
    digitLength n = b.length + c.length := by
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  simp [digitLength, ← hflat]

theorem leadingIsLargest_two_block_iff {b c : List ℕ} :
    LeadingIsLargest [b, c] ↔ blockFactorial c ≤ blockFactorial b := by
  constructor
  · intro hL
    exact hL c (by simp)
  · intro hle c' hc'
    have : c' = c := by
      simpa using hc'
    subst this
    exact hle

theorem trailingIsLargest_two_block_of_lt {b c : List ℕ}
    (hlt : blockFactorial b < blockFactorial c) :
    TrailingIsLargest [b, c] := by
  intro c' hc'
  have : c' = b := by
    simpa [List.reverse_cons] using hc'
  subst this
  exact Nat.le_of_lt hlt

/-- A two-block witness that is not leading-largest has a strictly larger
trailing factorial, so the witness is trailing-largest. -/
theorem two_block_not_leading_is_trailing {b c : List ℕ}
    (h : ¬ LeadingIsLargest [b, c]) :
    blockFactorial b < blockFactorial c ∧ TrailingIsLargest [b, c] := by
  have hlt : blockFactorial b < blockFactorial c := by
    have : ¬ blockFactorial c ≤ blockFactorial b := by
      intro hle
      exact h ((leadingIsLargest_two_block_iff).mpr hle)
    exact Nat.lt_of_not_ge this
  exact ⟨hlt, trailingIsLargest_two_block_of_lt hlt⟩

theorem two_block_leading_value_ge_one {n M : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hval : blockValue b = M) : 1 ≤ M := by
  have hn := palindromicMember_ne_zero hmem
  have hne : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := [c]) hT hn
  omega

theorem palindromic_mod10_eq_leading_value_of_lt_ten {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (hM : M < 10) :
    n % 10 = M := by
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := rest) hT hn
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits (rest := rest) hT hn
  have hbform : b = [M] := by
    simpa [hb] using decimalDigits_of_lt_ten hM0 hM
  have hne : decimalDigits n ≠ [] := by
    intro hz
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using hz))
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  have hhead : (decimalDigits n).head hne = M := by
    have h1 : (decimalDigits n).head? = some M := by
      rw [← hflat, hbform]
      simp
    have h2 : (decimalDigits n).head? = some ((decimalDigits n).head hne) :=
      List.head?_eq_some_head hne
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  have hlast := palindrome_first_eq_last hn hmem.2 hne
  have hmod := last_digit_eq_mod10 hn hne
  rw [← hmod, ← hlast, hhead]

theorem two_block_short_trailing_impossible_any {n : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hshort : c.length ≤ b.length) : False := by
  let M := blockValue b
  have hM1 := two_block_leading_value_ge_one hmem hT rfl
  have hM : M ≤ 6 :=
    two_block_leading_value_le_six_of_short_trailing hmem hT hS rfl rfl hshort
  have hMlt : M < 10 := by omega
  have hdig : digitLength M = 1 :=
    digitLength_eq_one_of_lt_ten hM1 hMlt
  have hn := palindromicMember_ne_zero hmem
  have hblen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := [c]) hT hn rfl
  have hcpos : 1 ≤ c.length :=
    List.length_pos_iff.mpr (hT.2.1 c (by simp)).1
  have hclen : c.length = 1 := by omega
  have hD : digitLength n = 2 := by
    have := two_block_digitLength_eq hT
    omega
  have hlen2 : n ∈ PalindromicMembersOfLength 2 := ⟨hmem, hD⟩
  rw [palindromicMembersOfLength_two_empty] at hlen2
  exact hlen2.elim

theorem two_block_equal_length_impossible_any {n : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hlen : b.length = c.length) : False :=
  two_block_short_trailing_impossible_any hmem hT hS (by omega)

theorem ten_pow_div_five_dvd_factorial {T : ℕ} (_hT : 5 ≤ T) :
    10 ^ (T / 5) ∣ Nat.factorial T := by
  have h5 : 5 ^ (T / 5) ∣ Nat.factorial T :=
    pow_dvd_factorial_of_multiples (by decide : 1 ≤ 5) (by
      simpa [Nat.mul_comm] using Nat.mul_div_le T 5)
  have h2le : 2 * (T / 5) ≤ T := by
    have h5le : 5 * (T / 5) ≤ T := Nat.mul_div_le T 5
    have : 2 * (T / 5) ≤ 5 * (T / 5) := Nat.mul_le_mul_right _ (by decide)
    exact le_trans this h5le
  have h2 : 2 ^ (T / 5) ∣ Nat.factorial T :=
    pow_dvd_factorial_of_multiples (by decide : 1 ≤ 2) h2le
  have hcop : Nat.Coprime (2 ^ (T / 5)) (5 ^ (T / 5)) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have hmul := hcop.mul_dvd_of_dvd_of_dvd h2 h5
  have h10 : 10 ^ (T / 5) = 2 ^ (T / 5) * 5 ^ (T / 5) := by
    have : (10 : ℕ) = 2 * 5 := by decide
    rw [this, Nat.mul_pow]
  simpa [h10] using hmul

theorem two_block_long_trailing_digitLength_ge_three {n : ℕ} {b c : List ℕ}
    (hT : IsTruncation n [b, c])
    (hlong : b.length < c.length) :
    3 ≤ digitLength n := by
  have hb : 1 ≤ b.length := List.length_pos_iff.mpr (hT.2.1 b (by simp)).1
  have := two_block_digitLength_eq hT
  omega

theorem factorial_lt_pow_digitLength {n M T : ℕ}
    (hsum : n = Nat.factorial M + Nat.factorial T) :
    Nat.factorial T < 10 ^ digitLength n := by
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  omega

theorem two_block_trailing_mod_eq {n T k : ℕ} {b c : List ℕ}
    (hT : IsTruncation n [b, c])
    (hTval : blockValue c = T)
    (hk : k ≤ c.length) :
    T % 10 ^ k = n % 10 ^ k := by
  have htrail : IsTruncation n ([b] ++ [c]) := by simpa using hT
  have := trailing_mod_pow_eq (init := [b]) htrail hk
  simpa [hTval] using this

theorem self_lt_two_mul_ten_pow_pred {m : ℕ} (hm : 1 ≤ m) :
    m < 2 * 10 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hmul : 2 * m ≤ 2 * (2 * 10 ^ (m - 1)) :=
      Nat.mul_le_mul_left 2 (Nat.le_of_lt ih)
    have hpow : 10 ^ m = 10 * 10 ^ (m - 1) := by
      have : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      conv_lhs => rw [this]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hbound : 4 * 10 ^ (m - 1) ≤ 2 * 10 ^ m := by
      rw [hpow]
      have : 4 * 10 ^ (m - 1) ≤ 20 * 10 ^ (m - 1) :=
        Nat.mul_le_mul_right _ (by decide)
      have : 20 * 10 ^ (m - 1) = 2 * (10 * 10 ^ (m - 1)) := by ring
      omega
    have hstep : m + 1 ≤ 2 * m := by omega
    have : m + 1 ≤ 4 * 10 ^ (m - 1) := by omega
    have : m + 1 ≤ 2 * 10 ^ m := le_trans this hbound
    have hpos : 1 ≤ 10 ^ m := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    have : m + 1 < 2 * 10 ^ m := by omega
    simpa using this

theorem two_block_long_trailing_impossible_of_ge_five {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (_hlong : b.length < c.length)
    (hM5 : 5 ≤ M) : False := by
  have hMlt_or : M < 10 ∨ 10 ≤ M := lt_or_ge M 10
  have hsum := two_block_sum_eq hS hval hTval
  have hn := palindromicMember_ne_zero hmem
  have hne : decimalDigits n ≠ [] := by
    intro hz
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using hz))
  by_cases hT5 : 5 ≤ T
  · have h10M : 10 ∣ Nat.factorial M := ten_dvd_factorial_of_five_le hM5
    have h10T : 10 ∣ Nat.factorial T := ten_dvd_factorial_of_five_le hT5
    have hnmod : n % 10 = 0 := by
      rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd h10M, Nat.mod_eq_zero_of_dvd h10T]
    exact mod_ne_zero_of_digitReversal_eq hn hmem.2 hnmod
  · have hTlt : T < 5 := Nat.lt_of_not_ge hT5
    have hT10 : T < 10 := by omega
    have hlast : n % 10 = T := by
      have hmod := trailing_last_digit_eq (init := [b]) (b := c) (by simpa using hT)
      have hTmod : T % 10 = T := Nat.mod_eq_of_lt hT10
      have : blockValue c % 10 = n % 10 := hmod
      rw [hTval, hTmod] at this
      exact this.symm
    rcases hMlt_or with hMlt | hMge
    · have hfirst : n % 10 = M :=
        palindromic_mod10_eq_leading_value_of_lt_ten hmem hT hval hMlt
      have : T = M := by omega
      omega
    · have hlead : LeadingIsLargest [b, c] := by
        refine (leadingIsLargest_two_block_iff).mpr ?_
        have hTle : T ≤ 4 := by omega
        have hfacT : Nat.factorial T ≤ 24 := by
          have : T ≤ 4 := hTle
          have hmono : Nat.factorial T ≤ Nat.factorial 4 := Nat.factorial_le this
          have : Nat.factorial 4 = 24 := by decide
          omega
        have hfacM : 120 ≤ Nat.factorial M := by
          have : Nat.factorial 5 ≤ Nat.factorial M := Nat.factorial_le (by omega)
          have : Nat.factorial 5 = 120 := by decide
          omega
        simpa [blockFactorial, hval, hTval] using
          (le_trans hfacT (le_trans (by decide : 24 ≤ 120) hfacM))
      have hmemL : n ∈ PalindromicTwoBlockLeadingMembers :=
        ⟨hmem.2, b, c, hT, hS, hlead⟩
      rw [palindromicTwoBlockLeading_empty] at hmemL
      exact hmemL.elim

theorem two_block_small_leading_trailing_lt_ten_impossible {n M T : ℕ}
    {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hM : M ≤ 4)
    (hTlt : T < 10) : False := by
  have hlast : n % 10 = T := by
    have hmod := trailing_last_digit_eq (init := [b]) (b := c) (by simpa using hT)
    have hTmod : T % 10 = T := Nat.mod_eq_of_lt hTlt
    have : blockValue c % 10 = n % 10 := hmod
    rw [hTval, hTmod] at this
    exact this.symm
  have hMlt : M < 10 := by omega
  have hfirst : n % 10 = M :=
    palindromic_mod10_eq_leading_value_of_lt_ten hmem hT hval hMlt
  have hTM : T = M := by omega
  have hlead : LeadingIsLargest [b, c] := by
    refine (leadingIsLargest_two_block_iff).mpr ?_
    simp [blockFactorial, hval, hTval, hTM]
  have hmemL : n ∈ PalindromicTwoBlockLeadingMembers :=
    ⟨hmem.2, b, c, hT, hS, hlead⟩
  rw [palindromicTwoBlockLeading_empty] at hmemL
  exact hmemL.elim

theorem two_block_small_leading_impossible_of_trailing_ge_ten {n M T : ℕ}
    {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length)
    (hMle : M ≤ 4)
    (hMne3 : M ≠ 3)
    (hTge : 10 ≤ T) : False := by
  let k := T / 5
  have hk2 : 2 ≤ k := by
    have : 10 / 5 ≤ T / 5 := Nat.div_le_div_right hTge
    simpa [k] using this
  have hdvd : 10 ^ k ∣ Nat.factorial T :=
    ten_pow_div_five_dvd_factorial (by omega)
  have hsum := two_block_sum_eq hS hval hTval
  have hMfac : Nat.factorial M = 1 ∨ Nat.factorial M = 2 ∨ Nat.factorial M = 24 := by
    have hM1 := two_block_leading_value_ge_one hmem hT hval
    have : M = 1 ∨ M = 2 ∨ M = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by decide))
  have hMltpow : Nat.factorial M < 10 ^ k := by
    have : 100 ≤ 10 ^ k := by
      have : 10 ^ 2 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide : 0 < 10) hk2
      simpa using this
    rcases hMfac with h | h | h <;> omega
  have hnmod : n % 10 ^ k = Nat.factorial M := by
    have hmod : (Nat.factorial M + Nat.factorial T) % 10 ^ k =
        Nat.factorial M % 10 ^ k := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
      simp
    rw [hsum, hmod, Nat.mod_eq_of_lt hMltpow]
  have hD3 := two_block_long_trailing_digitLength_ge_three hT hlong
  by_cases hkD : digitLength n ≤ k
  · have hdvdD : 10 ^ digitLength n ∣ Nat.factorial T :=
      dvd_trans (Nat.pow_dvd_pow 10 hkD) hdvd
    have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
    have hltM : Nat.factorial M < 10 ^ digitLength n := by
      have : 1000 ≤ 10 ^ digitLength n := by
        have : 10 ^ 3 ≤ 10 ^ digitLength n :=
          Nat.pow_le_pow_right (by decide : 0 < 10) hD3
        simpa using this
      rcases hMfac with h | h | h <;> omega
    have hnmodD : n % 10 ^ digitLength n = Nat.factorial M := by
      have hmod : (Nat.factorial M + Nat.factorial T) % 10 ^ digitLength n =
          Nat.factorial M % 10 ^ digitLength n := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvdD]
        simp
      have hnmod' : n % 10 ^ digitLength n =
          (Nat.factorial M + Nat.factorial T) % 10 ^ digitLength n := by
        rw [hsum]
      rw [hnmod', hmod, Nat.mod_eq_of_lt hltM]
    have hnEq : n = Nat.factorial M :=
      (Nat.mod_eq_of_lt hnlt).symm.trans hnmodD
    have : Nat.factorial T = 0 := by omega
    exact (Nat.factorial_pos T).ne' this
  · have hklen : k ≤ c.length := by
      have hD := two_block_digitLength_eq hT
      have hn := palindromicMember_ne_zero hmem
      have hblen : b.length = digitLength M :=
        leading_block_length_eq_digitLength (rest := [c]) hT hn hval
      have hM1 := two_block_leading_value_ge_one hmem hT hval
      have hMlt : M < 10 := by omega
      have : digitLength M = 1 := digitLength_eq_one_of_lt_ten hM1 hMlt
      omega
    have hTmod : T % 10 ^ k = Nat.factorial M := by
      have := two_block_trailing_mod_eq hT hTval hklen
      omega
    have hTeq : T = Nat.factorial M ∨ 10 ^ k + Nat.factorial M ≤ T := by
      have hmod : T % 10 ^ k = Nat.factorial M := hTmod
      by_cases hlt : T < 10 ^ k
      · left
        have : T % 10 ^ k = T := Nat.mod_eq_of_lt hlt
        omega
      · right
        have hge : 10 ^ k ≤ T := Nat.le_of_not_gt hlt
        have := Nat.div_add_mod T (10 ^ k)
        have hpos : 1 ≤ T / 10 ^ k := by
          have : 0 < T / 10 ^ k := Nat.div_pos hge (Nat.pow_pos (by decide))
          omega
        have : 10 ^ k ≤ 10 ^ k * (T / 10 ^ k) :=
          Nat.le_mul_of_pos_right _ hpos
        omega
    rcases hTeq with hTsmall | hTbig
    · -- The only remaining candidate is the trailing value equal to `M!`.
      have hM4 : M = 4 := by
        rcases hMfac with h | h | h
        · have : T = 1 := by omega
          omega
        · have : T = 2 := by omega
          omega
        · have : T = 24 := by omega
          have hM1 := two_block_leading_value_ge_one hmem hT hval
          have : M = 1 ∨ M = 2 ∨ M = 4 := by omega
          rcases this with rfl | rfl | rfl
          · have : Nat.factorial 1 = 1 := rfl
            omega
          · have : Nat.factorial 2 = 2 := rfl
            omega
          · rfl
      have hT24 : T = 24 := by
        have : Nat.factorial 4 = 24 := by decide
        omega
      have hnform : n = 4 * 10 ^ (digitLength n - 1) + 24 := by
        have htrail : blockValue c = n % 10 ^ c.length :=
          trailing_value_eq_mod (init := [b]) (by simpa using hT)
        have hD := two_block_digitLength_eq hT
        have hn := palindromicMember_ne_zero hmem
        have hblen : b.length = 1 := by
          have := leading_block_length_eq_digitLength (rest := [c]) hT hn hval
          have hM1 : 1 ≤ M := two_block_leading_value_ge_one hmem hT hval
          have : digitLength M = 1 :=
            digitLength_eq_one_of_lt_ten hM1 (by omega)
          omega
        have hclen : c.length = digitLength n - 1 := by omega
        have hnval : n = 10 ^ c.length * (n / 10 ^ c.length) + n % 10 ^ c.length :=
          (Nat.div_add_mod n (10 ^ c.length)).symm
        have hquot : n / 10 ^ c.length = 4 := by
          have hpref := prefix_window (rest := [c]) hT hn hval
          have hlen : digitLength n - digitLength M = c.length := by
            have : digitLength M = 1 := by
              have hM1 : 1 ≤ M := two_block_leading_value_ge_one hmem hT hval
              exact digitLength_eq_one_of_lt_ten hM1 (by omega)
            omega
          have hdiv := hpref.1
          have hdig : digitLength M = 1 := by
            have hM1 : 1 ≤ M := two_block_leading_value_ge_one hmem hT hval
            exact digitLength_eq_one_of_lt_ten hM1 (by omega)
          have hlen' : digitLength n - 1 = c.length := by
            simpa [hdig] using hlen
          rw [hM4] at hdiv
          have hdig4 : digitLength 4 = 1 := by
            simpa [hM4] using hdig
          rw [hdig4] at hdiv
          simpa [hlen'] using hdiv
        have hmodc : n % 10 ^ c.length = 24 := by
          have : blockValue c = 24 := by simpa [hTval] using hT24
          omega
        rw [hquot, hmodc, hclen] at hnval
        simpa [Nat.mul_comm] using hnval
      have hfac : 4 * 10 ^ (digitLength n - 1) = Nat.factorial 24 := by
        have : n = Nat.factorial 4 + Nat.factorial 24 := by
          simpa [hM4, hT24] using hsum
        have : Nat.factorial 4 = 24 := by decide
        omega
      have hpow : 10 ^ (digitLength n - 1) = 6 * Nat.factorial 23 := by
        have : Nat.factorial 24 = 24 * Nat.factorial 23 := by
          simp [Nat.factorial_succ]
        omega
      have h3 : 3 ∣ Nat.factorial 23 := three_dvd_factorial_of_three_le (by decide)
      have h3pow : 3 ∣ 10 ^ (digitLength n - 1) := by
        have : 3 ∣ 6 * Nat.factorial 23 := dvd_mul_of_dvd_right h3 6
        simpa [hpow] using this
      exact three_not_dvd_pow_ten _ h3pow
    · have hkbig : k ≥ 24 ∨ k < 24 := lt_or_ge k 24 |>.symm
      have hfloor : k = T / 5 := rfl
      have hTlower : 10 ^ k + 1 ≤ T ∨ 10 ^ k + 2 ≤ T ∨ 10 ^ k + 24 ≤ T := by
        rcases hMfac with h | h | h
        · left; omega
        · right; left; omega
        · right; right; omega
      have hdiv : 2 * 10 ^ (k - 1) ≤ T / 5 := by
        have hkpos : 1 ≤ k := by omega
        have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
          have : k = (k - 1) + 1 := (Nat.sub_add_cancel hkpos).symm
          conv_lhs => rw [this]
          rw [Nat.pow_succ, Nat.mul_comm]
        have hbase : 10 ^ k + 1 ≤ T := by
          rcases hTlower with h | h | h <;> omega
        have hle : (10 ^ k + 1) / 5 ≤ T / 5 := Nat.div_le_div_right hbase
        have hcalc : (10 ^ k + 1) / 5 = 2 * 10 ^ (k - 1) := by
          rw [hpow]
          have hmul : 10 * 10 ^ (k - 1) + 1 = 5 * (2 * 10 ^ (k - 1)) + 1 := by ring
          rw [hmul, Nat.mul_add_div (by decide : 0 < 5)]
          simp
        simpa [hcalc] using hle
      have hkle : 2 * 10 ^ (k - 1) ≤ k := by
        simpa [k] using hdiv
      have hkge20 : 20 ≤ 2 * 10 ^ (k - 1) := by
        have : 10 ^ 1 ≤ 10 ^ (k - 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
        have : 10 ≤ 10 ^ (k - 1) := by simpa using this
        omega
      have : 20 ≤ k := le_trans hkge20 hkle
      have hpowbig : k < 2 * 10 ^ (k - 1) :=
        self_lt_two_mul_ten_pow_pred (by omega)
      omega

theorem two_block_leading_three_impossible {n T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hval : blockValue b = 3)
    (hTval : blockValue c = T)
    (_hlong : b.length < c.length) : False := by
  by_cases hTlt : T < 10
  · exact two_block_small_leading_trailing_lt_ten_impossible
      hmem hT hS hval hTval (by decide) hTlt
  · have hTge : 10 ≤ T := Nat.le_of_not_gt hTlt
    have h10 : 10 ∣ Nat.factorial T :=
      ten_dvd_factorial_of_five_le (by omega)
    have hsum := two_block_sum_eq hS hval hTval
    have hnmod : n % 10 = 6 := by
      have : Nat.factorial 3 = 6 := by decide
      rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd h10]
      simp [this]
    have hfirst : n % 10 = 3 :=
      palindromic_mod10_eq_leading_value_of_lt_ten hmem hT hval (by decide)
    omega

theorem two_block_long_trailing_impossible_any {n : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hlong : b.length < c.length) : False := by
  let M := blockValue b
  let T := blockValue c
  have hM1 := two_block_leading_value_ge_one hmem hT rfl
  by_cases hM5 : 5 ≤ M
  · exact two_block_long_trailing_impossible_of_ge_five
      hmem hT hS rfl rfl hlong hM5
  · have hMle : M ≤ 4 := by omega
    by_cases hM3 : M = 3
    · exact two_block_leading_three_impossible hmem hT hS (by simpa [M] using hM3) rfl hlong
    · by_cases hTlt : T < 10
      · exact two_block_small_leading_trailing_lt_ten_impossible
          hmem hT hS rfl rfl hMle hTlt
      · exact two_block_small_leading_impossible_of_trailing_ge_ten
          hmem hT hS rfl rfl hlong hMle hM3 (Nat.le_of_not_gt hTlt)

theorem palindromicTwoBlockMembers_empty :
    PalindromicTwoBlockMembers = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hpal, b, c, hT, hS⟩ := hn
    have hmem : n ∈ PalindromicMembers := ⟨⟨[b, c], hT, hS⟩, hpal⟩
    by_cases hshort : c.length ≤ b.length
    · exact (two_block_short_trailing_impossible_any hmem hT hS hshort).elim
    · exact (two_block_long_trailing_impossible_any hmem hT hS (Nat.lt_of_not_ge hshort)).elim
  · intro hn
    exact hn.elim

theorem palindromicMembersOfBlockCount_two_empty :
    PalindromicMembersOfBlockCount 2 = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hmem, bs, hT, hS, hlen⟩ := hn
    obtain ⟨b, c, hbs⟩ := list_eq_pair_of_length_two hlen
    have : n ∈ PalindromicTwoBlockMembers := by
      refine ⟨hmem.2, b, c, ?_, ?_⟩
      · simpa [hbs] using hT
      · simpa [hbs] using hS
    rw [palindromicTwoBlockMembers_empty] at this
    exact this.elim
  · intro hn
    exact hn.elim

theorem palindromicMembersOfBlockCount_two_finite :
    (PalindromicMembersOfBlockCount 2).Finite := by
  simp [palindromicMembersOfBlockCount_two_empty]

theorem palindromicLeadingOfBlockCount_zero_empty :
    PalindromicLeadingOfBlockCount 0 = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨_, bs, hT, _, _, hlen⟩ := hn
    have : bs = [] := List.length_eq_zero_iff.mp hlen
    exact (hT.1 this).elim
  · intro hn
    exact hn.elim

theorem palindromicBlockCountLeadingValueBounded_zero :
    PalindromicBlockCountLeadingValueBounded 0 := by
  refine ⟨0, ?_⟩
  intro n bs b rest hmem _ _ _ _ _
  rw [palindromicLeadingOfBlockCount_zero_empty] at hmem
  exact hmem.elim

theorem palindromicBlockCountLeadingValueBounded_one :
    PalindromicBlockCountLeadingValueBounded 1 := by
  refine ⟨2, ?_⟩
  intro n bs b rest hmem hT hS _ hlen hbs
  have hsingle : rest = [] := by
    have hlen' : (b :: rest).length = 1 := by simpa [hbs] using hlen
    simp at hlen'
    exact hlen'
  subst hsingle
  have hT' : IsTruncation n [b] := by simpa [hbs] using hT
  have hS' : truncationSum [b] = n := by simpa [hbs] using hS
  have hn : n ≠ 0 := palindromicMember_ne_zero ⟨⟨[b], hT', hS'⟩, hmem.1⟩
  have hblen : b.length = digitLength (blockValue b) :=
    leading_block_length_eq_digitLength (rest := []) hT' hn rfl
  have hflat : b = decimalDigits n := by
    simpa using hT'.2.2
  have hsame : digitLength n = digitLength (blockValue b) := by
    simp [digitLength, ← hflat, hblen]
  exact leading_value_le_two_of_single_block hT' hS' hn rfl hsame

theorem palindromicBlockCountLeadingValueBounded_two :
    PalindromicBlockCountLeadingValueBounded 2 := by
  refine ⟨0, ?_⟩
  intro n bs b rest hmem hT hS hL hlen hbs
  have hcount : n ∈ PalindromicTwoBlockCountLeadingMembers :=
    ⟨hmem.1, bs, hT, hS, hL, hlen⟩
  rw [palindromicTwoBlockCountLeading_empty] at hcount
  exact hcount.elim

end A182478
