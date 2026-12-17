import Project.Workspace.Palindromic.Trailing

/-!
# Palindromic TwoBlock
-/

namespace A182478

/-- Palindromic members with a two-block leading-largest witness. -/
def PalindromicTwoBlockLeadingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b c, IsTruncation n [b, c] ∧ truncationSum [b, c] = n ∧
        LeadingIsLargest [b, c] }

theorem two_block_sum_eq {n M T : ℕ} {b c : List ℕ}
    (hS : truncationSum [b, c] = n)
    (hM : blockValue b = M) (hTval : blockValue c = T) :
    n = Nat.factorial M + Nat.factorial T := by
  simpa [truncationSum, blockFactorial, hM, hTval] using hS.symm

theorem factorial_le_of_two_block {n M T : ℕ} {b c : List ℕ}
    (hS : truncationSum [b, c] = n)
    (hM : blockValue b = M) (hTval : blockValue c = T) :
    Nat.factorial M ≤ n := by
  have hsum := two_block_sum_eq hS hM hTval
  omega

theorem digitLength_le_two_mul_of_short_trailing {n M : ℕ} {b c : List ℕ}
    (hT : IsTruncation n [b, c]) (hn : n ≠ 0)
    (hval : blockValue b = M) (hshort : c.length ≤ b.length) :
    digitLength n ≤ 2 * digitLength M := by
  have hlen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := [c]) hT hn hval
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  have hD : digitLength n = b.length + c.length := by
    simp [digitLength, ← hflat]
  omega

theorem ten_pow_digitLength_le_ten_mul {M : ℕ} (hM : M ≠ 0) :
    10 ^ digitLength M ≤ 10 * M := by
  have hpos : 0 < digitLength M := digitLength_pos_of_ne_zero hM
  have hpow : 10 ^ (digitLength M - 1) ≤ M := pow_digitLength_le hM
  have hsucc : digitLength M = digitLength M - 1 + 1 :=
    (Nat.sub_add_cancel hpos).symm
  calc
    10 ^ digitLength M = 10 ^ (digitLength M - 1 + 1) := by rw [← hsucc]
    _ = 10 ^ (digitLength M - 1) * 10 := by rw [Nat.pow_succ]
    _ ≤ M * 10 := Nat.mul_le_mul_right 10 hpow
    _ = 10 * M := Nat.mul_comm _ _

theorem lt_hundred_mul_sq_of_digitLength_le {n M : ℕ}
    (hM : M ≠ 0) (hD : digitLength n ≤ 2 * digitLength M) :
    n < 100 * M ^ 2 := by
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hpow : 10 ^ digitLength n ≤ 10 ^ (2 * digitLength M) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hD
  have hsq : 10 ^ (2 * digitLength M) = (10 ^ digitLength M) ^ 2 := by
    rw [Nat.mul_comm, Nat.pow_mul]
  have hbase := ten_pow_digitLength_le_ten_mul hM
  have hle : (10 ^ digitLength M) ^ 2 ≤ (10 * M) ^ 2 :=
    Nat.pow_le_pow_left hbase 2
  have hmul : (10 * M) ^ 2 = 100 * M ^ 2 := by
    rw [Nat.mul_pow]
  have : n < 10 ^ (2 * digitLength M) := lt_of_lt_of_le hnlt hpow
  have : n < (10 ^ digitLength M) ^ 2 := by simpa [hsq] using this
  have : n < (10 * M) ^ 2 := lt_of_lt_of_le this hle
  simpa [hmul] using this

theorem hundred_mul_sq_le_factorial_of_ge_seven {M : ℕ} (hM : 7 ≤ M) :
    100 * M ^ 2 ≤ Nat.factorial M := by
  induction M, hM using Nat.le_induction with
  | base =>
    decide
  | succ M hM ih =>
    have hstep : (M + 1) ≤ M ^ 2 := by
      have : 7 ≤ M := hM
      nlinarith
    have hmul : 100 * (M + 1) ^ 2 ≤ (M + 1) * (100 * M ^ 2) := by
      have : (M + 1) ^ 2 ≤ (M + 1) * M ^ 2 := by
        have : M + 1 ≤ M ^ 2 := hstep
        nlinarith
      nlinarith
    have hfac : (M + 1) * (100 * M ^ 2) ≤ (M + 1) * Nat.factorial M :=
      Nat.mul_le_mul_left _ ih
    have : 100 * (M + 1) ^ 2 ≤ (M + 1) * Nat.factorial M :=
      le_trans hmul hfac
    simpa [Nat.factorial_succ, Nat.mul_comm] using this

theorem two_block_leading_value_le_six_of_short_trailing {n M T : ℕ}
    {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hshort : c.length ≤ b.length) :
    M ≤ 6 := by
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := [c]) hT hn
  have hD := digitLength_le_two_mul_of_short_trailing hT hn hval hshort
  have hlt := lt_hundred_mul_sq_of_digitLength_le hM0 hD
  have hle := factorial_le_of_two_block hS hval hTval
  by_contra hgt
  have hge : 7 ≤ M := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hfac := hundred_mul_sq_le_factorial_of_ge_seven hge
  have : Nat.factorial M < 100 * M ^ 2 := lt_of_le_of_lt hle hlt
  exact (Nat.not_lt_of_ge hfac) this

/-- Palindromic two-block leading-largest members whose trailing block is at most
as long as the leading block. -/
def PalindromicTwoBlockShortTrailingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b c, IsTruncation n [b, c] ∧ truncationSum [b, c] = n ∧
        LeadingIsLargest [b, c] ∧ c.length ≤ b.length }

theorem palindromicTwoBlockShortTrailing_finite :
    PalindromicTwoBlockShortTrailingMembers.Finite := by
  refine (palindromicLeading_finite_of_value_le 6).subset ?_
  intro n hn
  obtain ⟨hpal, b, c, hT, hS, hL, hshort⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨[b, c], hT, hS⟩, hpal⟩
  let M := blockValue b
  let T := blockValue c
  have hM : M ≤ 6 :=
    two_block_leading_value_le_six_of_short_trailing hmem hT hS rfl rfl hshort
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

theorem two_block_equal_length_last_eq_reverse_first {n : ℕ} {b c : List ℕ}
    (hT : IsTruncation n [b, c]) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hlen : b.length = c.length) :
    c = b.reverse := by
  have hsym : SymmetricBlockLengths [b, c] := by
    simp [SymmetricBlockLengths, hlen]
  have hlast := last_block_eq_reverse_first_of_palindrome hT hn hpal hsym
  simpa using hlast

theorem two_block_equal_length_trailing_eq_digitReversal {n M : ℕ}
    {b c : List ℕ}
    (hT : IsTruncation n [b, c]) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hval : blockValue b = M) (hlen : b.length = c.length) :
    blockValue c = digitReversal M := by
  have hc := two_block_equal_length_last_eq_reverse_first hT hn hpal hlen
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits (rest := [c]) hT hn
  simp [hc, hb, blockValue, digitReversal]

/-- Palindromic two-block leading-largest members whose blocks have equal length. -/
def PalindromicTwoBlockEqualLengthMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b c, IsTruncation n [b, c] ∧ truncationSum [b, c] = n ∧
        LeadingIsLargest [b, c] ∧ b.length = c.length }

theorem palindromicTwoBlockEqualLength_subset_short {n : ℕ}
    (hn : n ∈ PalindromicTwoBlockEqualLengthMembers) :
    n ∈ PalindromicTwoBlockShortTrailingMembers := by
  obtain ⟨hpal, b, c, hT, hS, hL, hlen⟩ := hn
  exact ⟨hpal, b, c, hT, hS, hL, by omega⟩

theorem palindromicTwoBlockEqualLength_finite :
    PalindromicTwoBlockEqualLengthMembers.Finite :=
  palindromicTwoBlockShortTrailing_finite.subset
    fun _ hn => palindromicTwoBlockEqualLength_subset_short hn

theorem two_block_equal_length_leading_value_le_six {n M : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hval : blockValue b = M)
    (hlen : b.length = c.length) :
    M ≤ 6 :=
  two_block_leading_value_le_six_of_short_trailing hmem hT hS hval rfl (by omega)

/-- If the trailing block is longer than the leading block, the two-block sum
and the suffix relation still hold. The digit-length upper bound then grows
with the trailing length, so these constraints do not bound `M`. -/
def PalindromicTwoBlockLongTrailingConstrained : Prop :=
  ∀ n M T b c,
    n ∈ PalindromicMembers →
    IsTruncation n [b, c] →
    truncationSum [b, c] = n →
    blockValue b = M →
    blockValue c = T →
    digitLength M ≤ c.length →
    n = Nat.factorial M + Nat.factorial T ∧ digitReversal M ≤ T

theorem palindromicTwoBlockLongTrailingConstrained :
    PalindromicTwoBlockLongTrailingConstrained := by
  intro n M T b c hmem hT hS hval hTval hlen
  refine ⟨two_block_sum_eq hS hval hTval, ?_⟩
  have htrail : IsTruncation n ([b] ++ [c]) := by
    simpa using hT
  exact trailing_ge_digitReversal_of_length_ge
    (rest := [c]) hmem hT hval htrail hTval hlen

theorem two_block_digitLength_ge_two {n : ℕ} {b c : List ℕ}
    (hT : IsTruncation n [b, c]) : 2 ≤ digitLength n := by
  have hb : 1 ≤ b.length := List.length_pos_iff.mpr (hT.2.1 b (by simp)).1
  have hc : 1 ≤ c.length := List.length_pos_iff.mpr (hT.2.1 c (by simp)).1
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  have : digitLength n = b.length + c.length := by
    simp [digitLength, ← hflat]
  omega

theorem two_block_leading_value_ne_one {n : ℕ} {b c : List ℕ}
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = 1) : False := by
  have hc : blockValue c ≤ 1 :=
    blockValue_le_one_of_leading_one (rest := [c]) hL hval (by simp)
  have hsum := two_block_sum_eq hS hval (T := blockValue c) rfl
  have hnle : n ≤ 2 := by
    have hfac : Nat.factorial (blockValue c) ≤ 1 := by
      have : blockValue c = 0 ∨ blockValue c = 1 := by omega
      rcases this with h | h <;> simp [h]
    have h1 : Nat.factorial 1 = 1 := rfl
    omega
  have hD : 2 ≤ digitLength n := two_block_digitLength_ge_two hT
  have hpow : 10 ^ (digitLength n - 1) ≤ n ∨ n = 0 := by
    by_cases hn : n = 0
    · exact Or.inr hn
    · exact Or.inl (pow_digitLength_le hn)
  have hn0 : n ≠ 0 := by
    intro hz
    have : digitLength n = 0 := by simp [hz, digitLength, decimalDigits]
    omega
  have : 10 ≤ n := by
    have hpow' : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn0
    have : 1 ≤ digitLength n - 1 := by omega
    have : 10 ^ 1 ≤ 10 ^ (digitLength n - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 10) this
    exact le_trans (by decide : 10 ≤ 10 ^ 1) (le_trans this hpow')
  omega

theorem blockValue_eq_zero_digits {b : List ℕ} (h : blockValue b = 0) :
    ∀ d ∈ b, d = 0 := by
  intro d hd
  have hdigits : ∀ x ∈ b.reverse, x = 0 := by
    intro x hx
    exact Nat.digits_zero_of_eq_zero (by decide : 10 ≠ 0)
      (by simpa [blockValue] using h) x hx
  exact hdigits d (List.mem_reverse.mpr hd)

theorem palindromic_trailing_value_ne_zero {n T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hTval : blockValue c = T) : T ≠ 0 := by
  intro hz
  have hzero : ∀ d ∈ c, d = 0 := blockValue_eq_zero_digits (by simpa [hTval] using hz)
  have hcne : c ≠ [] := (hT.2.1 c (by simp)).1
  have hlastc : c.getLast hcne = 0 := hzero _ (List.getLast_mem hcne)
  have hn := palindromicMember_ne_zero hmem
  have hne : decimalDigits n ≠ [] := by
    intro h
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using h))
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  have hlastn : (decimalDigits n).getLast hne = c.getLast hcne := by
    have : (b ++ c).getLast (by simp [hcne]) = c.getLast hcne :=
      List.getLast_append_of_right_ne_nil _ _ hcne
    simpa [hflat] using this
  have hlast := last_digit_eq_mod10 hn hne
  have hmod : n % 10 = 0 := by
    rw [← hlast, hlastn, hlastc]
  exact mod_ne_zero_of_digitReversal_eq hn hmem.2 hmod

theorem two_block_trailing_value_le_leading {M T : ℕ} {b c : List ℕ}
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M) (hTval : blockValue c = T)
    (hM : 2 ≤ M) : T ≤ M := by
  have := blockValue_le_of_leading_largest (rest := [c]) hL (by simpa [hval] using hM)
    (c := c) (by simp)
  simpa [hval, hTval] using this

theorem two_block_leading_value_ge_two {n M : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M) : 2 ≤ M := by
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := [c]) hT hn
  have hM1 : M ≠ 1 := by
    intro h
    exact two_block_leading_value_ne_one hT hS hL (by simpa [hval] using h)
  omega

/-- Palindromic two-block leading-largest members whose trailing block is longer
than the leading block. -/
def PalindromicTwoBlockLongTrailingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b c, IsTruncation n [b, c] ∧ truncationSum [b, c] = n ∧
        LeadingIsLargest [b, c] ∧ b.length < c.length }

theorem two_block_long_trailing_length_ge {n M : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hval : blockValue b = M)
    (hlong : b.length < c.length) :
    digitLength M < c.length ∧ digitLength M ≤ c.length := by
  have hn := palindromicMember_ne_zero hmem
  have hlen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := [c]) hT hn hval
  constructor <;> omega

theorem two_block_long_trailing_eq_digitReversal {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length) :
    T = digitReversal M := by
  have hM2 := two_block_leading_value_ge_two hmem hT hS hL hval
  have hle := two_block_trailing_value_le_leading hL hval hTval hM2
  have hltM : M < 10 ^ digitLength M := lt_pow_digitLength M
  have hltT : T < 10 ^ digitLength M := lt_of_le_of_lt hle hltM
  have hlen := (two_block_long_trailing_length_ge hmem hT hval hlong).2
  have htrail : IsTruncation n ([b] ++ [c]) := by
    simpa using hT
  have hmod := trailing_mod_eq_digitReversal_of_length_ge
    (rest := [c]) hmem hT hval htrail hTval hlen
  have hTeq : T % 10 ^ digitLength M = T := Nat.mod_eq_of_lt hltT
  exact hTeq.symm.trans hmod

theorem two_block_long_trailing_sum {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length) :
    n = Nat.factorial M + Nat.factorial (digitReversal M) := by
  have heq := two_block_long_trailing_eq_digitReversal hmem hT hS hL hval hTval hlong
  simpa [heq] using two_block_sum_eq hS hval hTval

theorem ofDigits_replicate_zero (k : ℕ) : Nat.ofDigits 10 (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, Nat.ofDigits, ih]

theorem block_eq_padded_digits {c : List ℕ} {T : ℕ}
    (hc : IsBlock c) (hval : blockValue c = T) (hT : T ≠ 0) :
    c = List.replicate (c.length - digitLength T) 0 ++ decimalDigits T := by
  induction c with
  | nil => exact (hc.1 rfl).elim
  | cons d ds ih =>
    by_cases hd : d = 0
    · subst hd
      have hds : ds ≠ [] := by
        intro hnil
        subst hnil
        have : blockValue [0] = 0 := by simp [blockValue]
        exact hT (hval.symm.trans this)
      have hval' : blockValue ds = T := by
        have happ : blockValue (0 :: ds) = blockValue ds := by
          simp [blockValue, List.reverse_cons, Nat.ofDigits_append]
        exact happ.symm.trans hval
      have hblock : IsBlock ds := ⟨hds, fun x hx => hc.2 x (by simp [hx])⟩
      have ih' := ih hblock hval'
      have hlen : digitLength T ≤ ds.length := by
        have hdigits : ∀ x ∈ ds.reverse, x < 10 := by
          intro x hx
          exact hblock.2 x (List.mem_reverse.mp hx)
        have hlt' : Nat.ofDigits 10 ds.reverse < 10 ^ ds.reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits
        have hlt : T < 10 ^ ds.length := by
          have : blockValue ds < 10 ^ ds.length := by
            simpa [blockValue, List.length_reverse] using hlt'
          simpa [hval'] using this
        have hlenDigits : (Nat.digits 10 T).length ≤ ds.length :=
          (Nat.digits_length_le_iff (by decide : 1 < 10) T).mpr hlt
        simpa [digitLength_eq_digits_length] using hlenDigits
      have hlen' : (0 :: ds).length - digitLength T =
          ds.length - digitLength T + 1 := by
        simp
        omega
      refine Eq.trans (congrArg (List.cons (0 : ℕ)) ih') ?_
      rw [hlen', List.replicate_succ, List.cons_append]
    · -- A block whose first digit is nonzero is the canonical digit list of its value.
      have hnodigits : ∀ x ∈ (d :: ds).reverse, x < 10 := by
        intro x hx
        exact hc.2 x (List.mem_reverse.mp hx)
      have hlast : ∀ hne : (d :: ds).reverse ≠ [],
          ((d :: ds).reverse).getLast hne ≠ 0 := by
        intro hne
        have hgl : ((d :: ds).reverse).getLast hne = d := by
          have : (d :: ds).reverse = ds.reverse ++ [d] := by simp
          simp [this]
        simpa [hgl] using hd
      have hdigits : Nat.digits 10 T = (d :: ds).reverse := by
        have hdig := Nat.digits_ofDigits 10 (by decide : 1 < 10) (d :: ds).reverse
          hnodigits hlast
        have : Nat.digits 10 (blockValue (d :: ds)) = (d :: ds).reverse := by
          simpa [blockValue] using hdig
        simpa [hval] using this
      have hcanon : d :: ds = decimalDigits T := by
        simp [decimalDigits, hdigits]
      have hlen : digitLength T = (d :: ds).length := by
        simp [digitLength, hcanon]
      simp [hlen, hcanon]

theorem five_mul_le_ten_pow_pred_digit {d : ℕ} (hd : 2 ≤ d) :
    5 * d ≤ 10 ^ (d - 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have : 5 * (d + 1) ≤ 10 * (5 * d) := by omega
    have hmul : 10 * (5 * d) ≤ 10 * 10 ^ (d - 1) := Nat.mul_le_mul_left 10 ih
    have hpow : 10 * 10 ^ (d - 1) = 10 ^ d := by
      have : d = d - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
      calc
        10 * 10 ^ (d - 1) = 10 ^ (d - 1) * 10 := Nat.mul_comm _ _
        _ = 10 ^ (d - 1 + 1) := (Nat.pow_succ _ _).symm
        _ = 10 ^ d := by rw [← this]
    have : 5 * (d + 1) ≤ 10 ^ d := by
      have : 5 * (d + 1) ≤ 10 * (5 * d) := by omega
      exact le_trans this (le_trans hmul (le_of_eq hpow))
    simpa using this

theorem digitLength_le_div_five_of_ge_hundred {M : ℕ} (hM : 100 ≤ M) :
    digitLength M ≤ M / 5 := by
  have hM0 : M ≠ 0 := by omega
  have hpos : 0 < digitLength M := digitLength_pos_of_ne_zero hM0
  have hd : 2 ≤ digitLength M := by
    have hlt : M < 10 ^ digitLength M := lt_pow_digitLength M
    by_contra h
    have : digitLength M ≤ 1 := by omega
    have : 10 ^ digitLength M ≤ 10 ^ 1 :=
      Nat.pow_le_pow_right (by decide : 0 < 10) this
    have : M < 10 := lt_of_lt_of_le hlt (by simpa using this)
    omega
  have hpow : 10 ^ (digitLength M - 1) ≤ M := pow_digitLength_le hM0
  have hmul := five_mul_le_ten_pow_pred_digit hd
  have : digitLength M * 5 ≤ M := by
    have : 5 * digitLength M ≤ M := le_trans hmul hpow
    simpa [Nat.mul_comm] using this
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr this

theorem prod_Icc_one_eq_factorial (M : ℕ) :
    (∏ i ∈ Finset.Icc 1 M, i) = Nat.factorial M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp [Finset.mem_Icc]
      omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by
      simp [Finset.mem_Icc]
    rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ, Nat.mul_comm]

theorem prod_dvd_factorial_of_subset {M : ℕ} {s : Finset ℕ}
    (hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ M) :
    (∏ i ∈ s, i) ∣ Nat.factorial M := by
  have hsub : s ⊆ Finset.Icc 1 M := by
    intro i hi
    exact Finset.mem_Icc.mpr (hs i hi)
  have hprod : (∏ i ∈ s, i) ∣ ∏ i ∈ Finset.Icc 1 M, i :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  simpa [prod_Icc_one_eq_factorial] using hprod

theorem pow_dvd_factorial_of_multiples {M k p : ℕ} (hp : 1 ≤ p)
    (hk : p * k ≤ M) :
    p ^ k ∣ Nat.factorial M := by
  let s : Finset ℕ := (Finset.range k).image (fun i => p * (i + 1))
  have hinj : Function.Injective (fun i : ℕ => p * (i + 1)) := by
    intro a b hab
    have : a + 1 = b + 1 := Nat.eq_of_mul_eq_mul_left (by omega) hab
    omega
  have hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ M := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hle : p * (j + 1) ≤ p * k := Nat.mul_le_mul_left p hjk
    have hpos : 1 ≤ p * (j + 1) := by
      have : 1 ≤ p := hp
      have : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      exact Nat.mul_le_mul ‹1 ≤ p› this
    exact ⟨hpos, le_trans hle hk⟩
  have hprod := prod_dvd_factorial_of_subset hs
  have himage : (∏ i ∈ s, i) = ∏ j ∈ Finset.range k, p * (j + 1) := by
    exact Finset.prod_image (fun a _ b _ h => hinj h)
  have hmul : (∏ j ∈ Finset.range k, p * (j + 1)) =
      p ^ k * ∏ j ∈ Finset.range k, (j + 1) := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  have hdvd : p ^ k ∣ ∏ i ∈ s, i := by
    rw [himage, hmul]
    exact dvd_mul_right _ _
  exact Nat.dvd_trans hdvd hprod

theorem ten_pow_dvd_factorial_of_ge_hundred {M : ℕ} (hM : 100 ≤ M) :
    10 ^ digitLength M ∣ Nat.factorial M := by
  have hdiv := digitLength_le_div_five_of_ge_hundred hM
  have h5le : 5 * digitLength M ≤ M := by
    have : digitLength M * 5 ≤ M :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mp hdiv
    simpa [Nat.mul_comm] using this
  have h2le : 2 * digitLength M ≤ M := by
    have : 2 * digitLength M ≤ 5 * digitLength M :=
      Nat.mul_le_mul_right _ (by decide)
    exact le_trans this h5le
  have h5 := pow_dvd_factorial_of_multiples (p := 5) (by decide) h5le
  have h2 := pow_dvd_factorial_of_multiples (p := 2) (by decide) h2le
  have hcop : Nat.Coprime (2 ^ digitLength M) (5 ^ digitLength M) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have hmul : 2 ^ digitLength M * 5 ^ digitLength M ∣ Nat.factorial M :=
    hcop.mul_dvd_of_dvd_of_dvd h2 h5
  have h10 : 10 ^ digitLength M = 2 ^ digitLength M * 5 ^ digitLength M := by
    have : (10 : ℕ) = 2 * 5 := by decide
    rw [this, Nat.mul_pow]
  simpa [h10] using hmul

theorem two_block_long_trailing_value_le_four {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length)
    (hM : 10 ≤ M) : T ≤ 4 := by
  have hTeq := two_block_long_trailing_eq_digitReversal hmem hT hS hL hval hTval hlong
  have hsum := two_block_sum_eq hS hval hTval
  have h10 : 10 ∣ Nat.factorial M :=
    Nat.dvd_trans (ten_dvd_factorial_of_five_le (by omega))
      (Nat.factorial_dvd_factorial (by omega : 5 ≤ M))
  have hnmod : n % 10 = Nat.factorial T % 10 := by
    rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd h10]
    simp
  have hn := palindromicMember_ne_zero hmem
  have hne0 : n % 10 ≠ 0 := mod_ne_zero_of_digitReversal_eq hn hmem.2
  by_contra hgt
  have hge : 5 ≤ T := by omega
  have hfac : 10 ∣ Nat.factorial T := ten_dvd_factorial_of_five_le hge
  have : n % 10 = 0 := by
    rw [hnmod, Nat.mod_eq_zero_of_dvd hfac]
  exact hne0 this

theorem two_block_long_trailing_value_one_or_two {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length)
    (hM : 100 ≤ M) : T = 1 ∨ T = 2 := by
  have hle4 := two_block_long_trailing_value_le_four hmem hT hS hL hval hTval hlong (by omega)
  have hTeq := two_block_long_trailing_eq_digitReversal hmem hT hS hL hval hTval hlong
  have hsum := two_block_sum_eq hS hval hTval
  have hdvd := ten_pow_dvd_factorial_of_ge_hundred hM
  have hmod : n % 10 ^ digitLength M = Nat.factorial T % 10 ^ digitLength M := by
    rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
    simp
  have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading
    (rest := [c]) hmem hT hval
  have hres : n % 10 ^ digitLength M = T := by
    simpa [hTeq] using hsuf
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
  have hfaclt : Nat.factorial T < 10 ^ digitLength M := by
    have : Nat.factorial T ≤ 24 := by
      have : T ≤ 4 := hle4
      interval_cases T <;> decide
    omega
  have hTfac : Nat.factorial T = T := by
    have : Nat.factorial T % 10 ^ digitLength M = Nat.factorial T :=
      Nat.mod_eq_of_lt hfaclt
    have : Nat.factorial T = T := by
      rw [← this, ← hmod, hres]
    exact this
  have hTne : T ≠ 0 := palindromic_trailing_value_ne_zero hmem hT hTval
  interval_cases T <;> simp [Nat.factorial] at hTfac <;> omega

theorem ofDigits_zeros_then (k : ℕ) (l : List ℕ) :
    Nat.ofDigits 10 (List.replicate k 0 ++ l) = 10 ^ k * Nat.ofDigits 10 l := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, Nat.ofDigits, ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]

theorem digitReversal_eq_one_iff_pow_ten {M : ℕ} (hM : M ≠ 0)
    (h : digitReversal M = 1) : ∃ k, M = 10 ^ k := by
  have hne : decimalDigits M ≠ [] := by
    intro hz
    exact hM ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using hz))
  obtain ⟨d, ds, hdig⟩ : ∃ d ds, decimalDigits M = d :: ds := by
    cases hds : decimalDigits M with
    | nil => exact (hne hds).elim
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hd : d ≠ 0 := by
    obtain ⟨d', ds', hdig', hd'⟩ := first_digit_ne_zero hM
    have : d = d' := by
      have := hdig.symm.trans hdig'
      exact (List.cons.inj this).1
    simpa [this] using hd'
  have hval : d + 10 * Nat.ofDigits 10 ds = 1 := by
    simpa [digitReversal, hdig, Nat.ofDigits] using h
  have hd1 : d = 1 := by
    have : d ≤ 1 := by omega
    have : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
    omega
  have hds0 : Nat.ofDigits 10 ds = 0 := by omega
  have hzeros : ∀ x ∈ ds, x = 0 := fun x hx =>
    Nat.digits_zero_of_eq_zero (by decide : 10 ≠ 0) hds0 x hx
  have hrep : ds = List.replicate ds.length 0 :=
    List.eq_replicate_iff.mpr ⟨rfl, hzeros⟩
  refine ⟨ds.length, ?_⟩
  have hMval : Nat.ofDigits 10 (decimalDigits M).reverse = M := ofDigits_decimalDigits M
  have hrev : (decimalDigits M).reverse = List.replicate ds.length 0 ++ [1] := by
    rw [hdig, hd1, hrep, List.reverse_cons, List.reverse_replicate]
    simp
  have hval' : Nat.ofDigits 10 (List.replicate ds.length 0 ++ [1]) = 10 ^ ds.length := by
    rw [ofDigits_zeros_then]
    simp [Nat.ofDigits]
  calc
    M = Nat.ofDigits 10 (decimalDigits M).reverse := hMval.symm
    _ = Nat.ofDigits 10 (List.replicate ds.length 0 ++ [1]) := by rw [hrev]
    _ = 10 ^ ds.length := hval'

theorem digitReversal_eq_two_iff_two_mul_pow_ten {M : ℕ} (hM : M ≠ 0)
    (h : digitReversal M = 2) : ∃ k, M = 2 * 10 ^ k := by
  have hne : decimalDigits M ≠ [] := by
    intro hz
    exact hM ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using hz))
  obtain ⟨d, ds, hdig⟩ : ∃ d ds, decimalDigits M = d :: ds := by
    cases hds : decimalDigits M with
    | nil => exact (hne hds).elim
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hd : d ≠ 0 := by
    obtain ⟨d', ds', hdig', hd'⟩ := first_digit_ne_zero hM
    have : d = d' := by
      have := hdig.symm.trans hdig'
      exact (List.cons.inj this).1
    simpa [this] using hd'
  have hval : d + 10 * Nat.ofDigits 10 ds = 2 := by
    simpa [digitReversal, hdig, Nat.ofDigits] using h
  have hd2 : d = 2 := by
    have : d ≤ 2 := by omega
    have : d = 1 ∨ d = 2 := by
      have : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd)
      omega
    rcases this with h1 | h2
    · have : Nat.ofDigits 10 ds = 0 := by omega
      have : d + 10 * Nat.ofDigits 10 ds = 1 := by omega
      omega
    · exact h2
  have hds0 : Nat.ofDigits 10 ds = 0 := by omega
  have hzeros : ∀ x ∈ ds, x = 0 := fun x hx =>
    Nat.digits_zero_of_eq_zero (by decide : 10 ≠ 0) hds0 x hx
  have hrep : ds = List.replicate ds.length 0 :=
    List.eq_replicate_iff.mpr ⟨rfl, hzeros⟩
  refine ⟨ds.length, ?_⟩
  have hMval : Nat.ofDigits 10 (decimalDigits M).reverse = M := ofDigits_decimalDigits M
  have hrev : (decimalDigits M).reverse = List.replicate ds.length 0 ++ [2] := by
    rw [hdig, hd2, hrep, List.reverse_cons, List.reverse_replicate]
    simp
  have hval' : Nat.ofDigits 10 (List.replicate ds.length 0 ++ [2]) = 2 * 10 ^ ds.length := by
    rw [ofDigits_zeros_then]
    simp [Nat.ofDigits, Nat.mul_comm]
  calc
    M = Nat.ofDigits 10 (decimalDigits M).reverse := hMval.symm
    _ = Nat.ofDigits 10 (List.replicate ds.length 0 ++ [2]) := by rw [hrev]
    _ = 2 * 10 ^ ds.length := hval'

theorem ofDigits_decimalDigits_eq (n : ℕ) :
    Nat.ofDigits 10 (decimalDigits n).reverse = n :=
  ofDigits_decimalDigits n

theorem ofDigits_zeros_one (t : ℕ) :
    Nat.ofDigits 10 (List.replicate t 0 ++ [1]) = 10 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp [List.replicate_succ, Nat.ofDigits, ih, Nat.pow_succ, Nat.mul_comm]

theorem ofDigits_zeros_two (t : ℕ) :
    Nat.ofDigits 10 (List.replicate t 0 ++ [2]) = 2 * 10 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp [List.replicate_succ, Nat.ofDigits, ih, Nat.pow_succ]
    ring

theorem value_of_one_zeros_one {k m : ℕ} :
    Nat.ofDigits 10 ((1 :: List.replicate k 0) ++ (List.replicate m 0 ++ [1])).reverse =
      10 ^ (k + m + 1) + 1 := by
  have hrev :
      ((1 :: List.replicate k 0) ++ (List.replicate m 0 ++ [1])).reverse =
        1 :: (List.replicate (m + k) 0 ++ [1]) := by
    simp [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.replicate_append_replicate]
  rw [hrev]
  simp [Nat.ofDigits, ofDigits_zeros_one, Nat.add_comm, Nat.add_assoc]
  ring

theorem value_of_two_zeros_two {k m : ℕ} :
    Nat.ofDigits 10 ((2 :: List.replicate k 0) ++ (List.replicate m 0 ++ [2])).reverse =
      2 * 10 ^ (k + m + 1) + 2 := by
  have hrev :
      ((2 :: List.replicate k 0) ++ (List.replicate m 0 ++ [2])).reverse =
        2 :: (List.replicate (m + k) 0 ++ [2]) := by
    simp [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.replicate_append_replicate]
  rw [hrev]
  simp [Nat.ofDigits, ofDigits_zeros_two, Nat.pow_succ]
  ring

theorem three_dvd_factorial_of_three_le {M : ℕ} (hM : 3 ≤ M) :
    3 ∣ Nat.factorial M :=
  Nat.dvd_factorial (by decide) hM

theorem pow_ten_mod_three (r : ℕ) : 10 ^ r % 3 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem three_not_dvd_pow_ten (r : ℕ) : ¬ 3 ∣ 10 ^ r := by
  intro h
  have : 10 ^ r % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have := pow_ten_mod_three r
  omega

theorem three_not_dvd_two_mul_pow_ten (r : ℕ) : ¬ 3 ∣ 2 * 10 ^ r := by
  intro h
  have hmod : (2 * 10 ^ r) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have : (2 * 10 ^ r) % 3 = 2 := by
    rw [Nat.mul_mod, pow_ten_mod_three]
  omega

theorem digits_pow_ten (k : ℕ) :
    Nat.digits 10 (10 ^ k) = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 10 ^ (k + 1) := Nat.pow_pos (by decide)
    have hdef : Nat.digits 10 (10 ^ (k + 1)) =
        (10 ^ (k + 1) % 10) :: Nat.digits 10 (10 ^ (k + 1) / 10) :=
      Nat.digits_def' (by decide : 1 < 10) hpos
    have hmod : 10 ^ (k + 1) % 10 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 10 (Nat.succ_ne_zero k))
    have hdiv : 10 ^ (k + 1) / 10 = 10 ^ k := by
      rw [Nat.pow_succ]
      exact Nat.mul_div_cancel _ (by decide : 0 < 10)
    rw [hdef, hmod, hdiv, ih]
    simp [List.replicate_succ]

theorem decimalDigits_pow_ten (k : ℕ) :
    decimalDigits (10 ^ k) = 1 :: List.replicate k 0 := by
  rw [decimalDigits, digits_pow_ten, List.reverse_append, List.reverse_replicate]
  simp

theorem digits_two_mul_pow_ten (k : ℕ) :
    Nat.digits 10 (2 * 10 ^ k) = List.replicate k 0 ++ [2] := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 2 * 10 ^ (k + 1) := by
      have : 0 < 10 ^ (k + 1) := Nat.pow_pos (by decide)
      omega
    have hdef : Nat.digits 10 (2 * 10 ^ (k + 1)) =
        (2 * 10 ^ (k + 1) % 10) :: Nat.digits 10 (2 * 10 ^ (k + 1) / 10) :=
      Nat.digits_def' (by decide : 1 < 10) hpos
    have hmod : 2 * 10 ^ (k + 1) % 10 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact dvd_mul_of_dvd_right (dvd_pow_self 10 (Nat.succ_ne_zero k)) 2
    have hdiv : 2 * 10 ^ (k + 1) / 10 = 2 * 10 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_div_cancel _ (by decide : 0 < 10)
    rw [hdef, hmod, hdiv, ih]
    simp [List.replicate_succ]

theorem decimalDigits_two_mul_pow_ten (k : ℕ) :
    decimalDigits (2 * 10 ^ k) = 2 :: List.replicate k 0 := by
  rw [decimalDigits, digits_two_mul_pow_ten, List.reverse_append, List.reverse_replicate]
  simp

theorem two_block_long_trailing_not_ge_hundred {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length)
    (hM : 100 ≤ M) : False := by
  have hTor := two_block_long_trailing_value_one_or_two hmem hT hS hL hval hTval hlong hM
  have hTeq := two_block_long_trailing_eq_digitReversal hmem hT hS hL hval hTval hlong
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by omega
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits (rest := [c]) hT hn
  have hcblock : IsBlock c := hT.2.1 c (by simp)
  have hpad := block_eq_padded_digits hcblock hTval
    (palindromic_trailing_value_ne_zero hmem hT hTval)
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  have hnval : Nat.ofDigits 10 (decimalDigits n).reverse = n := ofDigits_decimalDigits n
  have hsum := two_block_sum_eq hS hval hTval
  rcases hTor with hT1 | hT2
  · have hrev1 : digitReversal M = 1 := by simpa [hT1] using hTeq.symm
    obtain ⟨k, hk⟩ := digitReversal_eq_one_iff_pow_ten hM0 hrev1
    have hk1 : 1 ≤ k := by
      have : 10 ≤ M := by omega
      have : 10 ^ 1 ≤ 10 ^ k := by simpa [hk] using this
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp this
    have hbform : b = 1 :: List.replicate k 0 := by
      simpa [hb, hk] using decimalDigits_pow_ten k
    have hcform : c = List.replicate (c.length - 1) 0 ++ [1] := by
      have hdig1 : decimalDigits 1 = [1] := decimalDigits_of_lt_ten (by decide) (by decide)
      have hlen1 : digitLength 1 = 1 := digitLength_one
      have := hpad
      rw [hT1, hlen1, hdig1] at this
      exact this
    have hdigits : decimalDigits n =
        (1 :: List.replicate k 0) ++ (List.replicate (c.length - 1) 0 ++ [1]) := by
      rw [← hflat, hbform]
      conv_lhs => rw [hcform]
    have hnform : n = 10 ^ (k + (c.length - 1) + 1) + 1 := by
      have hvaln := value_of_one_zeros_one (k := k) (m := c.length - 1)
      rw [← hnval, hdigits]
      exact hvaln
    have hfac : Nat.factorial M = 10 ^ (k + (c.length - 1) + 1) := by
      have : n = Nat.factorial M + 1 := by
        simpa [hT1] using hsum
      omega
    have h3 : 3 ∣ Nat.factorial M := three_dvd_factorial_of_three_le (by omega)
    have : 3 ∣ 10 ^ (k + (c.length - 1) + 1) := by simpa [hfac] using h3
    exact three_not_dvd_pow_ten _ this
  · have hrev2 : digitReversal M = 2 := by simpa [hT2] using hTeq.symm
    obtain ⟨k, hk⟩ := digitReversal_eq_two_iff_two_mul_pow_ten hM0 hrev2
    have hk1 : 1 ≤ k := by
      have : 20 ≤ M := by omega
      by_contra hk0
      have : k = 0 := by omega
      have : M = 2 := by simpa [this] using hk
      omega
    have hbform : b = 2 :: List.replicate k 0 := by
      simpa [hb, hk] using decimalDigits_two_mul_pow_ten k
    have hcform : c = List.replicate (c.length - 1) 0 ++ [2] := by
      have hdig2 : decimalDigits 2 = [2] := decimalDigits_of_lt_ten (by decide) (by decide)
      have hlen2 : digitLength 2 = 1 := digitLength_two
      have := hpad
      rw [hT2, hlen2, hdig2] at this
      exact this
    have hdigits : decimalDigits n =
        (2 :: List.replicate k 0) ++ (List.replicate (c.length - 1) 0 ++ [2]) := by
      rw [← hflat, hbform]
      conv_lhs => rw [hcform]
    have hnform : n = 2 * 10 ^ (k + (c.length - 1) + 1) + 2 := by
      have hvaln := value_of_two_zeros_two (k := k) (m := c.length - 1)
      rw [← hnval, hdigits]
      exact hvaln
    have hfac : Nat.factorial M = 2 * 10 ^ (k + (c.length - 1) + 1) := by
      have : n = Nat.factorial M + 2 := by
        simpa [hT2] using hsum
      omega
    have h3 : 3 ∣ Nat.factorial M := three_dvd_factorial_of_three_le (by omega)
    have : 3 ∣ 2 * 10 ^ (k + (c.length - 1) + 1) := by simpa [hfac] using h3
    exact three_not_dvd_two_mul_pow_ten _ this

theorem two_block_long_trailing_leading_value_le_ninetynine {n M : ℕ}
    {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hlong : b.length < c.length) :
    M ≤ 99 := by
  by_contra hgt
  have hge : 100 ≤ M := by omega
  exact two_block_long_trailing_not_ge_hundred hmem hT hS hL hval rfl hlong hge

theorem palindromicTwoBlockLongTrailing_finite :
    PalindromicTwoBlockLongTrailingMembers.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, c, hT, hS, hL, hlong⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨[b, c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 99 :=
    two_block_long_trailing_leading_value_le_ninetynine hmem hT hS hL rfl hlong
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

theorem two_block_leading_value_le_ninetynine {n M : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M) :
    M ≤ 99 := by
  by_cases hshort : c.length ≤ b.length
  · have hM := two_block_leading_value_le_six_of_short_trailing
      hmem hT hS hval rfl hshort
    omega
  · have hlong : b.length < c.length := Nat.lt_of_not_ge hshort
    exact two_block_long_trailing_leading_value_le_ninetynine hmem hT hS hL hval hlong

theorem palindromicTwoBlockLeading_finite :
    PalindromicTwoBlockLeadingMembers.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, c, hT, hS, hL⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨[b, c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 99 :=
    two_block_leading_value_le_ninetynine hmem hT hS hL rfl
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨[b, c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Two-block palindromic leading-largest members are finite. Witnesses with at
least three blocks remain outside this bound. -/
def PalindromicTwoBlockLeadingFinite : Prop :=
  PalindromicTwoBlockLeadingMembers.Finite

theorem palindromicTwoBlockLeadingFinite : PalindromicTwoBlockLeadingFinite :=
  palindromicTwoBlockLeading_finite

theorem digitLength_eq_one_of_le_six {M : ℕ} (hM1 : 1 ≤ M) (hM : M ≤ 6) :
    digitLength M = 1 :=
  digitLength_eq_one_of_lt_ten hM1 (by omega)

theorem two_block_short_trailing_digitLength_two {n M : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hval : blockValue b = M)
    (hshort : c.length ≤ b.length) :
    digitLength n = 2 := by
  have hn := palindromicMember_ne_zero hmem
  have hMle : M ≤ 6 :=
    two_block_leading_value_le_six_of_short_trailing hmem hT hS hval rfl hshort
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero (rest := [c]) hT hn
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hM0)
  have hlen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := [c]) hT hn hval
  have hb1 : b.length = 1 := by
    simpa [hlen] using digitLength_eq_one_of_le_six hM1 hMle
  have hcpos : 1 ≤ c.length :=
    List.length_pos_iff.mpr (hT.2.1 c (by simp)).1
  have hc1 : c.length = 1 := by omega
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  simp [digitLength, ← hflat, hb1, hc1]

theorem two_block_short_trailing_impossible {n : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hshort : c.length ≤ b.length) : False := by
  have hD := two_block_short_trailing_digitLength_two hmem hT hS rfl hshort
  have hlen2 : n ∈ PalindromicMembersOfLength 2 := ⟨hmem, hD⟩
  rw [palindromicMembersOfLength_two_empty] at hlen2
  exact hlen2.elim

theorem two_block_equal_length_impossible {n : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hlen : b.length = c.length) : False :=
  two_block_short_trailing_impossible hmem hT hS (by omega)

theorem digitReversal_eq_self_of_lt_ten {M : ℕ} (hM : M ≠ 0) (hlt : M < 10) :
    digitReversal M = M := by
  have hdig := decimalDigits_of_lt_ten hM hlt
  simp [digitReversal, hdig]

theorem value_of_digit_zeros_digit {d k m : ℕ} :
    Nat.ofDigits 10 ((d :: List.replicate k 0) ++ (List.replicate m 0 ++ [d])).reverse =
      d * 10 ^ (k + m + 1) + d := by
  have hrev :
      ((d :: List.replicate k 0) ++ (List.replicate m 0 ++ [d])).reverse =
        d :: (List.replicate (m + k) 0 ++ [d]) := by
    simp [List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.replicate_append_replicate]
  rw [hrev]
  have hzeros : ∀ t, Nat.ofDigits 10 (List.replicate t 0 ++ [d]) = d * 10 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      simp [List.replicate_succ, Nat.ofDigits, ih, Nat.pow_succ]
      ring
  simp [Nat.ofDigits, hzeros]
  ring

theorem two_block_long_trailing_not_le_nine {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length)
    (hMle : M ≤ 9) : False := by
  have hn := palindromicMember_ne_zero hmem
  have hM2 := two_block_leading_value_ge_two hmem hT hS hL hval
  have hTeq := two_block_long_trailing_eq_digitReversal hmem hT hS hL hval hTval hlong
  have hrev : digitReversal M = M :=
    digitReversal_eq_self_of_lt_ten (by omega) (by omega)
  have hTM : T = M := hTeq.trans hrev
  have hsum := two_block_sum_eq hS hval hTval
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits (rest := [c]) hT hn
  have hbform : b = [M] := by
    simpa [hb] using decimalDigits_of_lt_ten (by omega) (by omega)
  have hcblock : IsBlock c := hT.2.1 c (by simp)
  have hpad := block_eq_padded_digits hcblock hTval
    (palindromic_trailing_value_ne_zero hmem hT hTval)
  have hlenT : digitLength T = 1 :=
    digitLength_eq_one_of_lt_ten (by omega) (by omega)
  have hdigT : decimalDigits T = [T] :=
    decimalDigits_of_lt_ten (by omega) (by omega)
  have hcform : c = List.replicate (c.length - 1) 0 ++ [M] := by
    have hpad' := hpad
    rw [hlenT, hdigT, hTM] at hpad'
    exact hpad'
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  have hdigits : decimalDigits n =
      (M :: List.replicate 0 0) ++ (List.replicate (c.length - 1) 0 ++ [M]) := by
    rw [← hflat, hbform, hcform]
    simp
  have hnform : n = M * 10 ^ (0 + (c.length - 1) + 1) + M := by
    have hnval : Nat.ofDigits 10 (decimalDigits n).reverse = n := ofDigits_decimalDigits n
    rw [← hnval, hdigits]
    exact value_of_digit_zeros_digit
  have hpow : 0 + (c.length - 1) + 1 = c.length := by
    have : 1 ≤ c.length := List.length_pos_iff.mpr hcblock.1
    omega
  have hnform' : n = M * 10 ^ c.length + M := by
    have : c.length - 1 + 1 = c.length := by
      have : 1 ≤ c.length := List.length_pos_iff.mpr hcblock.1
      omega
    simpa [this] using hnform
  have hfac : 2 * Nat.factorial M = M * 10 ^ c.length + M := by
    have : n = Nat.factorial M + Nat.factorial M := by
      simpa [hTM] using hsum
    omega
  have hmul : M * (2 * Nat.factorial (M - 1)) = M * (10 ^ c.length + 1) := by
    have hfact : Nat.factorial M = M * Nat.factorial (M - 1) := by
      have : M = (M - 1) + 1 := by omega
      rw [this, Nat.factorial_succ]
      simp
    calc
      M * (2 * Nat.factorial (M - 1)) = 2 * (M * Nat.factorial (M - 1)) := by ring
      _ = 2 * Nat.factorial M := by rw [hfact]
      _ = M * 10 ^ c.length + M := hfac
      _ = M * (10 ^ c.length + 1) := by ring
  have hcancel : 2 * Nat.factorial (M - 1) = 10 ^ c.length + 1 :=
    Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have heven : (2 * Nat.factorial (M - 1)) % 2 = 0 := by
    simp
  have hodd : (10 ^ c.length + 1) % 2 = 1 := by
    have hpowEven : 10 ^ c.length % 2 = 0 := by
      have : 2 ∣ 10 ^ c.length :=
        dvd_pow (by decide : 2 ∣ 10) (by
          have : 1 ≤ c.length := List.length_pos_iff.mpr hcblock.1
          omega)
      exact Nat.mod_eq_zero_of_dvd this
    omega
  have : (2 * Nat.factorial (M - 1)) % 2 = (10 ^ c.length + 1) % 2 := by
    rw [hcancel]
  omega

theorem eq_mul_pow_ten_of_digitReversal_le_four {M : ℕ} (hM : M ≠ 0)
    (hle : digitReversal M ≤ 4) :
    ∃ k, M = digitReversal M * 10 ^ k ∧ digitReversal M ≤ 4 := by
  have hne : decimalDigits M ≠ [] := by
    intro hz
    exact hM ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using hz))
  obtain ⟨d, ds, hdig⟩ : ∃ d ds, decimalDigits M = d :: ds := by
    cases hds : decimalDigits M with
    | nil => exact (hne hds).elim
    | cons d ds => exact ⟨d, ds, rfl⟩
  have hd : d ≠ 0 := by
    obtain ⟨d', ds', hdig', hd'⟩ := first_digit_ne_zero hM
    have : d = d' := by
      have := hdig.symm.trans hdig'
      exact (List.cons.inj this).1
    simpa [this] using hd'
  have hval : d + 10 * Nat.ofDigits 10 ds = digitReversal M := by
    simp [digitReversal, hdig, Nat.ofDigits]
  have hds0 : Nat.ofDigits 10 ds = 0 := by
    have : d ≤ digitReversal M := by omega
    omega
  have hzeros : ∀ x ∈ ds, x = 0 := fun x hx =>
    Nat.digits_zero_of_eq_zero (by decide : 10 ≠ 0) hds0 x hx
  have hrep : ds = List.replicate ds.length 0 :=
    List.eq_replicate_iff.mpr ⟨rfl, hzeros⟩
  have hdEq : d = digitReversal M := by omega
  refine ⟨ds.length, ?_, hle⟩
  have hMval : Nat.ofDigits 10 (decimalDigits M).reverse = M := ofDigits_decimalDigits M
  have hrev : (decimalDigits M).reverse = List.replicate ds.length 0 ++ [d] := by
    rw [hdig, hrep, List.reverse_cons, List.reverse_replicate]
    simp
  have hval' : Nat.ofDigits 10 (List.replicate ds.length 0 ++ [d]) =
      d * 10 ^ ds.length := by
    rw [ofDigits_zeros_then]
    simp [Nat.ofDigits, Nat.mul_comm]
  calc
    M = Nat.ofDigits 10 (decimalDigits M).reverse := hMval.symm
    _ = Nat.ofDigits 10 (List.replicate ds.length 0 ++ [d]) := by rw [hrev]
    _ = d * 10 ^ ds.length := hval'
    _ = digitReversal M * 10 ^ ds.length := by rw [hdEq]

theorem digits_mul_pow_ten {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (k : ℕ) :
    Nat.digits 10 (d * 10 ^ k) = List.replicate k 0 ++ [d] := by
  induction k with
  | zero =>
    have hpos : 0 < d := by omega
    have hlt : d < 10 := by omega
    have hdef : Nat.digits 10 d = d % 10 :: Nat.digits 10 (d / 10) :=
      Nat.digits_def' (by decide : 1 < 10) hpos
    have hmod : d % 10 = d := Nat.mod_eq_of_lt hlt
    have hdiv : d / 10 = 0 := Nat.div_eq_of_lt hlt
    simp [hdef, hmod, hdiv]
  | succ k ih =>
    have hpos : 0 < d * 10 ^ (k + 1) := by
      have : 0 < 10 ^ (k + 1) := Nat.pow_pos (by decide)
      have : 0 < d := by omega
      exact Nat.mul_pos this ‹0 < 10 ^ (k + 1)›
    have hdef : Nat.digits 10 (d * 10 ^ (k + 1)) =
        (d * 10 ^ (k + 1) % 10) :: Nat.digits 10 (d * 10 ^ (k + 1) / 10) :=
      Nat.digits_def' (by decide : 1 < 10) hpos
    have hmod : d * 10 ^ (k + 1) % 10 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      exact dvd_mul_of_dvd_right (dvd_pow_self 10 (Nat.succ_ne_zero k)) d
    have hdiv : d * 10 ^ (k + 1) / 10 = d * 10 ^ k := by
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_div_cancel _ (by decide : 0 < 10)
    rw [hdef, hmod, hdiv, ih]
    simp [List.replicate_succ]

theorem decimalDigits_mul_pow_ten {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (k : ℕ) :
    decimalDigits (d * 10 ^ k) = d :: List.replicate k 0 := by
  rw [decimalDigits, digits_mul_pow_ten hd1 hd9, List.reverse_append, List.reverse_replicate]
  simp

theorem two_block_long_trailing_not_ge_ten {n M T : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hlong : b.length < c.length)
    (hM : 10 ≤ M) : False := by
  have hle4 := two_block_long_trailing_value_le_four hmem hT hS hL hval hTval hlong hM
  have hTeq := two_block_long_trailing_eq_digitReversal hmem hT hS hL hval hTval hlong
  have hTne : T ≠ 0 := palindromic_trailing_value_ne_zero hmem hT hTval
  have hT1 : 1 ≤ T := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hTne)
  have hM0 : M ≠ 0 := by omega
  obtain ⟨k, hk, _⟩ :=
    eq_mul_pow_ten_of_digitReversal_le_four hM0 (by simpa [hTeq] using hle4)
  have hkM : M = T * 10 ^ k := by
    simpa [hTeq] using hk
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have : k = 0 := by omega
    have : M = T := by simpa [this] using hkM
    omega
  have hn := palindromicMember_ne_zero hmem
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits (rest := [c]) hT hn
  have hbform : b = T :: List.replicate k 0 := by
    have hd9 : T ≤ 9 := by omega
    simpa [hb, hkM] using decimalDigits_mul_pow_ten hT1 hd9 k
  have hcblock : IsBlock c := hT.2.1 c (by simp)
  have hpad := block_eq_padded_digits hcblock hTval hTne
  have hlenT : digitLength T = 1 := digitLength_eq_one_of_lt_ten hT1 (by omega)
  have hdigT : decimalDigits T = [T] := decimalDigits_of_lt_ten (by omega) (by omega)
  have hcform : c = List.replicate (c.length - 1) 0 ++ [T] := by
    simpa [hlenT, hdigT] using hpad
  have hflat : b ++ c = decimalDigits n := by
    simpa using hT.2.2
  have hdigits : decimalDigits n =
      (T :: List.replicate k 0) ++ (List.replicate (c.length - 1) 0 ++ [T]) := by
    rw [← hflat, hbform]
    conv_lhs => rw [hcform]
  have hnform : n = T * 10 ^ (k + (c.length - 1) + 1) + T := by
    have hnval : Nat.ofDigits 10 (decimalDigits n).reverse = n := ofDigits_decimalDigits n
    rw [← hnval, hdigits]
    exact value_of_digit_zeros_digit
  have hsum := two_block_sum_eq hS hval hTval
  have h10 : 10 ∣ Nat.factorial M :=
    Nat.dvd_trans (ten_dvd_factorial_of_five_le (by omega))
      (Nat.factorial_dvd_factorial (by omega : 5 ≤ M))
  have hnmod : n % 10 = Nat.factorial T % 10 := by
    rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd h10]
    simp
  have hMne : decimalDigits M ≠ [] := by
    intro hz
    exact hM0 ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using hz))
  have hlast := palindromic_last_digit_eq_first_digit_of_leading
    (rest := [c]) hmem hT hval hMne
  have hfirst : (decimalDigits M).head hMne = T := by
    have : decimalDigits M = T :: List.replicate k 0 := by
      simpa [hkM] using decimalDigits_mul_pow_ten hT1 (by omega) k
    simp [this]
  have hTfac : Nat.factorial T % 10 = T := by
    have : n % 10 = T := by
      rw [hlast, hfirst]
    rw [← hnmod, this]
  have hTor : T = 1 ∨ T = 2 ∨ T = 4 := by
    interval_cases T <;> simp [Nat.factorial] at hTfac <;> omega
  rcases hTor with hTeq1 | hTeq2 | hTeq4
  · have hkM1 : M = 10 ^ k := by simpa [hTeq1] using hkM
    have hnform1 : n = 10 ^ (k + (c.length - 1) + 1) + 1 := by
      simpa [hTeq1] using hnform
    have hfac1 : Nat.factorial M = 10 ^ (k + (c.length - 1) + 1) := by
      have : n = Nat.factorial M + 1 := by simpa [hTeq1] using hsum
      omega
    have h3 : 3 ∣ Nat.factorial M := three_dvd_factorial_of_three_le (by omega)
    have : 3 ∣ 10 ^ (k + (c.length - 1) + 1) := by simpa [hfac1] using h3
    exact three_not_dvd_pow_ten _ this
  · have hnform2 : n = 2 * 10 ^ (k + (c.length - 1) + 1) + 2 := by
      simpa [hTeq2] using hnform
    have hfac2 : Nat.factorial M = 2 * 10 ^ (k + (c.length - 1) + 1) := by
      have : n = Nat.factorial M + 2 := by simpa [hTeq2] using hsum
      omega
    have h3 : 3 ∣ Nat.factorial M := three_dvd_factorial_of_three_le (by omega)
    have : 3 ∣ 2 * 10 ^ (k + (c.length - 1) + 1) := by simpa [hfac2] using h3
    exact three_not_dvd_two_mul_pow_ten _ this
  · have hnform4 : n = 4 * 10 ^ (k + (c.length - 1) + 1) + 4 := by
      simpa [hTeq4] using hnform
    have hM40 : 40 ≤ M := by
      have : 4 * 10 ^ 1 ≤ 4 * 10 ^ k :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 10) hk1)
      have : 40 ≤ 4 * 10 ^ k := by simpa using this
      simpa [hkM, hTeq4] using this
    have h100 : 100 ∣ Nat.factorial M := hundred_dvd_factorial_of_ten_le (by omega)
    have hn100 : n % 100 = 24 := by
      have hsum4 : n = Nat.factorial M + 24 := by
        have : Nat.factorial 4 = 24 := by decide
        simpa [hTeq4, this] using hsum
      rw [hsum4, Nat.add_mod, Nat.mod_eq_zero_of_dvd h100]
    have hexp : 2 ≤ k + (c.length - 1) + 1 := by
      have : 1 ≤ c.length := List.length_pos_iff.mpr hcblock.1
      omega
    have hdiv100 : 100 ∣ 4 * 10 ^ (k + (c.length - 1) + 1) := by
      have : 100 ∣ 10 ^ (k + (c.length - 1) + 1) := by
        have : 10 ^ 2 ∣ 10 ^ (k + (c.length - 1) + 1) :=
          pow_dvd_pow 10 hexp
        simpa using this
      exact dvd_mul_of_dvd_right this 4
    have hn4 : n % 100 = 4 := by
      rw [hnform4, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv100]
    omega

theorem two_block_long_trailing_impossible {n : ℕ} {b c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n [b, c])
    (hS : truncationSum [b, c] = n)
    (hL : LeadingIsLargest [b, c])
    (hlong : b.length < c.length) : False := by
  let M := blockValue b
  let T := blockValue c
  by_cases hle : M ≤ 9
  · exact two_block_long_trailing_not_le_nine hmem hT hS hL rfl rfl hlong hle
  · exact two_block_long_trailing_not_ge_ten hmem hT hS hL rfl rfl hlong (by omega)

theorem palindromicTwoBlockLeading_empty :
    PalindromicTwoBlockLeadingMembers = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hpal, b, c, hT, hS, hL⟩ := hn
    have hmem : n ∈ PalindromicMembers := ⟨⟨[b, c], hT, hS⟩, hpal⟩
    by_cases hshort : c.length ≤ b.length
    · exact (two_block_short_trailing_impossible hmem hT hS hshort).elim
    · exact (two_block_long_trailing_impossible hmem hT hS hL (Nat.lt_of_not_ge hshort)).elim
  · intro hn
    exact hn.elim

theorem palindromicTwoBlockShortTrailing_empty :
    PalindromicTwoBlockShortTrailingMembers = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hpal, b, c, hT, hS, _, hshort⟩ := hn
    have hmem : n ∈ PalindromicMembers := ⟨⟨[b, c], hT, hS⟩, hpal⟩
    exact (two_block_short_trailing_impossible hmem hT hS hshort).elim
  · intro hn
    exact hn.elim

theorem palindromicTwoBlockEqualLength_empty :
    PalindromicTwoBlockEqualLengthMembers = ∅ := by
  ext n
  constructor
  · intro hn
    have hshort := palindromicTwoBlockEqualLength_subset_short hn
    rw [palindromicTwoBlockShortTrailing_empty] at hshort
    exact hshort.elim
  · intro hn
    exact hn.elim

theorem palindromicTwoBlockLongTrailing_empty :
    PalindromicTwoBlockLongTrailingMembers = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hpal, b, c, hT, hS, hL, hlong⟩ := hn
    have hmem : n ∈ PalindromicMembers := ⟨⟨[b, c], hT, hS⟩, hpal⟩
    exact (two_block_long_trailing_impossible hmem hT hS hL hlong).elim
  · intro hn
    exact hn.elim

theorem palindromicTwoBlockLeading_finite_of_empty :
    PalindromicTwoBlockLeadingMembers.Finite := by
  simp [palindromicTwoBlockLeading_empty]

end A182478
