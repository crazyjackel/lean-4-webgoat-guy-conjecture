import Project.A182478.Palindromic.Suffix

/-!
# Palindromic Leading
-/

namespace A182478

/-- Palindromic leading-largest members with leading value at most `9`. -/
def PalindromicLeadingLargestAtMostNine : Set ℕ :=
  { n | n ∈ PalindromicLeadingLargestMembers ∧
      ∃ M, M ≤ 9 ∧ n ∈ LeadingLargestWithValue M }

/-- Palindromic trailing-largest members with trailing value at most `9`. -/
def PalindromicTrailingLargestAtMostNine : Set ℕ :=
  { n | n ∈ PalindromicTrailingLargestMembers ∧
      ∃ T, T ≤ 9 ∧ n ∈ TrailingLargestWithValue T }

/-- Palindromic leading-largest members that have a witness with leading value at least `10`. -/
def PalindromicLeadingLargestAtLeastTen : Set ℕ :=
  { n | n ∈ PalindromicLeadingLargestMembers ∧
      ∃ M, 10 ≤ M ∧ n ∈ LeadingLargestWithValue M }

theorem palindromicLeadingAtMostNine_finite :
    PalindromicLeadingLargestAtMostNine.Finite :=
  palindromicLeading_finite_of_value_le 9

theorem palindromicTrailingAtMostNine_finite :
    PalindromicTrailingLargestAtMostNine.Finite :=
  palindromicTrailing_finite_of_value_le 9

theorem palindromicLeading_finite_of_atLeastTen
    (h : PalindromicLeadingLargestAtLeastTen.Finite) :
    PalindromicLeadingLargestMembers.Finite := by
  refine (palindromicLeadingAtMostNine_finite.union h).subset ?_
  intro n hn
  obtain ⟨M, hM⟩ := mem_leadingLargestMembers_iff.mp hn.1
  by_cases hle : M ≤ 9
  · exact Or.inl ⟨hn, M, hle, hM⟩
  · exact Or.inr ⟨hn, M, Nat.succ_le_of_lt (Nat.lt_of_not_ge hle), hM⟩

theorem palindromicLeadingAtLeastTen_finite_of_leading
    (h : PalindromicLeadingLargestMembers.Finite) :
    PalindromicLeadingLargestAtLeastTen.Finite :=
  h.subset fun _ hn => hn.1

theorem palindromicLeading_finite_iff_atLeastTen :
    PalindromicLeadingLargestMembers.Finite ↔
      PalindromicLeadingLargestAtLeastTen.Finite :=
  ⟨palindromicLeadingAtLeastTen_finite_of_leading,
    palindromicLeading_finite_of_atLeastTen⟩

theorem digitLength_ge_two_of_ten_le {M : ℕ} (hM : 10 ≤ M) :
    2 ≤ digitLength M := by
  by_contra hlt
  have hle : digitLength M ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
  have hltM : M < 10 ^ digitLength M := lt_pow_digitLength M
  have hpow : 10 ^ digitLength M ≤ 10 ^ 1 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hle
  have : M < 10 := lt_of_lt_of_le hltM (by simpa using hpow)
  omega

theorem palindromic_leading_length_ge_two {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (hM : 10 ≤ M) :
    2 ≤ digitLength n ∧ 2 ≤ b.length := by
  have hn := palindromicMember_ne_zero hmem
  have hlen : b.length = digitLength M :=
    leading_block_length_eq_digitLength hT hn hval
  have hMlen : 2 ≤ digitLength M := digitLength_ge_two_of_ten_le hM
  have hblen : 2 ≤ b.length := by simpa [hlen] using hMlen
  have hle : b.length ≤ digitLength n := by
    have hflat : b ++ rest.flatten = decimalDigits n := by
      simpa using hT.2.2
    have : b.length ≤ (b ++ rest.flatten).length := by simp
    simpa [hflat, digitLength] using this
  exact ⟨le_trans hblen hle, hblen⟩

theorem first_digit_of_leading {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M)
    (hne : decimalDigits n ≠ []) (hMne : decimalDigits M ≠ []) :
    (decimalDigits n).head hne = (decimalDigits M).head hMne := by
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits hT hn
  have hpref : (decimalDigits n).take b.length = b := by
    have hflat : b ++ rest.flatten = decimalDigits n := by
      simpa using hT.2.2
    rw [← hflat]
    simp
  have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
  have hheadb : b.head hbne = (decimalDigits n).head hne := by
    have : (decimalDigits n).take b.length ≠ [] := by
      simpa [hpref] using hbne
    have htake : ((decimalDigits n).take b.length).head this = (decimalDigits n).head hne :=
      List.head_take this
    have hbeq : ((decimalDigits n).take b.length).head this = b.head hbne := by
      simp [hpref]
    exact hbeq.symm.trans htake
  have hheadM : b.head hbne = (decimalDigits M).head hMne := by
    simp [hb]
  exact hheadb.symm.trans hheadM

theorem palindromic_last_digit_eq_first_digit_of_leading {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M) :
    ∀ hMne : decimalDigits M ≠ [],
      n % 10 = (decimalDigits M).head hMne := by
  intro hMne
  have hn := palindromicMember_ne_zero hmem
  have hne : decimalDigits n ≠ [] := by
    intro h
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using h))
  have hfirst := first_digit_of_leading hT hn hval hne hMne
  have hpal := palindrome_first_eq_last hn hmem.2 hne
  have hlast := last_digit_eq_mod10 hn hne
  rw [← hlast, ← hpal, hfirst]

theorem palindromic_first_digit_of_leading_eq_smallFactorialSum {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hval : blockValue b = M) :
    ∀ hMne : decimalDigits M ≠ [],
      (decimalDigits M).head hMne = smallFactorialSum (b :: rest) % 10 := by
  intro hMne
  have hlast := palindromic_last_digit_eq_first_digit_of_leading hmem hT hval hMne
  have hsmall := member_mod10_eq_smallFactorialSum hS
  rw [← hlast, hsmall]

theorem palindromic_leading_value_eq_smallFactorialSum_of_lt_ten {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hval : blockValue b = M)
    (hM : M < 10) :
    M = smallFactorialSum (b :: rest) % 10 := by
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  have hdig : decimalDigits M = [M] := decimalDigits_of_lt_ten hM0 hM
  have hMne : decimalDigits M ≠ [] := by simp [hdig]
  have hhead := palindromic_first_digit_of_leading_eq_smallFactorialSum
    hmem hT hS hval hMne
  have : (decimalDigits M).head hMne = M := by
    simp [hdig]
  rw [← this, hhead]

theorem palindromic_last_two_eq_reverse_first_two_of_leading {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (hM : 10 ≤ M) :
    (decimalDigits n).drop (digitLength n - 2) =
      ((decimalDigits M).take 2).reverse := by
  have hn := palindromicMember_ne_zero hmem
  have hlen := palindromic_leading_length_ge_two hmem hT hval hM
  have hD : 2 ≤ digitLength n := hlen.1
  have hsuf := palindromic_last_two_digits_reverse_first_two hn hmem.2 hD
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits hT hn
  have hpref : (decimalDigits n).take b.length = b := by
    have hflat : b ++ rest.flatten = decimalDigits n := by
      simpa using hT.2.2
    rw [← hflat]
    simp
  have htake : (decimalDigits n).take 2 = (decimalDigits M).take 2 := by
    have hblen : 2 ≤ b.length := hlen.2
    have : (decimalDigits n).take 2 = b.take 2 := by
      rw [← hpref, List.take_take, Nat.min_eq_left hblen]
    simpa [hb] using this
  simpa [htake] using hsuf

theorem palindromic_leading_mod100_eq_lowFactorialSum {n : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hS : truncationSum (b :: rest) = n) :
    n % 100 = lowFactorialSum (b :: rest) % 100 :=
  palindromic_mod100_eq_lowFactorialSum hmem hS

theorem leading_palindrome_ne_mod_zero {M : ℕ} (hM : M ≠ 0)
    (hpal : (decimalDigits M).reverse = decimalDigits M) :
    M % 10 ≠ 0 := by
  intro hmod
  have hne : decimalDigits M ≠ [] := by
    intro h
    exact hM ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using h))
  have hlast := last_digit_eq_mod10 hM hne
  have hfirst := first_digit_ne_zero hM
  obtain ⟨d, ds, hdig, hd⟩ := hfirst
  have hhead : (decimalDigits M).head hne = d := by
    simp [hdig]
  have hlastEq : (decimalDigits M).getLast hne = (decimalDigits M).head hne := by
    have h1 : (decimalDigits M).head? = some ((decimalDigits M).head hne) :=
      List.head?_eq_some_head hne
    have h2 : (decimalDigits M).reverse.head? = some ((decimalDigits M).getLast hne) := by
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]
    have hsame : (decimalDigits M).head? = (decimalDigits M).reverse.head? := by
      rw [hpal]
    rw [h1, h2] at hsame
    exact (Option.some.inj hsame).symm
  have : (decimalDigits M).getLast hne ≠ 0 := by
    rw [hlastEq, hhead]
    exact hd
  exact this (hlast.trans hmod)

theorem palindromic_suffix_eq_leading_digits_of_palindrome {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (hpalM : (decimalDigits M).reverse = decimalDigits M) :
    (decimalDigits n).drop (digitLength n - digitLength M) = decimalDigits M := by
  have hsuf := palindromic_suffix_eq_reverse_leading hmem hT hval
  simpa [hpalM] using hsuf

theorem palindromic_mod_pow_eq_leading_of_palindrome {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (hpalM : (decimalDigits M).reverse = decimalDigits M) :
    n % 10 ^ digitLength M = M := by
  have hn := palindromicMember_ne_zero hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  have _hmod : M % 10 ≠ 0 := leading_palindrome_ne_mod_zero hM0 hpalM
  have hsuf := palindromic_suffix_eq_leading_digits_of_palindrome hmem hT hval hpalM
  have hlen : b.length = digitLength M :=
    leading_block_length_eq_digitLength hT hn hval
  have htake : (Nat.digits 10 n).take (digitLength M) = Nat.digits 10 M := by
    have hle : digitLength M ≤ digitLength n := by
      have hflat : b ++ rest.flatten = decimalDigits n := by
        simpa using hT.2.2
      have : b.length ≤ (b ++ rest.flatten).length := by simp
      have : b.length ≤ digitLength n := by
        simpa [hflat, digitLength] using this
      simpa [hlen] using this
    have hrev : ((decimalDigits n).drop (digitLength n - digitLength M)).reverse =
        (Nat.digits 10 n).take (digitLength M) := by
      rw [List.reverse_drop]
      have hlenDigits : (Nat.digits 10 n).length = digitLength n := by
        simp [digitLength, decimalDigits, List.length_reverse]
      have hsub : (Nat.digits 10 n).length - (digitLength n - digitLength M) =
          digitLength M := by
        rw [hlenDigits]
        exact Nat.sub_sub_self hle
      have hmin : min (digitLength M) (Nat.digits 10 n).length = digitLength M := by
        rw [hlenDigits]
        exact Nat.min_eq_left hle
      simp [decimalDigits, hsub]
    have hdigits : (decimalDigits M).reverse = Nat.digits 10 M := by
      simp [decimalDigits]
    rw [← hrev, hsuf, hdigits]
  have hmodpow : n % 10 ^ digitLength M =
      Nat.ofDigits 10 ((Nat.digits 10 n).take (digitLength M)) :=
    Nat.self_mod_pow_eq_ofDigits_take (digitLength M) n (by decide)
  rw [hmodpow, htake, Nat.ofDigits_digits]

/-- The end-digit constraints fix the first digits of `M`. They do not by
themselves bound the leading value. -/
def PalindromicLeadingEndDigitsConstrained : Prop :=
  ∀ n M b rest,
    n ∈ PalindromicMembers →
    IsTruncation n (b :: rest) →
    blockValue b = M →
    ∀ hMne : decimalDigits M ≠ [],
      n % 10 = (decimalDigits M).head hMne

theorem palindromicLeadingEndDigitsConstrained :
    PalindromicLeadingEndDigitsConstrained := by
  intro n M b rest hmem hT hval hMne
  exact palindromic_last_digit_eq_first_digit_of_leading hmem hT hval hMne

/-- Every block has length `1`. -/
def OneDigitBlocks (bs : List (List ℕ)) : Prop :=
  ∀ b ∈ bs, b.length = 1

theorem oneDigitBlock_reverse {b : List ℕ} (hlen : b.length = 1) :
    b.reverse = b := by
  match b with
  | [d] => simp
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

theorem oneDigitBlocks_palindrome {bs : List (List ℕ)}
    (h : OneDigitBlocks bs) : ∀ b ∈ bs, b.reverse = b :=
  fun b hb => oneDigitBlock_reverse (h b hb)

theorem blockValue_length_one {b : List ℕ} (hlen : b.length = 1) :
    ∃ d, b = [d] ∧ blockValue b = d := by
  match b with
  | [d] =>
    refine ⟨d, rfl, ?_⟩
    simp [blockValue]
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

theorem blockFactorial_le_nine_factorial {b : List ℕ}
    (hb : IsBlock b) (hlen : b.length = 1) :
    blockFactorial b ≤ Nat.factorial 9 := by
  obtain ⟨d, hb', hval⟩ := blockValue_length_one hlen
  have hd : d < 10 := hb.2 d (by simp [hb'])
  have : d ≤ 9 := Nat.le_pred_of_lt hd
  simpa [blockFactorial, hval] using Nat.factorial_le this

theorem oneDigit_sum_le {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (h1 : OneDigitBlocks bs) :
    n ≤ digitLength n * Nat.factorial 9 := by
  have hle : ∀ c ∈ bs, blockFactorial c ≤ Nat.factorial 9 := by
    intro c hc
    exact blockFactorial_le_nine_factorial (hT.2.1 c hc) (h1 c hc)
  have hsum : truncationSum bs ≤ bs.length * Nat.factorial 9 :=
    sum_map_le_length_mul bs blockFactorial (Nat.factorial 9) hle
  have hk : bs.length ≤ digitLength n := blocks_length_le_digits hT
  have hnle : n ≤ bs.length * Nat.factorial 9 := by
    simpa [hS] using hsum
  exact le_trans hnle (Nat.mul_le_mul_right _ hk)

theorem digitLength_lt_of_oneDigit {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (h1 : OneDigitBlocks bs) (hn : n ≠ 0) :
    digitLength n < digitBound (Nat.factorial 9) := by
  have hle := oneDigit_sum_le hT hS h1
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn
  by_contra hge
  have hge' : digitBound (Nat.factorial 9) ≤ digitLength n := Nat.le_of_not_gt hge
  have hlt : digitLength n * Nat.factorial 9 < 10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge (Nat.factorial 9) _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

/-- Members that have a witnessing truncation into one-digit blocks. -/
def OneDigitBlockMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ OneDigitBlocks bs }

theorem oneDigitBlockMembers_finite : OneDigitBlockMembers.Finite := by
  refine Set.Finite.subset
    (Set.finite_le_nat (10 ^ digitBound (Nat.factorial 9))) ?_
  intro n hn
  obtain ⟨bs, hT, hS, h1⟩ := hn
  have hn0 : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  have hDlt : digitLength n < digitBound (Nat.factorial 9) :=
    digitLength_lt_of_oneDigit hT hS h1 hn0
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤ 10 ^ digitBound (Nat.factorial 9) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hDlt)
  exact Nat.le_of_lt (lt_of_lt_of_le hnlt hmono)

/-- Palindromic members that have a one-digit-block witness. -/
def PalindromicOneDigitBlockMembers : Set ℕ :=
  { n | n ∈ OneDigitBlockMembers ∧ digitReversal n = n }

theorem palindromicOneDigitBlockMembers_finite :
    PalindromicOneDigitBlockMembers.Finite :=
  oneDigitBlockMembers_finite.subset fun _ hn => hn.1

/-- Palindromic members with a one-digit-block leading-largest witness. -/
def PalindromicOneDigitLeadingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ LeadingIsLargest bs ∧
        OneDigitBlocks bs }

/-- Palindromic members with a one-digit-block trailing-largest witness. -/
def PalindromicOneDigitTrailingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ TrailingIsLargest bs ∧
        OneDigitBlocks bs }

theorem palindromicOneDigitLeading_mem_oneDigit {n : ℕ}
    (hn : n ∈ PalindromicOneDigitLeadingMembers) : n ∈ OneDigitBlockMembers := by
  obtain ⟨_, bs, hT, hS, _, h1⟩ := hn
  exact ⟨bs, hT, hS, h1⟩

theorem palindromicOneDigitTrailing_mem_oneDigit {n : ℕ}
    (hn : n ∈ PalindromicOneDigitTrailingMembers) : n ∈ OneDigitBlockMembers := by
  obtain ⟨_, bs, hT, hS, _, h1⟩ := hn
  exact ⟨bs, hT, hS, h1⟩

theorem palindromicOneDigitLeading_finite :
    PalindromicOneDigitLeadingMembers.Finite :=
  oneDigitBlockMembers_finite.subset fun _ hn =>
    palindromicOneDigitLeading_mem_oneDigit hn

theorem palindromicOneDigitTrailing_finite :
    PalindromicOneDigitTrailingMembers.Finite :=
  oneDigitBlockMembers_finite.subset fun _ hn =>
    palindromicOneDigitTrailing_mem_oneDigit hn

theorem trailing_of_palindromic_oneDigit_leading {n : ℕ}
    (hn : n ∈ PalindromicOneDigitLeadingMembers) :
    n ∈ TrailingLargestMembers := by
  obtain ⟨hpal, bs, hT, hS, hL, h1⟩ := hn
  exact trailing_of_palindromic_leading hpal hT hS hL (oneDigitBlocks_palindrome h1)

theorem leading_of_palindromic_oneDigit_trailing {n : ℕ}
    (hn : n ∈ PalindromicOneDigitTrailingMembers) :
    n ∈ LeadingLargestMembers := by
  obtain ⟨hpal, bs, hT, hS, hL, h1⟩ := hn
  exact leading_of_palindromic_trailing hpal hT hS hL (oneDigitBlocks_palindrome h1)

theorem palindromicOneDigitLeading_subset_trailing {n : ℕ}
    (hn : n ∈ PalindromicOneDigitLeadingMembers) :
    n ∈ PalindromicTrailingLargestMembers :=
  ⟨trailing_of_palindromic_oneDigit_leading hn, hn.1⟩

theorem palindromicOneDigitTrailing_subset_leading {n : ℕ}
    (hn : n ∈ PalindromicOneDigitTrailingMembers) :
    n ∈ PalindromicLeadingLargestMembers :=
  ⟨leading_of_palindromic_oneDigit_trailing hn, hn.1⟩

/-- Palindromic leading-largest members with a symmetric digit-palindromic witness. -/
def PalindromicSymmetricLeadingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ LeadingIsLargest bs ∧
        SymmetricBlockLengths bs ∧ ∀ b ∈ bs, b.reverse = b }

theorem palindromicSymmetric_trailing {n : ℕ} {bs : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : LeadingIsLargest bs)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    TrailingIsLargest bs ∧
      blockValue (bs.head hT.1) =
        blockValue ((digitReversedBlocks bs).getLast (digitReversedBlocks_ne_nil hT.1)) := by
  have hn : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  exact ⟨trailing_of_symmetric_leading hT hn hpal hsym hblocks hL,
    leading_value_eq_trailing_value_of_symmetric hT hn hpal hsym hblocks⟩

theorem palindromicSymmetric_mem_trailing {n : ℕ}
    (hn : n ∈ PalindromicSymmetricLeadingMembers) :
    n ∈ PalindromicTrailingLargestMembers := by
  obtain ⟨hpal, bs, hT, hS, hL, hsym, hblocks⟩ := hn
  have htrail := (palindromicSymmetric_trailing hpal hT hS hL hsym hblocks).1
  exact ⟨⟨bs, hT, hS, htrail⟩, hpal⟩

theorem palindromicSymmetric_trailing_value_eq_leading {n : ℕ} {bs : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (_hL : LeadingIsLargest bs)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    blockValue (bs.getLast hT.1) = blockValue (bs.head hT.1) := by
  have hn : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  exact (first_value_eq_last_of_symmetric_palindromic_blocks hT hn hpal hsym hblocks).symm

theorem palindromicSymmetric_leading_value_le_of_trailing_bound
    (hB : PalindromicTrailingValueBounded)
    {n : ℕ} {bs : List (List ℕ)}
    (hmem : n ∈ PalindromicSymmetricLeadingMembers)
    (hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : LeadingIsLargest bs)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    ∃ B : ℕ, blockValue (bs.head hT.1) ≤ B := by
  obtain ⟨B, hB⟩ := hB
  have htrailMem := palindromicSymmetric_mem_trailing hmem
  have hvalEq := palindromicSymmetric_trailing_value_eq_leading hpal hT hS hL hsym hblocks
  have hne := hT.1
  have hform : bs.dropLast ++ [bs.getLast hne] = bs := List.dropLast_append_getLast hne
  have hwith : n ∈ TrailingLargestWithValue (blockValue (bs.getLast hne)) := by
    refine ⟨bs.dropLast, bs.getLast hne, ?_, ?_, ?_, rfl⟩
    · simpa [hform] using hT
    · simpa [hform] using hS
    · have htrail := (palindromicSymmetric_trailing hpal hT hS hL hsym hblocks).1
      simpa [hform] using htrail
  have hle : blockValue (bs.getLast hne) ≤ B :=
    hB _ ⟨n, htrailMem, hwith⟩
  exact ⟨B, by simpa [hvalEq] using hle⟩

theorem palindromicSymmetric_reversed_trailing_value_le_of_leading_bound
    (hB : PalindromicLeadingValueBounded)
    {n : ℕ} {bs : List (List ℕ)}
    (_hmem : n ∈ PalindromicSymmetricLeadingMembers)
    (hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : LeadingIsLargest bs)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    ∃ B : ℕ,
      blockValue ((digitReversedBlocks bs).getLast (digitReversedBlocks_ne_nil hT.1)) ≤ B := by
  obtain ⟨B, hB⟩ := hB
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨bs, hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue (blockValue (bs.head hT.1)) := by
    cases bs with
    | nil => exact (hT.1 rfl).elim
    | cons b rest =>
      exact ⟨b, rest, hT, hS, hL, by simp⟩
  have hle : blockValue (bs.head hT.1) ≤ B := hB _ ⟨n, hlead, hwith⟩
  have heq := (palindromicSymmetric_trailing hpal hT hS hL hsym hblocks).2
  exact ⟨B, by simpa [heq] using hle⟩

theorem palindromicSymmetric_leading_bound_of_trailing_bound
    (hB : PalindromicTrailingValueBounded) :
    ∃ B : ℕ, ∀ n ∈ PalindromicSymmetricLeadingMembers,
      ∃ M, M ≤ B ∧ n ∈ LeadingLargestWithValue M := by
  obtain ⟨B, hbound⟩ := hB
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨hpal, bs, hT, hS, hL, hsym, hblocks⟩ := hn
  have hmem : n ∈ PalindromicSymmetricLeadingMembers :=
    ⟨hpal, bs, hT, hS, hL, hsym, hblocks⟩
  have htrailMem := palindromicSymmetric_mem_trailing hmem
  have hvalEq := palindromicSymmetric_trailing_value_eq_leading hpal hT hS hL hsym hblocks
  have hne := hT.1
  have hform : bs.dropLast ++ [bs.getLast hne] = bs := List.dropLast_append_getLast hne
  have hwith : n ∈ TrailingLargestWithValue (blockValue (bs.getLast hne)) := by
    refine ⟨bs.dropLast, bs.getLast hne, ?_, ?_, ?_, rfl⟩
    · simpa [hform] using hT
    · simpa [hform] using hS
    · have htrail := (palindromicSymmetric_trailing hpal hT hS hL hsym hblocks).1
      simpa [hform] using htrail
  have hle : blockValue (bs.getLast hne) ≤ B := hbound _ ⟨n, htrailMem, hwith⟩
  have hleadVal : blockValue (bs.head hne) ≤ B := by simpa [hvalEq] using hle
  refine ⟨blockValue (bs.head hne), hleadVal, ?_⟩
  cases bs with
  | nil => exact (hT.1 rfl).elim
  | cons b rest =>
    exact ⟨b, rest, hT, hS, hL, by simp⟩

theorem palindromicSymmetric_trailing_bound_of_leading_bound
    (hB : PalindromicLeadingValueBounded) :
    ∃ B : ℕ, ∀ n ∈ PalindromicSymmetricLeadingMembers,
      ∃ T, T ≤ B ∧ n ∈ TrailingLargestWithValue T := by
  obtain ⟨B, hbound⟩ := hB
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨hpal, bs, hT, hS, hL, hsym, hblocks⟩ := hn
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨bs, hT, hS, hL⟩, hpal⟩
  have hne := hT.1
  have hwithLead : n ∈ LeadingLargestWithValue (blockValue (bs.head hne)) := by
    cases bs with
    | nil => exact (hT.1 rfl).elim
    | cons b rest =>
      exact ⟨b, rest, hT, hS, hL, by simp⟩
  have hle : blockValue (bs.head hne) ≤ B := hbound _ ⟨n, hlead, hwithLead⟩
  have hvalEq := palindromicSymmetric_trailing_value_eq_leading hpal hT hS hL hsym hblocks
  have hform : bs.dropLast ++ [bs.getLast hne] = bs := List.dropLast_append_getLast hne
  have hwith : n ∈ TrailingLargestWithValue (blockValue (bs.getLast hne)) := by
    refine ⟨bs.dropLast, bs.getLast hne, ?_, ?_, ?_, rfl⟩
    · simpa [hform] using hT
    · simpa [hform] using hS
    · have htrail := (palindromicSymmetric_trailing hpal hT hS hL hsym hblocks).1
      simpa [hform] using htrail
  exact ⟨blockValue (bs.getLast hne), by simpa [hvalEq] using hle, hwith⟩

/-- On the symmetric subclass, a trailing value bound gives a leading value bound. -/
theorem palindromicSymmetric_bound_transfer_of_trailing
    (hB : PalindromicTrailingValueBounded) :
    ∃ B : ℕ, ∀ n ∈ PalindromicSymmetricLeadingMembers,
      ∃ M, M ≤ B ∧ n ∈ LeadingLargestWithValue M :=
  palindromicSymmetric_leading_bound_of_trailing_bound hB

/-- On the symmetric subclass, a leading value bound gives a trailing value bound. -/
theorem palindromicSymmetric_bound_transfer_of_leading
    (hB : PalindromicLeadingValueBounded) :
    ∃ B : ℕ, ∀ n ∈ PalindromicSymmetricLeadingMembers,
      ∃ T, T ≤ B ∧ n ∈ TrailingLargestWithValue T :=
  palindromicSymmetric_trailing_bound_of_leading_bound hB

/-- Palindromic trailing-largest members with trailing value at most `9`. -/
def PalindromicTrailingLargestAtLeastTen : Set ℕ :=
  { n | n ∈ PalindromicTrailingLargestMembers ∧
      ∃ T, 10 ≤ T ∧ n ∈ TrailingLargestWithValue T }

theorem palindromicTrailing_finite_of_atLeastTen
    (h : PalindromicTrailingLargestAtLeastTen.Finite) :
    PalindromicTrailingLargestMembers.Finite := by
  refine (palindromicTrailingAtMostNine_finite.union h).subset ?_
  intro n hn
  obtain ⟨T, hT⟩ := mem_trailingLargestMembers_iff.mp hn.1
  by_cases hle : T ≤ 9
  · exact Or.inl ⟨hn, T, hle, hT⟩
  · exact Or.inr ⟨hn, T, Nat.succ_le_of_lt (Nat.lt_of_not_ge hle), hT⟩

theorem palindromicTrailingAtLeastTen_finite_of_trailing
    (h : PalindromicTrailingLargestMembers.Finite) :
    PalindromicTrailingLargestAtLeastTen.Finite :=
  h.subset fun _ hn => hn.1

theorem palindromicTrailing_finite_iff_atLeastTen :
    PalindromicTrailingLargestMembers.Finite ↔
      PalindromicTrailingLargestAtLeastTen.Finite :=
  ⟨palindromicTrailingAtLeastTen_finite_of_trailing,
    palindromicTrailing_finite_of_atLeastTen⟩

/-- The claim that the palindromic leading and trailing value bounds are equivalent. -/
def PalindromicValueBoundsEquivalent : Prop :=
  PalindromicLeadingValueBounded ↔ PalindromicTrailingValueBounded

theorem palindromicLeadingValueBounded_of_equivalent
    (hEq : PalindromicValueBoundsEquivalent)
    (hT : PalindromicTrailingValueBounded) :
    PalindromicLeadingValueBounded :=
  hEq.mpr hT

theorem palindromicTrailingValueBounded_of_equivalent
    (hEq : PalindromicValueBoundsEquivalent)
    (hL : PalindromicLeadingValueBounded) :
    PalindromicTrailingValueBounded :=
  hEq.mp hL

theorem palindromicValueBoundsEquivalent_of_both
    (hL : PalindromicLeadingValueBounded → PalindromicTrailingValueBounded)
    (hT : PalindromicTrailingValueBounded → PalindromicLeadingValueBounded) :
    PalindromicValueBoundsEquivalent :=
  ⟨hL, hT⟩

end A182478
