import Project.Workspace.Palindromic.ThreeBlock

/-!
# N-block palindromic leading-largest witnesses

The three-block sum and residue arguments extend by induction on the middle
blocks. Fixed block counts give finite short-length classes. Small middle
values and long trailing small values are finite when the middle factorial
sum stays below the modulus.
-/

namespace A182478

theorem middleFactorialSum_nil : middleFactorialSum [] = 0 := by
  simp [middleFactorialSum]

theorem middleFactorialSum_cons (m : List ℕ) (ms : List (List ℕ)) :
    middleFactorialSum (m :: ms) =
      Nat.factorial (blockValue m) + middleFactorialSum ms := by
  simp [middleFactorialSum, blockFactorial]

theorem truncationSum_nblock (b c : List ℕ) (middle : List (List ℕ)) :
    truncationSum (b :: middle ++ [c]) =
      Nat.factorial (blockValue b) + middleFactorialSum middle +
        Nat.factorial (blockValue c) := by
  simp [truncationSum, blockFactorial, middleFactorialSum, List.map_append,
    List.sum_append, Nat.add_assoc]

theorem nblock_sum_eq {n M T : ℕ} {b c : List ℕ} {middle : List (List ℕ)}
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hM : blockValue b = M) (hTval : blockValue c = T) :
    n = Nat.factorial M + middleFactorialSum middle + Nat.factorial T := by
  have hsum := truncationSum_nblock b c middle
  simpa [hM, hTval] using hS.symm.trans hsum

theorem nblock_values_le_leading {M : ℕ} {b c : List ℕ} {middle : List (List ℕ)}
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hval : blockValue b = M) (hM : 2 ≤ M) :
    (∀ m ∈ middle, blockValue m ≤ M) ∧ blockValue c ≤ M := by
  have hM' : 2 ≤ blockValue b := by simpa [hval] using hM
  constructor
  · intro m hm
    have hc : m ∈ b :: middle ++ [c] := by
      simp [hm]
    have := blockValue_le_of_leading_largest (rest := middle ++ [c]) hL hM' hc
    simpa [hval] using this
  · have hc : c ∈ b :: middle ++ [c] := by simp
    have := blockValue_le_of_leading_largest (rest := middle ++ [c]) hL hM' hc
    simpa [hval] using this

theorem middleFactorialSum_le_length_mul {M : ℕ} {middle : List (List ℕ)}
    (h : ∀ m ∈ middle, blockValue m ≤ M) :
    middleFactorialSum middle ≤ middle.length * Nat.factorial M := by
  refine sum_map_le_length_mul middle blockFactorial (Nat.factorial M) ?_
  intro m hm
  exact Nat.factorial_le (h m hm)

theorem nblock_le_length_mul_factorial {n M : ℕ} {b c : List ℕ}
    {middle : List (List ℕ)}
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hval : blockValue b = M) (hM : 2 ≤ M) :
    n ≤ (middle.length + 2) * Nat.factorial M := by
  have hsum := nblock_sum_eq hS hval rfl
  have hle := nblock_values_le_leading hL hval hM
  have hmid := middleFactorialSum_le_length_mul hle.1
  have hTfac : Nat.factorial (blockValue c) ≤ Nat.factorial M :=
    Nat.factorial_le hle.2
  have hnle : n ≤ Nat.factorial M + middle.length * Nat.factorial M + Nat.factorial M := by
    omega
  have hrew :
      Nat.factorial M + middle.length * Nat.factorial M + Nat.factorial M =
        (middle.length + 2) * Nat.factorial M := by
    ring
  omega

theorem nblock_middle_nil_eq_two_block {b c : List ℕ} {middle : List (List ℕ)}
    (hmiddle : middle = []) :
    b :: middle ++ [c] = [b, c] := by
  simp [hmiddle]

theorem nblock_middle_sum_pos {middle : List (List ℕ)} (hne : middle ≠ []) :
    1 ≤ middleFactorialSum middle := by
  cases middle with
  | nil => exact (hne rfl).elim
  | cons m ms =>
    have hpos : 1 ≤ Nat.factorial (blockValue m) :=
      Nat.succ_le_of_lt (Nat.factorial_pos _)
    have hcons := middleFactorialSum_cons m ms
    omega

theorem nblock_trailing_eq_digitReversal_of_length_ge {n M T : ℕ}
    {b c : List ℕ} {middle : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hM : 2 ≤ M)
    (hlen : b.length ≤ c.length) :
    T = digitReversal M := by
  have hle : T ≤ M := by
    simpa [hTval] using (nblock_values_le_leading hL hval hM).2
  have hltM : M < 10 ^ digitLength M := lt_pow_digitLength M
  have hltT : T < 10 ^ digitLength M := lt_of_le_of_lt hle hltM
  have hn := palindromicMember_ne_zero hmem
  have hblen : b.length = digitLength M :=
    leading_block_length_eq_digitLength (rest := middle ++ [c]) hT hn hval
  have hlen' : digitLength M ≤ c.length := by omega
  have htrail : IsTruncation n ((b :: middle) ++ [c]) := by
    simpa using hT
  have hmod := trailing_mod_eq_digitReversal_of_length_ge
    (rest := middle ++ [c]) hmem hT hval htrail hTval hlen'
  have hTmod : T % 10 ^ digitLength M = T := Nat.mod_eq_of_lt hltT
  exact hTmod.symm.trans hmod

/-- Equal first and last lengths do not by themselves make the block lengths
symmetric once there are four or more blocks. When the lengths are symmetric,
the last block is the reverse of the first. -/
theorem nblock_last_eq_reverse_first_of_symmetric {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hsym : SymmetricBlockLengths bs) :
    bs.getLast hT.1 = (bs.head hT.1).reverse :=
  last_block_eq_reverse_first_of_palindrome hT hn hpal hsym

theorem nblock_residue_of_ge_hundred {n M T : ℕ} {b c : List ℕ}
    {middle : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M) :
    (middleFactorialSum middle + Nat.factorial T) % 10 ^ digitLength M =
      digitReversal M := by
  have hsum := nblock_sum_eq hS hval hTval
  have hdvd := ten_pow_dvd_factorial_of_ge_hundred hM
  have hmod : n % 10 ^ digitLength M =
      (middleFactorialSum middle + Nat.factorial T) % 10 ^ digitLength M := by
    rw [hsum, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd]
    simp
  have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading
    (rest := middle ++ [c]) hmem hT hval
  exact hmod.symm.trans hsuf

theorem nblock_middle_sum_dvd_of_length_eq {n M T : ℕ}
    {b c : List ℕ} {middle : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M)
    (hlen : c.length = digitLength M)
    (hfac : Nat.factorial T % 10 ^ digitLength M = T) :
    10 ^ digitLength M ∣ middleFactorialSum middle := by
  have hres := nblock_residue_of_ge_hundred hmem hT hS hval hTval hM
  have htrail : IsTruncation n ((b :: middle) ++ [c]) := by simpa using hT
  have hTeq : T = digitReversal M :=
    trailing_value_eq_digitReversal_of_length_eq
      hmem hT hval htrail hTval hlen
  have hcong :
      (middleFactorialSum middle + Nat.factorial T) % 10 ^ digitLength M = T := by
    simpa [hTeq] using hres
  have hTlt : T < 10 ^ digitLength M := by
    have := digitReversal_lt_pow (M := M)
    simpa [hTeq] using this
  have hsumT :
      (middleFactorialSum middle + T) % 10 ^ digitLength M = T := by
    have :
        (middleFactorialSum middle + Nat.factorial T % 10 ^ digitLength M) %
          10 ^ digitLength M = T := by
      simpa [Nat.add_mod, hfac] using hcong
    simpa [hfac] using this
  have hsummod :
      (middleFactorialSum middle % 10 ^ digitLength M + T) %
        10 ^ digitLength M = T := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hTlt] using hsumT
  have hmod0 : middleFactorialSum middle % 10 ^ digitLength M = 0 := by
    by_cases hsmall :
        middleFactorialSum middle % 10 ^ digitLength M + T < 10 ^ digitLength M
    · have : middleFactorialSum middle % 10 ^ digitLength M + T = T := by
        simpa [Nat.mod_eq_of_lt hsmall] using hsummod
      omega
    · have hge :
          10 ^ digitLength M ≤
            middleFactorialSum middle % 10 ^ digitLength M + T :=
        Nat.le_of_not_gt hsmall
      have hsub :
          (middleFactorialSum middle % 10 ^ digitLength M + T) %
              10 ^ digitLength M =
            middleFactorialSum middle % 10 ^ digitLength M + T -
              10 ^ digitLength M := by
        have hlt2 :
            middleFactorialSum middle % 10 ^ digitLength M + T <
              2 * 10 ^ digitLength M := by
          have : middleFactorialSum middle % 10 ^ digitLength M <
              10 ^ digitLength M :=
            Nat.mod_lt _ (Nat.pow_pos (by decide))
          omega
        rw [Nat.mod_eq_sub_mod hge]
        exact Nat.mod_eq_of_lt (by omega)
      have :
          middleFactorialSum middle % 10 ^ digitLength M + T -
              10 ^ digitLength M = T := by
        simpa [hsub] using hsummod
      omega
  exact Nat.dvd_of_mod_eq_zero hmod0

theorem factorial_le_twentyfour_of_le_four {U : ℕ} (hU : U ≤ 4) :
    Nat.factorial U ≤ 24 := by
  interval_cases U <;> decide

theorem middleFactorialSum_le_twentyfour_mul {middle : List (List ℕ)}
    (h : ∀ m ∈ middle, blockValue m ≤ 4) :
    middleFactorialSum middle ≤ 24 * middle.length := by
  induction middle with
  | nil =>
    simp [middleFactorialSum]
  | cons m ms ih =>
    have hm : blockValue m ≤ 4 := h m (by simp)
    have hms : ∀ x ∈ ms, blockValue x ≤ 4 := fun x hx => h x (by simp [hx])
    have ih' := ih hms
    have hfac := factorial_le_twentyfour_of_le_four hm
    have hcons := middleFactorialSum_cons m ms
    have hlen : (m :: ms).length = ms.length + 1 := rfl
    rw [hcons, hlen, Nat.mul_succ]
    omega

theorem digitLength_ge_three_of_ge_hundred {M : ℕ} (hM : 100 ≤ M) :
    3 ≤ digitLength M := by
  have hlt : M < 10 ^ digitLength M := lt_pow_digitLength M
  by_contra h
  have : digitLength M ≤ 2 := by omega
  have : 10 ^ digitLength M ≤ 10 ^ 2 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) this
  have : M < 100 := lt_of_lt_of_le hlt (by simpa using this)
  omega

theorem thousand_le_ten_pow_digitLength_of_ge_hundred {M : ℕ} (hM : 100 ≤ M) :
    1000 ≤ 10 ^ digitLength M := by
  have hdig := digitLength_ge_three_of_ge_hundred hM
  have : 10 ^ 3 ≤ 10 ^ digitLength M :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hdig
  simpa using this

theorem self_le_factorial : ∀ M : ℕ, M ≤ Nat.factorial M
  | 0 => by simp
  | 1 => by simp
  | M + 2 => by
    have ih := self_le_factorial (M + 1)
    have hfac : Nat.factorial (M + 2) = (M + 2) * Nat.factorial (M + 1) :=
      Nat.factorial_succ (M + 1)
    have hpos : 1 ≤ Nat.factorial (M + 1) :=
      Nat.succ_le_of_lt (Nat.factorial_pos _)
    have : M + 2 ≤ (M + 2) * Nat.factorial (M + 1) :=
      Nat.le_mul_of_pos_right _ hpos
    simpa [hfac] using this

theorem exists_coeff_mul_pow_le_factorial (k : ℕ) :
    ∀ C, ∃ B, ∀ M, B ≤ M → C * M ^ k ≤ Nat.factorial M := by
  induction k with
  | zero =>
    intro C
    refine ⟨C + 1, ?_⟩
    intro M hM
    have hself : M ≤ Nat.factorial M := self_le_factorial M
    simp
    omega
  | succ k ih =>
    intro C
    obtain ⟨B, hB⟩ := ih (C * 2 ^ k)
    refine ⟨max (B + 1) 2, ?_⟩
    intro M hM
    have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
    have hpred : B ≤ M - 1 := by
      have : B + 1 ≤ M := le_trans (le_max_left _ _) hM
      omega
    have ih' : C * 2 ^ k * (M - 1) ^ k ≤ Nat.factorial (M - 1) :=
      hB (M - 1) hpred
    have hMle : M ≤ 2 * (M - 1) := by omega
    have hpow : M ^ k ≤ (2 * (M - 1)) ^ k := Nat.pow_le_pow_left hMle k
    have hpow' : M ^ k ≤ 2 ^ k * (M - 1) ^ k := by
      simpa [Nat.mul_pow] using hpow
    have hmul : C * M ^ k ≤ Nat.factorial (M - 1) := by
      have h1 : C * M ^ k ≤ C * (2 ^ k * (M - 1) ^ k) :=
        Nat.mul_le_mul_left C hpow'
      have h2 : C * (2 ^ k * (M - 1) ^ k) = C * 2 ^ k * (M - 1) ^ k := by
        ring
      omega
    have hstep : C * M ^ (k + 1) ≤ M * Nat.factorial (M - 1) := by
      have : C * M ^ (k + 1) = M * (C * M ^ k) := by
        rw [Nat.pow_succ]
        ring
      rw [this]
      exact Nat.mul_le_mul_left M hmul
    have hfac : M * Nat.factorial (M - 1) = Nat.factorial M := by
      have hMeq : M = (M - 1) + 1 := by omega
      calc
        M * Nat.factorial (M - 1) = ((M - 1) + 1) * Nat.factorial (M - 1) := by
          rw [← hMeq]
        _ = Nat.factorial ((M - 1) + 1) := (Nat.factorial_succ _).symm
        _ = Nat.factorial M := by rw [← hMeq]
    simpa [hfac] using hstep

theorem flatten_length_eq_sum_lengths (bs : List (List ℕ)) :
    bs.flatten.length = (bs.map List.length).sum := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp [List.flatten_cons, List.length_append, ih]

theorem digitLength_le_count_mul_of_short {n L : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs)
    (hshort : ∀ c ∈ bs, c.length ≤ L) :
    digitLength n ≤ bs.length * L := by
  have hflat : bs.flatten.length = digitLength n := by
    simp [digitLength, hT.2.2]
  have hsum := flatten_length_eq_sum_lengths bs
  have hle := sum_map_le_length_mul bs List.length L hshort
  omega

/-- Palindromic leading-largest members with a witness of length `k` whose
blocks are each at most as long as the leading block. -/
def PalindromicShortLengthOfCount (k : ℕ) : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b rest,
        IsTruncation n (b :: rest) ∧
        truncationSum (b :: rest) = n ∧
        LeadingIsLargest (b :: rest) ∧
        (b :: rest).length = k ∧
        ∀ c ∈ b :: rest, c.length ≤ b.length }

theorem short_length_leading_value_bounded (k : ℕ) :
    ∃ B, ∀ n M b rest,
      n ∈ PalindromicMembers →
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      (b :: rest).length = k →
      (∀ c ∈ b :: rest, c.length ≤ b.length) →
      M ≤ B := by
  obtain ⟨B, hB⟩ := exists_coeff_mul_pow_le_factorial k (10 ^ k)
  refine ⟨B, ?_⟩
  intro n M b rest hmem hT hS hL hval hlen hshort
  by_cases hlt : M < B
  · omega
  · have hge : B ≤ M := Nat.le_of_not_gt hlt
    have hn := palindromicMember_ne_zero hmem
    have hM0 : M ≠ 0 := by
      simpa [hval] using leading_value_ne_zero (rest := rest) hT hn
    have hblen : b.length = digitLength M :=
      leading_block_length_eq_digitLength (rest := rest) hT hn hval
    have hshort' : ∀ c ∈ b :: rest, c.length ≤ digitLength M := by
      intro c hc
      simpa [hblen] using hshort c hc
    have hD : digitLength n ≤ (b :: rest).length * digitLength M :=
      digitLength_le_count_mul_of_short hT hshort'
    have hD' : digitLength n ≤ k * digitLength M := by
      simpa [hlen] using hD
    have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
    have hpow : 10 ^ digitLength n ≤ 10 ^ (k * digitLength M) :=
      Nat.pow_le_pow_right (by decide : 0 < 10) hD'
    have hpowk : 10 ^ (k * digitLength M) = (10 ^ digitLength M) ^ k := by
      rw [Nat.mul_comm, Nat.pow_mul]
    have hbase := ten_pow_digitLength_le_ten_mul hM0
    have hle : (10 ^ digitLength M) ^ k ≤ (10 * M) ^ k :=
      Nat.pow_le_pow_left hbase k
    have hmul : (10 * M) ^ k = 10 ^ k * M ^ k := by
      rw [Nat.mul_pow]
    have hnlt' : n < 10 ^ k * M ^ k := by
      have : n < 10 ^ (k * digitLength M) := lt_of_lt_of_le hnlt hpow
      have : n < (10 ^ digitLength M) ^ k := by simpa [hpowk] using this
      have : n < (10 * M) ^ k := lt_of_lt_of_le this hle
      simpa [hmul] using this
    have hgefac : Nat.factorial M ≤ n := by
      have hsum : truncationSum (b :: rest) =
          Nat.factorial (blockValue b) + ((rest.map blockFactorial).sum) := by
        simp [truncationSum, blockFactorial]
      have : Nat.factorial M ≤ truncationSum (b :: rest) := by
        simp [hsum, hval]
      simpa [hS] using this
    have hfac : 10 ^ k * M ^ k ≤ Nat.factorial M := hB M hge
    have : Nat.factorial M < 10 ^ k * M ^ k := lt_of_le_of_lt hgefac hnlt'
    exact (Nat.not_lt_of_ge hfac this).elim

theorem palindromicShortLengthOfCount_finite (k : ℕ) :
    (PalindromicShortLengthOfCount k).Finite := by
  obtain ⟨B, hB⟩ := short_length_leading_value_bounded k
  refine (palindromicLeading_finite_of_value_le B).subset ?_
  intro n hn
  obtain ⟨hpal, b, rest, hT, hS, hL, hlen, hshort⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨b :: rest, hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ B := hB n M b rest hmem hT hS hL rfl hlen hshort
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: rest, hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, rest, hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

theorem nblock_two_block_impossible {n : ℕ} {b c : List ℕ}
    {middle : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hmiddle : middle = []) : False := by
  have hshape := nblock_middle_nil_eq_two_block (b := b) (c := c) hmiddle
  have hmem : n ∈ PalindromicTwoBlockLeadingMembers := by
    refine ⟨hpal, b, c, ?_, ?_, ?_⟩
    · simpa [hshape] using hT
    · simpa [hshape] using hS
    · simpa [hshape] using hL
  rw [palindromicTwoBlockLeading_empty] at hmem
  exact hmem.elim

/-- Palindromic leading-largest witnesses in which every middle value is at most
`4`, the trailing block has length `digitLength M`, and, when `M ≥ 100`,
`10 ^ digitLength M` divides the middle factorial sum. -/
def PalindromicSmallMiddleMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b middle c,
        IsTruncation n (b :: middle ++ [c]) ∧
        truncationSum (b :: middle ++ [c]) = n ∧
        LeadingIsLargest (b :: middle ++ [c]) ∧
        (∀ m ∈ middle, blockValue m ≤ 4) ∧
        c.length = digitLength (blockValue b) ∧
        (100 ≤ blockValue b →
          10 ^ digitLength (blockValue b) ∣ middleFactorialSum middle) }

theorem small_middle_not_ge_hundred_of_length_le {M : ℕ}
    {middle : List (List ℕ)}
    (hM : 100 ≤ M)
    (hmiddle : middle ≠ [])
    (hlen : middle.length ≤ 41)
    (hsmall : ∀ m ∈ middle, blockValue m ≤ 4)
    (hdvd : 10 ^ digitLength M ∣ middleFactorialSum middle) : False := by
  have hsumle := middleFactorialSum_le_twentyfour_mul hsmall
  have hbound : 24 * middle.length ≤ 984 := by
    have : 24 * middle.length ≤ 24 * 41 := Nat.mul_le_mul_left 24 hlen
    omega
  have hpos := nblock_middle_sum_pos hmiddle
  have hge : 10 ^ digitLength M ≤ middleFactorialSum middle :=
    Nat.le_of_dvd hpos hdvd
  have hpow := thousand_le_ten_pow_digitLength_of_ge_hundred hM
  omega

theorem small_middle_leading_value_le_ninetynine_of_length_le {n M : ℕ}
    {b c : List ℕ} {middle : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (_hval : blockValue b = M)
    (hsmall : ∀ m ∈ middle, blockValue m ≤ 4)
    (hlen : middle.length ≤ 41)
    (hdvd : 100 ≤ M → 10 ^ digitLength M ∣ middleFactorialSum middle) :
    M ≤ 99 := by
  by_contra hgt
  have hge : 100 ≤ M := by omega
  by_cases hmiddle : middle = []
  · exact nblock_two_block_impossible hpal hT hS hL hmiddle
  · exact small_middle_not_ge_hundred_of_length_le hge hmiddle hlen hsmall (hdvd hge)

/-- Small-middle members whose witness has at most `41` middle blocks. -/
def PalindromicSmallMiddleShortListMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b middle c,
        IsTruncation n (b :: middle ++ [c]) ∧
        truncationSum (b :: middle ++ [c]) = n ∧
        LeadingIsLargest (b :: middle ++ [c]) ∧
        (∀ m ∈ middle, blockValue m ≤ 4) ∧
        c.length = digitLength (blockValue b) ∧
        middle.length ≤ 41 ∧
        (100 ≤ blockValue b →
          10 ^ digitLength (blockValue b) ∣ middleFactorialSum middle) }

theorem palindromicSmallMiddleShortList_finite :
    PalindromicSmallMiddleShortListMembers.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, middle, c, hT, hS, hL, hsmall, _, hlen, hdvd⟩ := hn
  let M := blockValue b
  have hM : M ≤ 99 :=
    small_middle_leading_value_le_ninetynine_of_length_le
      hpal hT hS hL rfl hsmall hlen hdvd
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: middle ++ [c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, middle ++ [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Leading values of small-middle witnesses with more than `41` middle blocks
are bounded. The short-list case is already bounded by `99`. -/
def PalindromicSmallMiddleManyBlocksValueBounded : Prop :=
  ∃ B : ℕ, ∀ n b middle c,
    n ∈ PalindromicSmallMiddleMembers →
    IsTruncation n (b :: middle ++ [c]) →
    truncationSum (b :: middle ++ [c]) = n →
    LeadingIsLargest (b :: middle ++ [c]) →
    41 < middle.length →
    blockValue b ≤ B

theorem palindromicSmallMiddle_finite_of_many_bound
    (hB : PalindromicSmallMiddleManyBlocksValueBounded) :
    PalindromicSmallMiddleMembers.Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicLeading_finite_of_value_le (max B 99)).subset ?_
  intro n hn
  obtain ⟨hpal, b, middle, c, hT, hS, hL, hsmall, hclen, hdvd⟩ := hn
  let M := blockValue b
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: middle ++ [c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, middle ++ [c], hT, hS, hL, rfl⟩
  by_cases hlen : middle.length ≤ 41
  · have hM : M ≤ 99 :=
      small_middle_leading_value_le_ninetynine_of_length_le
        hpal hT hS hL rfl hsmall hlen hdvd
    exact ⟨hlead, M, le_trans hM (le_max_right B 99), hwith⟩
  · have hM : M ≤ B :=
      hB n b middle c ⟨hpal, b, middle, c, hT, hS, hL, hsmall, hclen, hdvd⟩
        hT hS hL (Nat.lt_of_not_ge hlen)
    exact ⟨hlead, M, le_trans hM (le_max_left B 99), hwith⟩

/-- Palindromic leading-largest witnesses whose trailing block is at least as
long as the leading block, whose trailing value is at most `4`, and whose
middle values are all at most `4`. -/
def PalindromicLongTrailingSmallValues : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b middle c,
        IsTruncation n (b :: middle ++ [c]) ∧
        truncationSum (b :: middle ++ [c]) = n ∧
        LeadingIsLargest (b :: middle ++ [c]) ∧
        b.length ≤ c.length ∧
        (∀ m ∈ middle, blockValue m ≤ 4) ∧
        blockValue c ≤ 4 }

theorem long_trailing_small_values_impossible_of_sum_lt {n M T : ℕ}
    {b c : List ℕ} {middle : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hval : blockValue b = M)
    (hTval : blockValue c = T)
    (hM : 100 ≤ M)
    (hlen : b.length ≤ c.length)
    (hmiddle : middle ≠ [])
    (_hTle : T ≤ 4)
    (hsumlt : middleFactorialSum middle + Nat.factorial T <
      10 ^ digitLength M) : False := by
  have hM2 : 2 ≤ M := by omega
  have hTeq := nblock_trailing_eq_digitReversal_of_length_ge
    hmem hT hL hval hTval hM2 hlen
  have hres := nblock_residue_of_ge_hundred hmem hT hS hval hTval hM
  have hsumeq :
      (middleFactorialSum middle + Nat.factorial T) % 10 ^ digitLength M = T := by
    simpa [hTeq] using hres
  have hsumT : middleFactorialSum middle + Nat.factorial T = T := by
    simpa [Nat.mod_eq_of_lt hsumlt] using hsumeq
  have hTfac : T ≤ Nat.factorial T := self_le_factorial T
  have hpos := nblock_middle_sum_pos hmiddle
  omega

theorem long_trailing_small_values_le_ninetynine_of_sum_lt {n M : ℕ}
    {b c : List ℕ} {middle : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hval : blockValue b = M)
    (hlen : b.length ≤ c.length)
    (hTle : blockValue c ≤ 4)
    (hsumlt : 100 ≤ M →
      middleFactorialSum middle + Nat.factorial (blockValue c) <
        10 ^ digitLength M) :
    M ≤ 99 := by
  by_contra hgt
  have hge : 100 ≤ M := by omega
  by_cases hmiddle : middle = []
  · exact nblock_two_block_impossible hpal hT hS hL hmiddle
  · exact long_trailing_small_values_impossible_of_sum_lt
      hmem hT hS hL hval rfl hge hlen hmiddle hTle (hsumlt hge)

theorem long_trailing_small_values_sum_lt_of_middle_le_forty {M : ℕ}
    {c : List ℕ} {middle : List (List ℕ)}
    (hM : 100 ≤ M)
    (hlen : middle.length ≤ 40)
    (hsmall : ∀ m ∈ middle, blockValue m ≤ 4)
    (hTle : blockValue c ≤ 4) :
    middleFactorialSum middle + Nat.factorial (blockValue c) <
      10 ^ digitLength M := by
  have hsumle := middleFactorialSum_le_twentyfour_mul hsmall
  have hfac := factorial_le_twentyfour_of_le_four hTle
  have hbound :
      middleFactorialSum middle + Nat.factorial (blockValue c) ≤ 984 := by
    have : 24 * middle.length ≤ 24 * 40 := Nat.mul_le_mul_left 24 hlen
    omega
  have hpow := thousand_le_ten_pow_digitLength_of_ge_hundred hM
  omega

theorem long_trailing_small_values_le_ninetynine_of_middle_le_forty {n M : ℕ}
    {b c : List ℕ} {middle : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hval : blockValue b = M)
    (hlen : b.length ≤ c.length)
    (hsmall : ∀ m ∈ middle, blockValue m ≤ 4)
    (hTle : blockValue c ≤ 4)
    (hmidlen : middle.length ≤ 40) :
    M ≤ 99 := by
  refine long_trailing_small_values_le_ninetynine_of_sum_lt
    hmem hpal hT hS hL hval hlen hTle ?_
  intro hge
  exact long_trailing_small_values_sum_lt_of_middle_le_forty hge hmidlen hsmall hTle

/-- Long-trailing small-value members whose witness has at most `40` middle blocks. -/
def PalindromicLongTrailingSmallValuesShortList : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b middle c,
        IsTruncation n (b :: middle ++ [c]) ∧
        truncationSum (b :: middle ++ [c]) = n ∧
        LeadingIsLargest (b :: middle ++ [c]) ∧
        b.length ≤ c.length ∧
        (∀ m ∈ middle, blockValue m ≤ 4) ∧
        blockValue c ≤ 4 ∧
        middle.length ≤ 40 }

theorem palindromicLongTrailingSmallValuesShortList_finite :
    PalindromicLongTrailingSmallValuesShortList.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, middle, c, hT, hS, hL, hlen, hsmall, hTle, hmidlen⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨b :: middle ++ [c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 99 :=
    long_trailing_small_values_le_ninetynine_of_middle_le_forty
      hmem hpal hT hS hL rfl hlen hsmall hTle hmidlen
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: middle ++ [c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, middle ++ [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Long-trailing small-value members whose middle factorial sum plus the
trailing factorial is below `10 ^ digitLength M` whenever `M ≥ 100`. -/
def PalindromicLongTrailingSmallValuesBelowModulus : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b middle c,
        IsTruncation n (b :: middle ++ [c]) ∧
        truncationSum (b :: middle ++ [c]) = n ∧
        LeadingIsLargest (b :: middle ++ [c]) ∧
        b.length ≤ c.length ∧
        (∀ m ∈ middle, blockValue m ≤ 4) ∧
        blockValue c ≤ 4 ∧
        (100 ≤ blockValue b →
          middleFactorialSum middle + Nat.factorial (blockValue c) <
            10 ^ digitLength (blockValue b)) }

theorem palindromicLongTrailingSmallValuesBelowModulus_finite :
    PalindromicLongTrailingSmallValuesBelowModulus.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, middle, c, hT, hS, hL, hlen, _, hTle, hsumlt⟩ := hn
  have hmem : n ∈ PalindromicMembers := ⟨⟨b :: middle ++ [c], hT, hS⟩, hpal⟩
  let M := blockValue b
  have hM : M ≤ 99 :=
    long_trailing_small_values_le_ninetynine_of_sum_lt
      hmem hpal hT hS hL rfl hlen hTle hsumlt
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: middle ++ [c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, middle ++ [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Palindromic leading-largest members with a witness of at least three blocks. -/
def PalindromicNBlockLeadingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b middle c,
        IsTruncation n (b :: middle ++ [c]) ∧
        truncationSum (b :: middle ++ [c]) = n ∧
        LeadingIsLargest (b :: middle ++ [c]) ∧
        middle ≠ [] }

/-- Leading values of palindromic leading-largest witnesses with at least three
blocks are bounded. A finite bound for each fixed block count does not give
this bound, and does not give finiteness of the union over all block counts. -/
def PalindromicNBlockLeadingValueBounded : Prop :=
  ∃ B : ℕ, ∀ n b middle c,
    n ∈ PalindromicNBlockLeadingMembers →
    IsTruncation n (b :: middle ++ [c]) →
    truncationSum (b :: middle ++ [c]) = n →
    LeadingIsLargest (b :: middle ++ [c]) →
    blockValue b ≤ B

theorem palindromicNBlockLeading_finite_of_bound
    (hB : PalindromicNBlockLeadingValueBounded) :
    PalindromicNBlockLeadingMembers.Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicLeading_finite_of_value_le B).subset ?_
  intro n hn
  obtain ⟨hpal, b, middle, c, hT, hS, hL, _hmiddle⟩ := hn
  let M := blockValue b
  have hM : M ≤ B :=
    hB n b middle c ⟨hpal, b, middle, c, hT, hS, hL, _hmiddle⟩ hT hS hL
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: middle ++ [c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, middle ++ [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- The n-block subclass results do not prove finiteness of all palindromic
members, and do not prove finiteness of either full edge class. -/
def PalindromicNBlockLeadingFinite : Prop :=
  PalindromicNBlockLeadingMembers.Finite

theorem palindromicNBlockLeadingFinite_of_bound
    (hB : PalindromicNBlockLeadingValueBounded) :
    PalindromicNBlockLeadingFinite :=
  palindromicNBlockLeading_finite_of_bound hB

end A182478
