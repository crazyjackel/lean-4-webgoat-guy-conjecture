import Project.Workspace.Palindromic.Basic

/-!
# Palindromic Suffix
-/

namespace A182478

theorem palindromic_suffix_eq_reverse_leading {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M) :
    (decimalDigits n).drop (digitLength n - digitLength M) =
      (decimalDigits M).reverse := by
  have hn := palindromicMember_ne_zero hmem
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits hT hn
  have hlen : b.length = digitLength M :=
    leading_block_length_eq_digitLength hT hn hval
  have hle : digitLength M ≤ digitLength n := by
    have : b.length ≤ (decimalDigits n).length := by
      have hflat : b ++ rest.flatten = decimalDigits n := by
        simpa using hT.2.2
      have : b.length ≤ (b ++ rest.flatten).length := by simp
      simpa [hflat] using this
    simpa [hlen, digitLength] using this
  have htake : (decimalDigits n).take (digitLength M) = decimalDigits M := by
    have hpref : (decimalDigits n).take b.length = b := by
      have hflat : b ++ rest.flatten = decimalDigits n := by
        simpa using hT.2.2
      rw [← hflat]
      simp
    have htakeLen : (decimalDigits n).take b.length = decimalDigits M := by
      simpa [hb] using hpref
    simpa [hlen, digitLength] using htakeLen
  have hsuf := palindrome_suffix_eq_reverse_prefix (palindrome_digits hn hmem.2) hle
  simpa [htake] using hsuf

theorem suffix_value_eq_digitReversal {M : ℕ} :
    blockValue (decimalDigits M).reverse = digitReversal M := by
  simp [blockValue, digitReversal]

theorem trailing_value_eq_digitReversal_of_suffix {n M : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (_hT : IsTruncation n (init ++ [b]))
    (hsuf : b = (decimalDigits M).reverse) :
    blockValue b = digitReversal M := by
  simp [hsuf, blockValue, digitReversal]

/-- Block lengths read the same forwards and backwards. -/
def SymmetricBlockLengths (bs : List (List ℕ)) : Prop :=
  bs.map List.length = (bs.map List.length).reverse

theorem first_length_eq_last_of_symmetric {bs : List (List ℕ)}
    (hne : bs ≠ []) (hsym : SymmetricBlockLengths bs) :
    (bs.head hne).length = (bs.getLast hne).length := by
  have hlen : (bs.map List.length).head (by simpa using hne) =
      (bs.map List.length).getLast (by simpa using hne) := by
    have hrev : bs.map List.length = (bs.map List.length).reverse := hsym
    have hne' : bs.map List.length ≠ [] := by simpa using hne
    have hhead : (bs.map List.length).head? = some ((bs.map List.length).head hne') :=
      List.head?_eq_some_head hne'
    have hlast : (bs.map List.length).reverse.head? =
        some ((bs.map List.length).getLast hne') := by
      rw [List.head?_reverse, List.getLast?_eq_some_getLast hne']
    have hsame : (bs.map List.length).head? = (bs.map List.length).reverse.head? := by
      rw [← hrev]
    rw [hhead, hlast] at hsame
    exact Option.some.inj hsame
  simpa [List.head_map, List.getLast_map] using hlen

theorem last_block_eq_reverse_first_of_palindrome {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hsym : SymmetricBlockLengths bs) :
    bs.getLast hT.1 = (bs.head hT.1).reverse := by
  have hne := hT.1
  have hlenEq := first_length_eq_last_of_symmetric hne hsym
  let L := (bs.head hne).length
  have hlastLen : (bs.getLast hne).length = L := hlenEq.symm
  have hflat : bs.flatten = decimalDigits n := hT.2.2
  have hpref : (decimalDigits n).take L = bs.head hne := by
    have : bs.flatten.take (bs.head hne).length = bs.head hne := by
      cases bs with
      | nil => exact (hne rfl).elim
      | cons b rest =>
        simp [List.flatten_cons]
    simpa [hflat, L] using this
  have hsuf : (decimalDigits n).drop (digitLength n - L) = bs.getLast hne := by
    have hdrop : bs.flatten.drop (bs.flatten.length - (bs.getLast hne).length) =
        bs.getLast hne := by
      have happ : bs.dropLast ++ [bs.getLast hne] = bs :=
        List.dropLast_append_getLast hne
      have hflat' : bs.flatten = bs.dropLast.flatten ++ bs.getLast hne := by
        conv_lhs => rw [← happ]
        simp [List.flatten_append]
      have hlen' : bs.flatten.length - (bs.getLast hne).length = bs.dropLast.flatten.length := by
        rw [hflat']
        simp
      rw [hlen', hflat']
      simp
    have hlenFlat : bs.flatten.length = digitLength n := by
      simp [hflat, digitLength]
    have hsuf' : (decimalDigits n).drop ((decimalDigits n).length - L) = bs.getLast hne := by
      simpa [hflat, hlastLen] using hdrop
    simpa [digitLength] using hsuf'
  have hle : L ≤ digitLength n := by
    have : (bs.head hne).length ≤ bs.flatten.length := by
      cases bs with
      | nil => exact (hne rfl).elim
      | cons b rest =>
        simp [List.flatten_cons, List.length_append]
    simpa [L, hflat, digitLength] using this
  have hrev := palindrome_suffix_eq_reverse_prefix (palindrome_digits hn hpal) hle
  have : bs.getLast hne = ((decimalDigits n).take L).reverse := by
    rw [← hsuf, hrev]
  simpa [hpref] using this

theorem first_eq_last_of_symmetric_palindromic_blocks {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    bs.getLast hT.1 = bs.head hT.1 := by
  have hrev := last_block_eq_reverse_first_of_palindrome hT hn hpal hsym
  have hhead : (bs.head hT.1).reverse = bs.head hT.1 :=
    hblocks _ (List.head_mem hT.1)
  simpa [hhead] using hrev

theorem first_value_eq_last_of_symmetric_palindromic_blocks {n : ℕ}
    {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    blockValue (bs.head hT.1) = blockValue (bs.getLast hT.1) := by
  have heq := first_eq_last_of_symmetric_palindromic_blocks hT hn hpal hsym hblocks
  simp [heq]

theorem trailing_of_symmetric_leading {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b)
    (hL : LeadingIsLargest bs) :
    TrailingIsLargest bs := by
  have heq := first_eq_last_of_symmetric_palindromic_blocks hT hn hpal hsym hblocks
  cases bs with
  | nil => exact (hT.1 rfl).elim
  | cons b rest =>
    have hlast : (b :: rest).getLast (by simp) = b := by
      simpa using heq
    have hrest : ∀ c ∈ rest, blockFactorial c ≤ blockFactorial b := hL
    have hne : b :: rest ≠ [] := by simp
    have happ : (b :: rest).dropLast ++ [(b :: rest).getLast hne] = b :: rest :=
      List.dropLast_append_getLast hne
    have hform : (b :: rest).dropLast ++ [b] = b :: rest := by
      simpa [hlast] using happ
    have htrail : TrailingIsLargest ((b :: rest).dropLast ++ [b]) := by
      rw [trailingIsLargest_iff]
      intro c hc
      have hc' : c ∈ b :: rest := by
        have : c ∈ (b :: rest).dropLast ++ [b] := by
          simp [hc]
        simpa [hform] using this
      simp at hc'
      rcases hc' with rfl | hc'
      · exact le_rfl
      · exact hrest c hc'
    simpa [hform] using htrail

theorem leading_value_eq_trailing_value_of_symmetric {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hn : n ≠ 0) (hpal : digitReversal n = n)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    blockValue (bs.head hT.1) =
      blockValue ((digitReversedBlocks bs).getLast (digitReversedBlocks_ne_nil hT.1)) := by
  have heq := first_eq_last_of_symmetric_palindromic_blocks hT hn hpal hsym hblocks
  have hrev : digitReversedBlocks bs = bs.reverse :=
    digitReversedBlocks_eq_reverse hblocks
  have hlast : (digitReversedBlocks bs).getLast (digitReversedBlocks_ne_nil hT.1) =
      bs.head hT.1 := by
    have hne := hT.1
    simp [hrev, List.getLast_reverse]
  have hheadPal : (bs.head hT.1).reverse = bs.head hT.1 :=
    hblocks _ (List.head_mem hT.1)
  simp [hlast]

/-- The suffix and symmetry constraints fix the end digits. They do not by
themselves bound the leading value or the trailing value. -/
def PalindromeEndDigitsConstrained : Prop :=
  ∀ n, n ∈ PalindromicMembers →
    ∀ hne : decimalDigits n ≠ [],
      (decimalDigits n).head hne = (decimalDigits n).getLast hne

theorem palindromeEndDigitsConstrained : PalindromeEndDigitsConstrained := by
  intro n hn hne
  exact palindrome_first_eq_last (palindromicMember_ne_zero hn) hn.2 hne

/-- Leading values of palindromic leading-largest witnesses are bounded. -/
def PalindromicLeadingValueBounded : Prop :=
  ∃ B : ℕ, ∀ M : ℕ,
    (∃ n ∈ PalindromicLeadingLargestMembers, n ∈ LeadingLargestWithValue M) → M ≤ B

/-- Trailing values of palindromic trailing-largest witnesses are bounded. -/
def PalindromicTrailingValueBounded : Prop :=
  ∃ B : ℕ, ∀ T : ℕ,
    (∃ n ∈ PalindromicTrailingLargestMembers, n ∈ TrailingLargestWithValue T) → T ≤ B

/-- Palindromic members have bounded digit length. -/
def PalindromicDigitLengthBounded : Prop :=
  ∃ B : ℕ, ∀ n ∈ PalindromicMembers, digitLength n ≤ B

theorem palindromicLeading_finite_of_palindromicLeadingValueBounded
    (hB : PalindromicLeadingValueBounded) :
    PalindromicLeadingLargestMembers.Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicLeading_finite_of_value_le B).subset ?_
  intro n hn
  have hlead : n ∈ LeadingLargestMembers := hn.1
  obtain ⟨M, hM⟩ := mem_leadingLargestMembers_iff.mp hlead
  have hMB : M ≤ B := hB M ⟨n, hn, hM⟩
  exact ⟨hn, M, hMB, hM⟩

theorem palindromicTrailing_finite_of_palindromicTrailingValueBounded
    (hB : PalindromicTrailingValueBounded) :
    PalindromicTrailingLargestMembers.Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicTrailing_finite_of_value_le B).subset ?_
  intro n hn
  have htrail : n ∈ TrailingLargestMembers := hn.1
  obtain ⟨T, hT⟩ := mem_trailingLargestMembers_iff.mp htrail
  have hTB : T ≤ B := hB T ⟨n, hn, hT⟩
  exact ⟨hn, T, hTB, hT⟩

theorem palindromicMembersFinite_of_digitLengthBounded
    (hB : PalindromicDigitLengthBounded) : PalindromicMembersFinite := by
  obtain ⟨B, hB⟩ := hB
  refine Set.Finite.subset (Set.finite_le_nat (10 ^ B)) ?_
  intro n hn
  have hD : digitLength n ≤ B := hB n hn
  have hlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤ 10 ^ B :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hD
  exact Nat.le_of_lt (lt_of_lt_of_le hlt hmono)

theorem palindromicEdge_union_finite
    (hL : PalindromicLeadingLargestMembers.Finite)
    (hT : PalindromicTrailingLargestMembers.Finite) :
    (PalindromicLeadingLargestMembers ∪ PalindromicTrailingLargestMembers).Finite :=
  hL.union hT

theorem palindromicTrailing_finite_of_leading_transfer
    (hEq : PalindromicEdgeTransfer)
    (hL : PalindromicLeadingLargestMembers.Finite) :
    PalindromicTrailingLargestMembers.Finite := by
  refine hL.subset ?_
  intro n hn
  exact ⟨(hEq n hn.2).mpr hn.1, hn.2⟩

theorem palindromicLeading_finite_of_trailing_transfer
    (hEq : PalindromicEdgeTransfer)
    (hT : PalindromicTrailingLargestMembers.Finite) :
    PalindromicLeadingLargestMembers.Finite := by
  refine hT.subset ?_
  intro n hn
  exact ⟨(hEq n hn.2).mp hn.1, hn.2⟩

/-- Palindromic leading-largest members that have a digit-palindromic-block witness. -/
def PalindromicBlockLeadingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ LeadingIsLargest bs ∧
        ∀ b ∈ bs, b.reverse = b }

theorem palindromicBlockLeading_subset_leading {n : ℕ}
    (hn : n ∈ PalindromicBlockLeadingMembers) :
    n ∈ PalindromicLeadingLargestMembers := by
  obtain ⟨hpal, bs, hT, hS, hL, _⟩ := hn
  exact ⟨⟨bs, hT, hS, hL⟩, hpal⟩

theorem palindromicBlockLeading_subset_trailing {n : ℕ}
    (hn : n ∈ PalindromicBlockLeadingMembers) :
    n ∈ PalindromicTrailingLargestMembers := by
  obtain ⟨hpal, bs, hT, hS, hL, hblocks⟩ := hn
  exact ⟨trailing_of_palindromic_leading hpal hT hS hL hblocks, hpal⟩

theorem palindromicBlockLeading_finite_of_leadingValueBounded
    (hB : PalindromicLeadingValueBounded) :
    PalindromicBlockLeadingMembers.Finite :=
  (palindromicLeading_finite_of_palindromicLeadingValueBounded hB).subset
    fun _ hn => palindromicBlockLeading_subset_leading hn

theorem transferred_palindromic_trailing_finite_of_leading_bound
    (hB : PalindromicLeadingValueBounded)
    (_hblocks : ∀ n, n ∈ PalindromicLeadingLargestMembers →
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ LeadingIsLargest bs ∧
        ∀ b ∈ bs, b.reverse = b) :
    PalindromicBlockLeadingMembers.Finite ∧
      (PalindromicBlockLeadingMembers ⊆ PalindromicTrailingLargestMembers) :=
  ⟨palindromicBlockLeading_finite_of_leadingValueBounded hB,
    fun _ hn => palindromicBlockLeading_subset_trailing hn⟩

end A182478
