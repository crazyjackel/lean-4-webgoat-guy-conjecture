import Project.Workspace.Palindromic.Basic
import Project.Workspace.Pivot.Split
import Project.Workspace.MiddlePivot.Class

/-!
# Non-palindromic leading-largest members of A182478

Leading-largest members split into the palindromic and non-palindromic classes.
If the palindromic class is finite, leading-largest finiteness is equivalent to
finiteness of the non-palindromic class. The non-palindromic class is finite
when its leading block values are bounded.
-/

namespace A182478

/-- Leading-largest members whose decimal digits are not a palindrome. -/
def NonPalindromicLeadingLargestMembers : Set ℕ :=
  { n | n ∈ LeadingLargestMembers ∧ digitReversal n ≠ n }

/-- Non-palindromic leading-largest members with a witness of leading value `M`. -/
def NonPalindromicLeadingLargestWithValue (M : ℕ) : Set ℕ :=
  { n | n ∈ LeadingLargestWithValue M ∧ digitReversal n ≠ n }

/-- The non-palindromic leading-largest class is finite. -/
def NonPalindromicLeadingLargestFinite : Prop :=
  NonPalindromicLeadingLargestMembers.Finite

/-- Leading values of non-palindromic leading-largest witnesses are bounded. -/
def NonPalindromicLeadingValueBounded : Prop :=
  ∃ B : ℕ, ∀ M : ℕ,
    (NonPalindromicLeadingLargestWithValue M).Nonempty → M ≤ B

theorem mem_nonPalindromicLeadingLargestMembers_iff {n : ℕ} :
    n ∈ NonPalindromicLeadingLargestMembers ↔
      (∃ M, n ∈ NonPalindromicLeadingLargestWithValue M) := by
  constructor
  · intro hn
    obtain ⟨M, hM⟩ := mem_leadingLargestMembers_iff.mp hn.1
    exact ⟨M, hM, hn.2⟩
  · rintro ⟨M, hM, hnp⟩
    exact ⟨mem_leadingLargestMembers_iff.mpr ⟨M, hM⟩, hnp⟩

theorem palindromicLeading_disjoint_nonPalindromic :
    Disjoint PalindromicLeadingLargestMembers
      NonPalindromicLeadingLargestMembers := by
  refine Set.disjoint_left.2 ?_
  intro n hp hn
  exact hn.2 hp.2

theorem leadingLargestMembers_eq_palindromic_union_nonPalindromic :
    LeadingLargestMembers =
      PalindromicLeadingLargestMembers ∪
        NonPalindromicLeadingLargestMembers := by
  ext n
  constructor
  · intro hn
    by_cases hpal : digitReversal n = n
    · exact Or.inl ⟨hn, hpal⟩
    · exact Or.inr ⟨hn, hpal⟩
  · intro hn
    rcases hn with hp | hnp
    · exact hp.1
    · exact hnp.1

theorem palindromicLeading_finite_of_leadingLargest
    (h : LeadingLargestFinite) :
    PalindromicLeadingLargestMembers.Finite :=
  palindromicLeading_finite_of_leading h

theorem nonPalindromicLeading_finite_of_leadingLargest
    (h : LeadingLargestFinite) :
    NonPalindromicLeadingLargestMembers.Finite :=
  h.subset fun _ hn => hn.1

theorem leadingLargestFinite_of_palindromic_and_nonPalindromic
    (hP : PalindromicLeadingLargestMembers.Finite)
    (hN : NonPalindromicLeadingLargestMembers.Finite) :
    LeadingLargestFinite := by
  have hunion :
      (PalindromicLeadingLargestMembers ∪
        NonPalindromicLeadingLargestMembers).Finite :=
    hP.union hN
  exact hunion.subset fun n hn => by
    have : n ∈ PalindromicLeadingLargestMembers ∪
        NonPalindromicLeadingLargestMembers := by
      simpa [leadingLargestMembers_eq_palindromic_union_nonPalindromic] using hn
    exact this

theorem leadingLargestFinite_iff_palindromic_and_nonPalindromic :
    LeadingLargestFinite ↔
      PalindromicLeadingLargestMembers.Finite ∧
        NonPalindromicLeadingLargestMembers.Finite := by
  constructor
  · intro h
    exact ⟨palindromicLeading_finite_of_leadingLargest h,
      nonPalindromicLeading_finite_of_leadingLargest h⟩
  · intro h
    exact leadingLargestFinite_of_palindromic_and_nonPalindromic h.1 h.2

/-- If the palindromic leading-largest class is finite, the full leading-largest
class is finite exactly when the non-palindromic class is finite. -/
theorem leadingLargestFinite_iff_nonPalindromic_of_palindromic
    (hP : PalindromicLeadingLargestMembers.Finite) :
    LeadingLargestFinite ↔ NonPalindromicLeadingLargestFinite := by
  constructor
  · intro h
    exact nonPalindromicLeading_finite_of_leadingLargest h
  · intro hN
    exact leadingLargestFinite_of_palindromic_and_nonPalindromic hP hN

theorem nonPalindromicLeadingLargestWithValue_finite (M : ℕ) :
    (NonPalindromicLeadingLargestWithValue M).Finite :=
  (leadingLargestWithValue_finite M).subset fun _ hn => hn.1

theorem nonPalindromicLeadingLargestFinite_of_leadingValueBounded
    (hB : NonPalindromicLeadingValueBounded) :
    NonPalindromicLeadingLargestFinite := by
  obtain ⟨B, hB⟩ := hB
  let slices : Set ℕ :=
    ⋃ M ∈ (Finset.range (B + 1) : Set ℕ),
      NonPalindromicLeadingLargestWithValue M
  have hsub : NonPalindromicLeadingLargestMembers ⊆ slices := by
    intro n hn
    obtain ⟨M, hM⟩ := mem_nonPalindromicLeadingLargestMembers_iff.mp hn
    have hMB : M ≤ B := hB M ⟨n, hM⟩
    refine Set.mem_iUnion.2 ⟨M, Set.mem_iUnion.2 ⟨?_, hM⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hMB))
  have hfin : slices.Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ =>
      nonPalindromicLeadingLargestWithValue_finite _
  exact hfin.subset hsub

theorem nonPalindromicLeadingValueBounded_of_leadingValueBounded
    (hB : LeadingValueBounded) : NonPalindromicLeadingValueBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro M hne
  obtain ⟨n, hn⟩ := hne
  exact hB M ⟨n, hn.1⟩

theorem nonPalindromicLeadingLargestFinite_of_leadingValueBounded_global
    (hB : LeadingValueBounded) : NonPalindromicLeadingLargestFinite :=
  nonPalindromicLeadingLargestFinite_of_leadingValueBounded
    (nonPalindromicLeadingValueBounded_of_leadingValueBounded hB)

/-- An equal-length leading-largest witness forces the member to be `1` or `2`. -/
theorem eq_one_or_two_of_equal_length_leading {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hlen : digitLength n = digitLength M) :
    n = 1 ∨ n = 2 := by
  have hle : M ≤ 2 :=
    leading_value_le_two_of_single_block hT hS hn hval hlen
  have hblockLen : b.length = digitLength M :=
    leading_block_length_eq_digitLength hT hn hval
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  have hD : digitLength n = b.length + rest.flatten.length := by
    simp [digitLength, ← hflat]
  have htail : rest.flatten.length = 0 := by
    have : b.length + rest.flatten.length = b.length := by
      rw [← hD, hlen, hblockLen]
    omega
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons c cs =>
      have hc : c ≠ [] := (hT.2.1 c (by simp)).1
      have : c.length + cs.flatten.length = 0 := by
        simpa [List.flatten_cons, List.length_append] using htail
      have : 0 < c.length := List.length_pos_iff.mpr hc
      omega
  subst hrest
  have hnM : n = M := by
    have hb : b = decimalDigits M := by
      simpa [hval] using leading_block_eq_decimalDigits hT hn
    have hdigits : decimalDigits n = decimalDigits M := by
      simpa [hb] using hflat.symm
    have hsame : Nat.ofDigits 10 (decimalDigits n).reverse =
        Nat.ofDigits 10 (decimalDigits M).reverse := by
      rw [hdigits]
    simpa [ofDigits_decimalDigits] using hsame
  have hne0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  have hcases : M = 1 ∨ M = 2 := by omega
  rcases hcases with h1 | h2
  · left
    rw [hnM, h1]
  · right
    rw [hnM, h2]

/-- Equal-length non-palindromic leading-largest members. -/
def EqualLengthNonPalindromicLeadingLargestMembers : Set ℕ :=
  { n | digitReversal n ≠ n ∧
      ∃ b rest,
        IsTruncation n (b :: rest) ∧
        truncationSum (b :: rest) = n ∧
        LeadingIsLargest (b :: rest) ∧
        digitLength n = digitLength (blockValue b) }

theorem equalLengthNonPalindromicLeadingLargestMembers_empty :
    EqualLengthNonPalindromicLeadingLargestMembers = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hnp, b, rest, hT, hS, hL, hlen⟩ := hn
    have hmem : n ∈ LeadingLargestWithValue (blockValue b) :=
      ⟨b, rest, hT, hS, hL, rfl⟩
    have hn0 : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
    have hcases :=
      eq_one_or_two_of_equal_length_leading hT hS hn0 rfl hlen
    rcases hcases with h1 | h2
    · exact hnp (by simp [h1, digitReversal_one])
    · exact hnp (by simp [h2, digitReversal_two])
  · intro h
    exact h.elim

theorem equalLengthNonPalindromicLeadingLargestMembers_finite :
    EqualLengthNonPalindromicLeadingLargestMembers.Finite := by
  simp [equalLengthNonPalindromicLeadingLargestMembers_empty]

theorem nonPalindromicLeading_not_singleBlock {n : ℕ}
    (hn : n ∈ NonPalindromicLeadingLargestMembers)
    (hs : n ∈ SingleBlockMembers) : False := by
  have hcases := singleBlock_eq_one_or_two hs
  rcases hcases with h1 | h2
  · exact hn.2 (by simp [h1, digitReversal_one])
  · exact hn.2 (by simp [h2, digitReversal_two])

/-- Non-palindromic leading-largest members whose number is longer than the
leading block of a witnessing truncation. -/
def LongerNonPalindromicLeadingLargestMembers : Set ℕ :=
  { n | digitReversal n ≠ n ∧
      ∃ b rest,
        IsTruncation n (b :: rest) ∧
        truncationSum (b :: rest) = n ∧
        LeadingIsLargest (b :: rest) ∧
        digitLength (blockValue b) < digitLength n }

theorem nonPalindromicLeading_longer {n : ℕ}
    (hn : n ∈ NonPalindromicLeadingLargestMembers) :
    n ∈ LongerNonPalindromicLeadingLargestMembers := by
  obtain ⟨hlead, hnp⟩ := hn
  obtain ⟨bs, hT, hS, hL⟩ := hlead
  cases bs with
  | nil => exact (hT.1 rfl).elim
  | cons b rest =>
    have hmem : n ∈ LeadingLargestWithValue (blockValue b) :=
      ⟨b, rest, hT, hS, hL, rfl⟩
    have hn0 : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
    have hle := digitLength_leading_le hT hn0 rfl
    by_cases heq : digitLength n = digitLength (blockValue b)
    · have hempty := equalLengthNonPalindromicLeadingLargestMembers_empty
      have : n ∈ EqualLengthNonPalindromicLeadingLargestMembers :=
        ⟨hnp, b, rest, hT, hS, hL, heq⟩
      simp [hempty] at this
    · have hlt : digitLength (blockValue b) < digitLength n :=
        lt_of_le_of_ne hle (Ne.symm heq)
      exact ⟨hnp, b, rest, hT, hS, hL, hlt⟩

theorem longerNonPalindromic_subset_leading :
    LongerNonPalindromicLeadingLargestMembers ⊆
      NonPalindromicLeadingLargestMembers := by
  intro n hn
  obtain ⟨hnp, b, rest, hT, hS, hL, _⟩ := hn
  exact ⟨⟨b :: rest, hT, hS, hL⟩, hnp⟩

theorem nonPalindromicLeading_eq_longer :
    NonPalindromicLeadingLargestMembers =
      LongerNonPalindromicLeadingLargestMembers := by
  ext n
  constructor
  · exact nonPalindromicLeading_longer
  · exact fun hn => longerNonPalindromic_subset_leading hn

/-- Longer non-palindromic leading-largest members whose remainder is below the
trailing place value. -/
def SmallRemainderNonPalindromicLeadingLargestMembers : Set ℕ :=
  { n | digitReversal n ≠ n ∧
      ∃ b rest,
        IsTruncation n (b :: rest) ∧
        truncationSum (b :: rest) = n ∧
        LeadingIsLargest (b :: rest) ∧
        digitLength (blockValue b) < digitLength n ∧
        remainderSum (b :: rest) (blockValue b) <
          leadingPlace n (blockValue b) }

/-- Longer non-palindromic leading-largest members whose remainder reaches the
trailing place value. -/
def LargeRemainderNonPalindromicLeadingLargestMembers : Set ℕ :=
  { n | digitReversal n ≠ n ∧
      ∃ b rest,
        IsTruncation n (b :: rest) ∧
        truncationSum (b :: rest) = n ∧
        LeadingIsLargest (b :: rest) ∧
        digitLength (blockValue b) < digitLength n ∧
        leadingPlace n (blockValue b) ≤
          remainderSum (b :: rest) (blockValue b) }

theorem longerNonPalindromic_subset_small_or_large :
    LongerNonPalindromicLeadingLargestMembers ⊆
      SmallRemainderNonPalindromicLeadingLargestMembers ∪
        LargeRemainderNonPalindromicLeadingLargestMembers := by
  intro n hn
  obtain ⟨hnp, b, rest, hT, hS, hL, hlt⟩ := hn
  by_cases hsmall :
      remainderSum (b :: rest) (blockValue b) <
        leadingPlace n (blockValue b)
  · exact Or.inl ⟨hnp, b, rest, hT, hS, hL, hlt, hsmall⟩
  · exact Or.inr ⟨hnp, b, rest, hT, hS, hL, hlt, Nat.le_of_not_gt hsmall⟩

theorem smallRemainderNonPalindromic_subset_longer :
    SmallRemainderNonPalindromicLeadingLargestMembers ⊆
      LongerNonPalindromicLeadingLargestMembers := by
  intro n hn
  obtain ⟨hnp, b, rest, hT, hS, hL, hlt, _⟩ := hn
  exact ⟨hnp, b, rest, hT, hS, hL, hlt⟩

theorem largeRemainderNonPalindromic_subset_longer :
    LargeRemainderNonPalindromicLeadingLargestMembers ⊆
      LongerNonPalindromicLeadingLargestMembers := by
  intro n hn
  obtain ⟨hnp, b, rest, hT, hS, hL, hlt, _⟩ := hn
  exact ⟨hnp, b, rest, hT, hS, hL, hlt⟩

/-- Non-palindromic leading values are bounded when the remainder is below the
trailing place value. -/
def NonPalindromicLeadingPartBounded : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    digitReversal n ≠ n →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    remainderSum (b :: rest) M < leadingPlace n M →
      M ≤ B

/-- Non-palindromic leading values are bounded when the witness is longer than
its leading block and the remainder reaches the trailing place value. -/
def NonPalindromicPrefixWindowLargeRemainderBounded : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    digitReversal n ≠ n →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength M < digitLength n →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
      M ≤ B

theorem nonPalindromicLeadingPartBounded_of_leadingPartBounded
    (hB : LeadingPartBounded) : NonPalindromicLeadingPartBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro n M b rest _hnp hT hS hL hval hR
  exact hB n M b rest hT hS hL hval hR

theorem nonPalindromicPrefixWindowLargeRemainderBounded_of_largeRemainder
    (hLrg : LargeRemainderCannotChangeLeadingDigits) :
    NonPalindromicPrefixWindowLargeRemainderBounded := by
  refine ⟨1, ?_⟩
  intro n M b rest _hnp hT hS hL hval _hlt hR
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

theorem nonPalindromicLeadingValueBounded_of_leadingPart_and_largeRemainder
    (hB : NonPalindromicLeadingPartBounded)
    (hLrg : NonPalindromicPrefixWindowLargeRemainderBounded) :
    NonPalindromicLeadingValueBounded := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨C, hC⟩ := hLrg
  refine ⟨max B C, ?_⟩
  intro M hne
  obtain ⟨n, hn⟩ := hne
  obtain ⟨hslice, hnp⟩ := hn
  obtain ⟨b, rest, hT, hS, hL, hval⟩ := hslice
  have hn0 : n ≠ 0 := ne_zero_of_leadingLargestWithValue ⟨b, rest, hT, hS, hL, hval⟩
  by_cases hlen : digitLength n = digitLength M
  · have : n ∈ EqualLengthNonPalindromicLeadingLargestMembers :=
      ⟨hnp, b, rest, hT, hS, hL, by simpa [hval] using hlen⟩
    have hempty := equalLengthNonPalindromicLeadingLargestMembers_empty
    simp [hempty] at this
  · have hle : digitLength M ≤ digitLength n :=
      digitLength_leading_le hT hn0 hval
    have hlt : digitLength M < digitLength n :=
      lt_of_le_of_ne hle (Ne.symm hlen)
    by_cases hbelow : remainderSum (b :: rest) M < leadingPlace n M
    · exact le_trans (hB n M b rest hnp hT hS hL hval hbelow) (le_max_left _ _)
    · exact le_trans
        (hC n M b rest hnp hT hS hL hval hlt (Nat.le_of_not_gt hbelow))
        (le_max_right _ _)

theorem nonPalindromicLeadingLargestFinite_of_leadingPart_and_largeRemainder
    (hB : NonPalindromicLeadingPartBounded)
    (hLrg : NonPalindromicPrefixWindowLargeRemainderBounded) :
    NonPalindromicLeadingLargestFinite :=
  nonPalindromicLeadingLargestFinite_of_leadingValueBounded
    (nonPalindromicLeadingValueBounded_of_leadingPart_and_largeRemainder hB hLrg)

/-- If the palindromic leading-largest class is finite, a bound on the
non-palindromic leading values makes the full leading-largest class finite. -/
theorem leadingLargestFinite_of_palindromic_and_nonPalindromicBound
    (hP : PalindromicLeadingLargestMembers.Finite)
    (hB : NonPalindromicLeadingValueBounded) :
    LeadingLargestFinite :=
  leadingLargestFinite_of_palindromic_and_nonPalindromic hP
    (nonPalindromicLeadingLargestFinite_of_leadingValueBounded hB)

end A182478
