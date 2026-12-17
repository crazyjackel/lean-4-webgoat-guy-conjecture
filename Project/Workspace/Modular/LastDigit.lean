import Project.Workspace.Modular.PrimeFactorial
import Project.Workspace.Edge.Smallest
import Project.Workspace.LeadingLargest.NonPalindromic
import Project.Workspace.TrailingLargest.NonPalindromic
import Project.Workspace.Palindromic.BlockCount
import Project.Workspace.Pivot.Split
import Project.Workspace.MiddlePivot.Class

/-!
# Last-digit modular classes

The last digit takes one of ten values. A category therefore splits into
last-digit classes, and finiteness of every such class implies finiteness of
the category. The same finite-union argument applies to residue classes modulo
a fixed positive modulus, to the last two digits, and to the first digit.
-/

namespace A182478

/-- Members of `s` whose residue modulo `m` is `r`. -/
def residueClass (s : Set ℕ) (m r : ℕ) : Set ℕ :=
  { n | n ∈ s ∧ n % m = r }

/-- Members of `s` whose last digit is `L`. -/
def lastDigitClass (s : Set ℕ) (L : ℕ) : Set ℕ :=
  residueClass s 10 L

/-- Members of `s` whose last two digits are `r`. -/
def lastTwoDigitClass (s : Set ℕ) (r : ℕ) : Set ℕ :=
  residueClass s 100 r

/-- Leading decimal digit of `n`. The value `0` has leading digit `0`. -/
def firstDigit (n : ℕ) : ℕ :=
  if n = 0 then 0 else n / 10 ^ (digitLength n - 1)

/-- Members of `s` whose first digit is `d`. -/
def firstDigitClass (s : Set ℕ) (d : ℕ) : Set ℕ :=
  { n | n ∈ s ∧ firstDigit n = d }

theorem residueClass_subset (s : Set ℕ) (m r : ℕ) :
    residueClass s m r ⊆ s :=
  fun _ hn => hn.1

theorem lastDigitClass_subset (s : Set ℕ) (L : ℕ) :
    lastDigitClass s L ⊆ s :=
  residueClass_subset s 10 L

theorem mem_residueClass_mod {s : Set ℕ} {m n : ℕ} (hm : 0 < m) (hn : n ∈ s) :
    n ∈ residueClass s m (n % m) ∧ n % m < m :=
  ⟨⟨hn, rfl⟩, Nat.mod_lt n hm⟩

theorem subset_residueClass_union (s : Set ℕ) {m : ℕ} (_hm : 0 < m) :
    s ⊆ ⋃ r ∈ (Finset.range m : Set ℕ), residueClass s m r := by
  intro n hn
  refine Set.mem_iUnion.2 ⟨n % m, Set.mem_iUnion.2 ⟨?_, ⟨hn, rfl⟩⟩⟩
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt n _hm))

/-- If every residue class modulo `m` is finite, then the set is finite. -/
theorem finite_of_residueClasses {s : Set ℕ} {m : ℕ} (hm : 0 < m)
    (h : ∀ r < m, (residueClass s m r).Finite) :
    s.Finite := by
  have hunion :
      (⋃ r ∈ (Finset.range m : Set ℕ), residueClass s m r).Finite :=
    (Finset.range m).finite_toSet.biUnion fun r hr =>
      h r (Finset.mem_range.mp hr)
  exact hunion.subset (subset_residueClass_union s hm)

theorem residueClass_finite_of_finite {s : Set ℕ} {m r : ℕ}
    (hs : s.Finite) : (residueClass s m r).Finite :=
  hs.subset (residueClass_subset s m r)

theorem finite_iff_residueClasses {s : Set ℕ} {m : ℕ} (hm : 0 < m) :
    s.Finite ↔ ∀ r < m, (residueClass s m r).Finite := by
  constructor
  · intro hs r _hr
    exact residueClass_finite_of_finite hs
  · exact finite_of_residueClasses hm

theorem subset_lastDigitClass_union (s : Set ℕ) :
    s ⊆ ⋃ L ∈ (Finset.range 10 : Set ℕ), lastDigitClass s L :=
  subset_residueClass_union s (by decide : 0 < 10)

/-- If every last-digit class is finite, then the set is finite. -/
theorem finite_of_lastDigitClasses {s : Set ℕ}
    (h : ∀ L < 10, (lastDigitClass s L).Finite) :
    s.Finite :=
  finite_of_residueClasses (by decide : 0 < 10) h

theorem lastDigitClass_finite_of_finite {s : Set ℕ} {L : ℕ}
    (hs : s.Finite) : (lastDigitClass s L).Finite :=
  residueClass_finite_of_finite hs

theorem finite_iff_lastDigitClasses {s : Set ℕ} :
    s.Finite ↔ ∀ L < 10, (lastDigitClass s L).Finite :=
  finite_iff_residueClasses (by decide : 0 < 10)

/-- Finiteness of the classes modulo `2` implies finiteness of the set. -/
theorem finite_of_modTwoClasses {s : Set ℕ}
    (h : ∀ r < 2, (residueClass s 2 r).Finite) :
    s.Finite :=
  finite_of_residueClasses (by decide : 0 < 2) h

/-- Finiteness of the classes modulo `5` implies finiteness of the set. -/
theorem finite_of_modFiveClasses {s : Set ℕ}
    (h : ∀ r < 5, (residueClass s 5 r).Finite) :
    s.Finite :=
  finite_of_residueClasses (by decide : 0 < 5) h

theorem finite_of_lastTwoDigitClasses {s : Set ℕ}
    (h : ∀ r < 100, (lastTwoDigitClass s r).Finite) :
    s.Finite :=
  finite_of_residueClasses (by decide : 0 < 100) h

theorem firstDigit_lt_ten (n : ℕ) : firstDigit n < 10 := by
  by_cases hn : n = 0
  · simp [firstDigit, hn]
  · simp [firstDigit, hn]
    have hlt : n < 10 ^ digitLength n := lt_pow_digitLength n
    have hD : 0 < digitLength n := digitLength_pos_of_ne_zero hn
    have hpow : 10 ^ digitLength n = 10 ^ (digitLength n - 1) * 10 := by
      have hsucc : digitLength n - 1 + 1 = digitLength n :=
        Nat.sub_add_cancel hD
      calc
        10 ^ digitLength n = 10 ^ (digitLength n - 1 + 1) := by rw [hsucc]
        _ = 10 ^ (digitLength n - 1) * 10 := Nat.pow_succ _ _
    have hpos : 0 < 10 ^ (digitLength n - 1) := Nat.pow_pos (by decide)
    refine (Nat.div_lt_iff_lt_mul hpos).mpr ?_
    rw [Nat.mul_comm, ← hpow]
    exact hlt

theorem subset_firstDigitClass_union (s : Set ℕ) :
    s ⊆ ⋃ d ∈ (Finset.range 10 : Set ℕ), firstDigitClass s d := by
  intro n hn
  refine Set.mem_iUnion.2 ⟨firstDigit n, Set.mem_iUnion.2 ⟨?_, ⟨hn, rfl⟩⟩⟩
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (firstDigit_lt_ten n))

/-- If every first-digit class is finite, then the set is finite. -/
theorem finite_of_firstDigitClasses {s : Set ℕ}
    (h : ∀ d < 10, (firstDigitClass s d).Finite) :
    s.Finite := by
  have hunion :
      (⋃ d ∈ (Finset.range 10 : Set ℕ), firstDigitClass s d).Finite :=
    (Finset.range 10).finite_toSet.biUnion fun d hd =>
      h d (Finset.mem_range.mp hd)
  exact hunion.subset (subset_firstDigitClass_union s)

theorem firstDigitClass_subset (s : Set ℕ) (d : ℕ) :
    firstDigitClass s d ⊆ s :=
  fun _ hn => hn.1

theorem firstDigitClass_finite_of_finite {s : Set ℕ} {d : ℕ}
    (hs : s.Finite) : (firstDigitClass s d).Finite :=
  hs.subset (firstDigitClass_subset s d)

theorem finite_iff_firstDigitClasses {s : Set ℕ} :
    s.Finite ↔ ∀ d < 10, (firstDigitClass s d).Finite := by
  constructor
  · intro hs d _hd
    exact firstDigitClass_finite_of_finite hs
  · exact finite_of_firstDigitClasses

theorem leadingLargestMembers_subset_seq :
    LeadingLargestMembers ⊆ seq := by
  intro n hn
  obtain ⟨bs, hT, hS, _⟩ := hn
  exact ⟨bs, hT, hS⟩

theorem trailingLargestMembers_subset_seq :
    TrailingLargestMembers ⊆ seq := by
  intro n hn
  obtain ⟨bs, hT, hS, _⟩ := hn
  exact ⟨bs, hT, hS⟩

theorem middlePivotMembers_subset_seq :
    MiddlePivotMembers ⊆ seq := by
  intro n hn
  obtain ⟨bs, hT, hS, _⟩ := hn
  exact ⟨bs, hT, hS⟩

theorem longerLeadingLargestMembers_subset_seq :
    LongerLeadingLargestMembers ⊆ seq := by
  intro n hn
  obtain ⟨b, rest, hT, hS, _, _⟩ := hn
  exact ⟨b :: rest, hT, hS⟩

theorem leadingSmallestMembers_subset_seq :
    LeadingSmallestMembers ⊆ seq := by
  intro n hn
  obtain ⟨bs, hT, hS, _⟩ := hn
  exact ⟨bs, hT, hS⟩

theorem trailingSmallestMembers_subset_seq :
    TrailingSmallestMembers ⊆ seq := by
  intro n hn
  obtain ⟨bs, hT, hS, _⟩ := hn
  exact ⟨bs, hT, hS⟩

theorem mixedMembers_subset_seq :
    LeadingLargestTrailingSmallestMembers ⊆ seq := by
  intro n hn
  obtain ⟨bs, hT, hS, _, _⟩ := hn
  exact ⟨bs, hT, hS⟩

theorem leadingLargestAndTrailingSmallest_subset_seq :
    LeadingLargestAndTrailingSmallestMembers ⊆ seq :=
  fun _ hn => leadingLargestMembers_subset_seq hn.1

theorem palindromicMembers_subset_seq : PalindromicMembers ⊆ seq :=
  fun _ hn => hn.1

theorem palindromicLeading_subset_seq :
    PalindromicLeadingLargestMembers ⊆ seq :=
  fun _ hn => leadingLargestMembers_subset_seq hn.1

theorem palindromicTrailing_subset_seq :
    PalindromicTrailingLargestMembers ⊆ seq :=
  fun _ hn => trailingLargestMembers_subset_seq hn.1

theorem nonPalindromicLeading_subset_seq :
    NonPalindromicLeadingLargestMembers ⊆ seq :=
  fun _ hn => leadingLargestMembers_subset_seq hn.1

theorem nonPalindromicTrailing_subset_seq :
    NonPalindromicTrailingLargestMembers ⊆ seq :=
  fun _ hn => trailingLargestMembers_subset_seq hn.1

theorem seq_finite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass seq L).Finite) :
    FiniteSequence :=
  finite_of_lastDigitClasses h

theorem leadingLargestFinite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass LeadingLargestMembers L).Finite) :
    LeadingLargestFinite :=
  finite_of_lastDigitClasses h

theorem trailingLargestFinite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass TrailingLargestMembers L).Finite) :
    TrailingLargestFinite :=
  finite_of_lastDigitClasses h

theorem middlePivotMembers_finite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass MiddlePivotMembers L).Finite) :
    MiddlePivotMembers.Finite :=
  finite_of_lastDigitClasses h

theorem longerLeadingLargestMembers_finite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass LongerLeadingLargestMembers L).Finite) :
    LongerLeadingLargestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem leadingSmallestMembers_finite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass LeadingSmallestMembers L).Finite) :
    LeadingSmallestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem trailingSmallestMembers_finite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass TrailingSmallestMembers L).Finite) :
    TrailingSmallestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem mixedMembers_finite_of_lastDigitClasses
    (h : ∀ L < 10,
      (lastDigitClass LeadingLargestTrailingSmallestMembers L).Finite) :
    LeadingLargestTrailingSmallestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem leadingLargestAndTrailingSmallest_finite_of_lastDigitClasses
    (h : ∀ L < 10,
      (lastDigitClass LeadingLargestAndTrailingSmallestMembers L).Finite) :
    LeadingLargestAndTrailingSmallestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem palindromicMembersFinite_of_lastDigitClasses
    (h : ∀ L < 10, (lastDigitClass PalindromicMembers L).Finite) :
    PalindromicMembersFinite :=
  finite_of_lastDigitClasses h

theorem palindromicLeading_finite_of_lastDigitClasses
    (h : ∀ L < 10,
      (lastDigitClass PalindromicLeadingLargestMembers L).Finite) :
    PalindromicLeadingLargestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem palindromicTrailing_finite_of_lastDigitClasses
    (h : ∀ L < 10,
      (lastDigitClass PalindromicTrailingLargestMembers L).Finite) :
    PalindromicTrailingLargestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem nonPalindromicLeading_finite_of_lastDigitClasses
    (h : ∀ L < 10,
      (lastDigitClass NonPalindromicLeadingLargestMembers L).Finite) :
    NonPalindromicLeadingLargestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem nonPalindromicTrailing_finite_of_lastDigitClasses
    (h : ∀ L < 10,
      (lastDigitClass NonPalindromicTrailingLargestMembers L).Finite) :
    NonPalindromicTrailingLargestMembers.Finite :=
  finite_of_lastDigitClasses h

theorem palindromic_ne_zero_of_leading {n : ℕ}
    (hn : n ∈ PalindromicLeadingLargestMembers) : n ≠ 0 :=
  member_ne_zero (leadingLargestMembers_subset_seq hn.1)

theorem palindromic_ne_zero_of_trailing {n : ℕ}
    (hn : n ∈ PalindromicTrailingLargestMembers) : n ≠ 0 :=
  member_ne_zero (trailingLargestMembers_subset_seq hn.1)

/-- A palindromic member does not end in `0`. -/
theorem palindromic_lastDigitClass_zero_empty :
    lastDigitClass PalindromicMembers 0 = ∅ := by
  ext n
  constructor
  · intro hn
    have hne : n ≠ 0 := palindromicMember_ne_zero hn.1
    exact (mod_ne_zero_of_digitReversal_eq hne hn.1.2 hn.2).elim
  · intro hn
    exact hn.elim

theorem palindromicLeading_lastDigitClass_zero_empty :
    lastDigitClass PalindromicLeadingLargestMembers 0 = ∅ := by
  ext n
  constructor
  · intro hn
    have hne : n ≠ 0 := palindromic_ne_zero_of_leading hn.1
    exact (mod_ne_zero_of_digitReversal_eq hne hn.1.2 hn.2).elim
  · intro hn
    exact hn.elim

theorem palindromicTrailing_lastDigitClass_zero_empty :
    lastDigitClass PalindromicTrailingLargestMembers 0 = ∅ := by
  ext n
  constructor
  · intro hn
    have hne : n ≠ 0 := palindromic_ne_zero_of_trailing hn.1
    exact (mod_ne_zero_of_digitReversal_eq hne hn.1.2 hn.2).elim
  · intro hn
    exact hn.elim

theorem palindromicMembers_subset_nonzero_lastDigits :
    PalindromicMembers ⊆
      ⋃ L ∈ (Finset.range 9 : Set ℕ), lastDigitClass PalindromicMembers (L + 1) := by
  intro n hn
  have hne : n ≠ 0 := palindromicMember_ne_zero hn
  have hmod : n % 10 ≠ 0 := mod_ne_zero_of_digitReversal_eq hne hn.2
  have hlt : n % 10 < 10 := Nat.mod_lt n (by decide)
  have hpos : 1 ≤ n % 10 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmod)
  refine Set.mem_iUnion.2 ⟨n % 10 - 1, Set.mem_iUnion.2 ⟨?_, ⟨hn, ?_⟩⟩⟩
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · omega

/-- Palindromic finiteness follows from finiteness of the last-digit classes
`1` through `9`. -/
theorem palindromicMembersFinite_of_nonzero_lastDigitClasses
    (h : ∀ L, 1 ≤ L → L < 10 → (lastDigitClass PalindromicMembers L).Finite) :
    PalindromicMembersFinite := by
  have hunion :
      (⋃ L ∈ (Finset.range 9 : Set ℕ),
        lastDigitClass PalindromicMembers (L + 1)).Finite :=
    (Finset.range 9).finite_toSet.biUnion fun L hL =>
      h (L + 1) (Nat.succ_le_succ (Nat.zero_le L))
        (Nat.succ_lt_succ (Finset.mem_range.mp hL))
  exact hunion.subset palindromicMembers_subset_nonzero_lastDigits

theorem palindromicLeading_subset_nonzero_lastDigits :
    PalindromicLeadingLargestMembers ⊆
      ⋃ L ∈ (Finset.range 9 : Set ℕ),
        lastDigitClass PalindromicLeadingLargestMembers (L + 1) := by
  intro n hn
  have hne : n ≠ 0 := palindromic_ne_zero_of_leading hn
  have hmod : n % 10 ≠ 0 := mod_ne_zero_of_digitReversal_eq hne hn.2
  have hlt : n % 10 < 10 := Nat.mod_lt n (by decide)
  have hpos : 1 ≤ n % 10 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmod)
  refine Set.mem_iUnion.2 ⟨n % 10 - 1, Set.mem_iUnion.2 ⟨?_, ⟨hn, ?_⟩⟩⟩
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · omega

theorem palindromicLeading_finite_of_nonzero_lastDigitClasses
    (h : ∀ L, 1 ≤ L → L < 10 →
      (lastDigitClass PalindromicLeadingLargestMembers L).Finite) :
    PalindromicLeadingLargestMembers.Finite := by
  have hunion :
      (⋃ L ∈ (Finset.range 9 : Set ℕ),
        lastDigitClass PalindromicLeadingLargestMembers (L + 1)).Finite :=
    (Finset.range 9).finite_toSet.biUnion fun L hL =>
      h (L + 1) (Nat.succ_le_succ (Nat.zero_le L))
        (Nat.succ_lt_succ (Finset.mem_range.mp hL))
  exact hunion.subset palindromicLeading_subset_nonzero_lastDigits

theorem palindromicTrailing_subset_nonzero_lastDigits :
    PalindromicTrailingLargestMembers ⊆
      ⋃ L ∈ (Finset.range 9 : Set ℕ),
        lastDigitClass PalindromicTrailingLargestMembers (L + 1) := by
  intro n hn
  have hne : n ≠ 0 := palindromic_ne_zero_of_trailing hn
  have hmod : n % 10 ≠ 0 := mod_ne_zero_of_digitReversal_eq hne hn.2
  have hlt : n % 10 < 10 := Nat.mod_lt n (by decide)
  have hpos : 1 ≤ n % 10 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hmod)
  refine Set.mem_iUnion.2 ⟨n % 10 - 1, Set.mem_iUnion.2 ⟨?_, ⟨hn, ?_⟩⟩⟩
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · omega

theorem palindromicTrailing_finite_of_nonzero_lastDigitClasses
    (h : ∀ L, 1 ≤ L → L < 10 →
      (lastDigitClass PalindromicTrailingLargestMembers L).Finite) :
    PalindromicTrailingLargestMembers.Finite := by
  have hunion :
      (⋃ L ∈ (Finset.range 9 : Set ℕ),
        lastDigitClass PalindromicTrailingLargestMembers (L + 1)).Finite :=
    (Finset.range 9).finite_toSet.biUnion fun L hL =>
      h (L + 1) (Nat.succ_le_succ (Nat.zero_le L))
        (Nat.succ_lt_succ (Finset.mem_range.mp hL))
  exact hunion.subset palindromicTrailing_subset_nonzero_lastDigits

/-- Count-residue class of the surviving values of a witnessing truncation. -/
def countResidueClass (s : Set ℕ) (a b c d : ℕ) : Set ℕ :=
  { n | n ∈ s ∧ ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧
      countBlockValueLeOne bs % 10 = a ∧
      countBlockValue bs 2 % 5 = b ∧
      countBlockValue bs 3 % 5 = c ∧
      countBlockValue bs 4 % 5 = d }

theorem countResidueClass_subset (s : Set ℕ) (a b c d : ℕ) :
    countResidueClass s a b c d ⊆ s :=
  fun _ hn => hn.1

theorem subset_countResidueClass_union {s : Set ℕ} (hs : s ⊆ seq) :
    s ⊆ ⋃ a ∈ (Finset.range 10 : Set ℕ),
      ⋃ b ∈ (Finset.range 5 : Set ℕ),
        ⋃ c ∈ (Finset.range 5 : Set ℕ),
          ⋃ d ∈ (Finset.range 5 : Set ℕ),
            countResidueClass s a b c d := by
  intro n hn
  obtain ⟨bs, hT, hS⟩ := hs hn
  refine Set.mem_iUnion.2 ⟨countBlockValueLeOne bs % 10, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  · refine Set.mem_iUnion.2 ⟨countBlockValue bs 2 % 5, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    · refine Set.mem_iUnion.2 ⟨countBlockValue bs 3 % 5, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
      · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
      · refine Set.mem_iUnion.2 ⟨countBlockValue bs 4 % 5, Set.mem_iUnion.2 ⟨?_, ?_⟩⟩
        · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
        · exact ⟨hn, bs, hT, hS, rfl, rfl, rfl, rfl⟩

/-- If every count-residue class of a set of members is finite, then the set is finite. -/
theorem finite_of_countResidueClasses {s : Set ℕ} (hs : s ⊆ seq)
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass s a b c d).Finite) :
    s.Finite := by
  have hunion :
      (⋃ a ∈ (Finset.range 10 : Set ℕ),
        ⋃ b ∈ (Finset.range 5 : Set ℕ),
          ⋃ c ∈ (Finset.range 5 : Set ℕ),
            ⋃ d ∈ (Finset.range 5 : Set ℕ),
              countResidueClass s a b c d).Finite := by
    refine (Finset.range 10).finite_toSet.biUnion fun a ha => ?_
    refine (Finset.range 5).finite_toSet.biUnion fun b hb => ?_
    refine (Finset.range 5).finite_toSet.biUnion fun c hc => ?_
    refine (Finset.range 5).finite_toSet.biUnion fun d hd => ?_
    exact h a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb)
      c (Finset.mem_range.mp hc) d (Finset.mem_range.mp hd)
  exact hunion.subset (subset_countResidueClass_union hs)

theorem countResidue_matches_last_digit {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
      countBlockValue bs 3 * 6 + countBlockValue bs 4 * 24) % 10 = n % 10 :=
  (member_mod_ten_eq_counts hS).symm

theorem seq_finite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass seq a b c d).Finite) :
    FiniteSequence :=
  finite_of_countResidueClasses (fun _ hn => hn) h

theorem leadingLargestFinite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass LeadingLargestMembers a b c d).Finite) :
    LeadingLargestFinite :=
  finite_of_countResidueClasses leadingLargestMembers_subset_seq h

theorem trailingLargestFinite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass TrailingLargestMembers a b c d).Finite) :
    TrailingLargestFinite :=
  finite_of_countResidueClasses trailingLargestMembers_subset_seq h

theorem palindromicMembersFinite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass PalindromicMembers a b c d).Finite) :
    PalindromicMembersFinite :=
  finite_of_countResidueClasses palindromicMembers_subset_seq h

theorem leadingSmallestMembers_finite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass LeadingSmallestMembers a b c d).Finite) :
    LeadingSmallestMembers.Finite :=
  finite_of_countResidueClasses leadingSmallestMembers_subset_seq h

theorem trailingSmallestMembers_finite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass TrailingSmallestMembers a b c d).Finite) :
    TrailingSmallestMembers.Finite :=
  finite_of_countResidueClasses trailingSmallestMembers_subset_seq h

theorem nonPalindromicLeading_finite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass NonPalindromicLeadingLargestMembers a b c d).Finite) :
    NonPalindromicLeadingLargestMembers.Finite :=
  finite_of_countResidueClasses nonPalindromicLeading_subset_seq h

theorem nonPalindromicTrailing_finite_of_countResidueClasses
    (h : ∀ a < 10, ∀ b < 5, ∀ c < 5, ∀ d < 5,
      (countResidueClass NonPalindromicTrailingLargestMembers a b c d).Finite) :
    NonPalindromicTrailingLargestMembers.Finite :=
  finite_of_countResidueClasses nonPalindromicTrailing_subset_seq h

theorem ofDigits_div_leading (l : List ℕ) (hne : l ≠ [])
    (hlt : ∀ d ∈ l, d < 10) :
    Nat.ofDigits 10 l / 10 ^ (l.length - 1) = l.getLast hne := by
  have hsplit : l.dropLast ++ [l.getLast hne] = l :=
    List.dropLast_append_getLast hne
  have hdrop : l.dropLast.length = l.length - 1 := List.length_dropLast
  have hof :
      Nat.ofDigits 10 l =
        Nat.ofDigits 10 l.dropLast +
          10 ^ l.dropLast.length * l.getLast hne := by
    conv_lhs => rw [← hsplit]
    rw [Nat.ofDigits_append]
    simp [Nat.ofDigits]
  have hbound : Nat.ofDigits 10 l.dropLast < 10 ^ l.dropLast.length :=
    Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) (by
      intro d hd
      exact hlt d (List.dropLast_subset _ hd))
  have hpospow : 0 < 10 ^ (l.length - 1) := Nat.pow_pos (by decide)
  rw [hof, ← hdrop, Nat.add_mul_div_left _ _ (by rw [hdrop]; exact hpospow),
    Nat.div_eq_of_lt hbound, Nat.zero_add]

theorem firstDigit_eq_decimalHead {n : ℕ} (hn : n ≠ 0)
    (hdigits : decimalDigits n ≠ []) :
    firstDigit n = (decimalDigits n).head hdigits := by
  simp [firstDigit, hn]
  have hdigitsNat : Nat.digits 10 n ≠ [] := by
    simpa [decimalDigits] using hdigits
  have hhead : (decimalDigits n).head hdigits =
      (Nat.digits 10 n).getLast hdigitsNat := by
    simp [decimalDigits, List.head_reverse]
  rw [hhead]
  have hlen : (Nat.digits 10 n).length = digitLength n := by
    simp [digitLength, decimalDigits]
  have hquot := ofDigits_div_leading (Nat.digits 10 n) hdigitsNat
    (fun d hd => Nat.digits_lt_base (by decide : 1 < 10) hd)
  have hof : Nat.ofDigits 10 (Nat.digits 10 n) = n := Nat.ofDigits_digits 10 n
  calc
    n / 10 ^ (digitLength n - 1)
        = Nat.ofDigits 10 (Nat.digits 10 n) /
            10 ^ (digitLength n - 1) := by rw [hof]
    _ = Nat.ofDigits 10 (Nat.digits 10 n) /
            10 ^ ((Nat.digits 10 n).length - 1) := by rw [hlen]
    _ = (Nat.digits 10 n).getLast hdigitsNat := hquot

/-- For a palindrome, the first digit equals the last digit. -/
theorem palindromic_firstDigit_eq_lastDigit {n : ℕ}
    (hn : n ∈ PalindromicMembers) :
    firstDigit n = n % 10 := by
  have hne : n ≠ 0 := palindromicMember_ne_zero hn
  have hdigits : decimalDigits n ≠ [] := by
    intro hnil
    have : digitLength n = 0 := by simp [digitLength, hnil]
    have hpos := digitLength_pos_of_ne_zero hne
    omega
  have hfirst := palindrome_first_eq_last hne hn.2 hdigits
  have hlast := last_digit_eq_mod10 hne hdigits
  rw [firstDigit_eq_decimalHead hne hdigits, hfirst, hlast]

theorem palindromic_firstDigitClass_eq_lastDigitClass (L : ℕ) :
    firstDigitClass PalindromicMembers L =
      lastDigitClass PalindromicMembers L := by
  ext n
  constructor
  · intro hn
    exact ⟨hn.1, by rw [← palindromic_firstDigit_eq_lastDigit hn.1, hn.2]⟩
  · intro hn
    exact ⟨hn.1, by rw [palindromic_firstDigit_eq_lastDigit hn.1, hn.2]⟩

end A182478
