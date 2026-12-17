import Project.Workspace.LeadingLargest.Remainder

/-!
# Pivot classes of A182478 members

A witnessing truncation has a block of maximal factorial. That block is leading,
trailing, or interior. The equal-length leading-largest members are finite. The
remaining candidates for an infinite construction are named here.
-/

namespace A182478

theorem exists_max_blockFactorial {bs : List (List ℕ)} (hne : bs ≠ []) :
    ∃ i : Fin bs.length, ∀ j : Fin bs.length,
      blockFactorial bs[j] ≤ blockFactorial bs[i] := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b rest ih =>
    cases rest with
    | nil =>
      refine ⟨⟨0, by simp⟩, ?_⟩
      intro j
      have hj : j.val = 0 := by
        have hlt : j.val < 1 := Nat.lt_of_lt_of_eq j.isLt rfl
        exact Nat.le_zero.mp (Nat.le_of_lt_succ hlt)
      have : j = ⟨0, by simp⟩ := Fin.ext hj
      simp [this]
    | cons c cs =>
      have hrest : c :: cs ≠ [] := by simp
      obtain ⟨i, hi⟩ := ih hrest
      by_cases hle : blockFactorial (c :: cs)[i] ≤ blockFactorial b
      · refine ⟨⟨0, by simp⟩, ?_⟩
        intro j
        cases j using Fin.cases with
        | zero => simp
        | succ j =>
          have := hi j
          exact le_trans this hle
      · refine ⟨i.succ, ?_⟩
        intro j
        cases j using Fin.cases with
        | zero =>
          have hlt : blockFactorial b < blockFactorial (c :: cs)[i] :=
            Nat.lt_of_not_ge hle
          simpa using Nat.le_of_lt hlt
        | succ j =>
          simpa using hi j

theorem leadingIsLargest_of_head_max {b : List ℕ} {rest : List (List ℕ)}
    (hmax : ∀ c ∈ b :: rest, blockFactorial c ≤ blockFactorial b) :
    LeadingIsLargest (b :: rest) := by
  intro c hc
  exact hmax c (by simp [hc])

theorem trailingIsLargest_of_last_max {bs : List (List ℕ)} (hne : bs ≠ [])
    (hmax : ∀ c ∈ bs, blockFactorial c ≤ blockFactorial (bs.getLast hne)) :
    TrailingIsLargest bs := by
  unfold TrailingIsLargest
  cases hbs : bs.reverse with
  | nil =>
    have : bs = [] := by
      simpa using congrArg List.reverse hbs
    exact (hne this).elim
  | cons last restRev =>
    intro c hc
    have hlast : last = bs.getLast hne := by
      have hhead : bs.reverse.head (by simp [hbs]) = last := by simp [hbs]
      have := List.getLast_eq_head_reverse hne
      exact hhead.symm.trans this.symm
    have hcmem : c ∈ bs := by
      have : c ∈ bs.reverse := by simp [hbs, hc]
      simpa using this
    have := hmax c hcmem
    simpa [hlast] using this

theorem head_max_of_index_zero {bs : List (List ℕ)} {i : Fin bs.length}
    (hi0 : i.val = 0)
    (hmax : ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i])
    (hne : bs ≠ []) :
    ∀ c ∈ bs, blockFactorial c ≤ blockFactorial (bs.head hne) := by
  intro c hc
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hle := hmax j
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  have hiEq : i = ⟨0, hpos⟩ := Fin.ext hi0
  have hhead : bs.get i = bs.head hne := by
    have : bs.get i = bs.get ⟨0, hpos⟩ := congrArg bs.get hiEq
    simpa [List.head_eq_getElem_zero hne, List.get_eq_getElem] using this
  have hcj : bs.get j = c := hj
  have hle' : blockFactorial (bs.get j) ≤ blockFactorial (bs.get i) := by
    change blockFactorial bs[j.1] ≤ blockFactorial bs[i.1] at hle
    simpa [List.get_eq_getElem] using hle
  rw [hcj, hhead] at hle'
  exact hle'

theorem last_max_of_index_last {bs : List (List ℕ)} {i : Fin bs.length}
    (hilast : i.val + 1 = bs.length)
    (hmax : ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i])
    (hne : bs ≠ []) :
    ∀ c ∈ bs, blockFactorial c ≤ blockFactorial (bs.getLast hne) := by
  intro c hc
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hle := hmax j
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  have hidx : i.val = bs.length - 1 := by omega
  have hiEq : i = ⟨bs.length - 1, Nat.sub_lt hpos (by decide)⟩ := Fin.ext hidx
  have hlast : bs.get i = bs.getLast hne := by
    have : bs.get i = bs.get ⟨bs.length - 1, Nat.sub_lt hpos (by decide)⟩ :=
      congrArg bs.get hiEq
    simpa [List.getLast_eq_getElem hne, List.get_eq_getElem] using this
  have hcj : bs.get j = c := hj
  have hle' : blockFactorial (bs.get j) ≤ blockFactorial (bs.get i) := by
    change blockFactorial bs[j.1] ≤ blockFactorial bs[i.1] at hle
    simpa [List.get_eq_getElem] using hle
  rw [hcj, hlast] at hle'
  exact hle'

/-- A member with no leading-largest witness and no trailing-largest witness has a
middle-pivot witness. -/
theorem remainingAreMiddlePivot : RemainingAreMiddlePivot := by
  intro n hn hlead htrail
  obtain ⟨bs, hT, hS⟩ := hn
  have hne : bs ≠ [] := hT.1
  obtain ⟨i, hmax⟩ := exists_max_blockFactorial hne
  by_cases hi0 : i.val = 0
  · have hhead := head_max_of_index_zero hi0 hmax hne
    cases bs with
    | nil => exact (hne rfl).elim
    | cons b rest =>
      have hL : LeadingIsLargest (b :: rest) := by
        apply leadingIsLargest_of_head_max
        intro c hc
        have := hhead c hc
        simpa using this
      exact (hlead ⟨b :: rest, hT, hS, hL⟩).elim
  · by_cases hilast : i.val + 1 = bs.length
    · have hlast := last_max_of_index_last hilast hmax hne
      have hTr : TrailingIsLargest bs := trailingIsLargest_of_last_max hne hlast
      exact (htrail ⟨bs, hT, hS, hTr⟩).elim
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hlt : i.val + 1 < bs.length := by
        have := i.isLt
        omega
      exact ⟨bs, hT, hS, ⟨i, hpos, hlt, hmax⟩⟩

theorem infinite_diff_of_finite {s t : Set ℕ} (hs : s.Infinite) (ht : t.Finite) :
    (s \ t).Infinite := by
  intro hfin
  have hsub : s ⊆ (s \ t) ∪ t := by
    intro x hx
    by_cases hxt : x ∈ t
    · exact Or.inr hxt
    · exact Or.inl ⟨hx, hxt⟩
  exact hs (Set.Finite.subset (hfin.union ht) hsub)

/-- If the sequence is infinite, one of the edge classes is infinite, or the members
outside both edge classes are infinite. -/
theorem infinite_class_of_infinite_seq (h : seq.Infinite) :
    LeadingLargestMembers.Infinite ∨ TrailingLargestMembers.Infinite ∨
      (seq \ (LeadingLargestMembers ∪ TrailingLargestMembers)).Infinite := by
  by_cases hL : LeadingLargestMembers.Finite
  · by_cases hT : TrailingLargestMembers.Finite
    · right
      right
      have hunion : (LeadingLargestMembers ∪ TrailingLargestMembers).Finite :=
        hL.union hT
      exact infinite_diff_of_finite h hunion
    · exact Or.inr (Or.inl hT)
  · exact Or.inl hL

theorem remaining_infinite_subset_middlePivot
    {n : ℕ}
    (hn : n ∈ seq \ (LeadingLargestMembers ∪ TrailingLargestMembers)) :
    n ∈ MiddlePivotMembers := by
  have hmem : n ∈ seq := hn.1
  have hnot : n ∉ LeadingLargestMembers ∪ TrailingLargestMembers := hn.2
  have hlead : n ∉ LeadingLargestMembers := fun h => hnot (Or.inl h)
  have htrail : n ∉ TrailingLargestMembers := fun h => hnot (Or.inr h)
  exact remainingAreMiddlePivot n hmem hlead htrail

/-- Leading-largest members whose number has the same digit length as the leading block. -/
def EqualLengthLeadingLargestMembers : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsLargest (b :: rest) ∧
      digitLength n = digitLength (blockValue b) }

theorem equalLengthLeadingLargestMembers_finite :
    EqualLengthLeadingLargestMembers.Finite := by
  have hsub :
      EqualLengthLeadingLargestMembers ⊆
        LeadingLargestWithValue 1 ∪ LeadingLargestWithValue 2 := by
    intro n hn
    obtain ⟨b, rest, hT, hS, hL, heq⟩ := hn
    have hmem : n ∈ LeadingLargestWithValue (blockValue b) :=
      ⟨b, rest, hT, hS, hL, rfl⟩
    have hn0 : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
    have hne0 : blockValue b ≠ 0 := leading_value_ne_zero hT hn0
    have hle : blockValue b ≤ 2 :=
      leading_value_le_two_of_single_block hT hS hn0 rfl heq
    have hcases : blockValue b = 1 ∨ blockValue b = 2 := by omega
    rcases hcases with h1 | h2
    · exact Or.inl (by simpa [h1] using hmem)
    · exact Or.inr (by simpa [h2] using hmem)
  exact Set.Finite.subset
    ((leadingLargestWithValue_finite 1).union (leadingLargestWithValue_finite 2)) hsub

/-- Leading-largest members whose number is longer than the leading block. -/
def LongerLeadingLargestMembers : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsLargest (b :: rest) ∧
      digitLength (blockValue b) < digitLength n }

/-- Longer leading-largest members whose remainder is below the trailing place value. -/
def SmallRemainderLeadingLargestMembers : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsLargest (b :: rest) ∧
      digitLength (blockValue b) < digitLength n ∧
      remainderSum (b :: rest) (blockValue b) <
        leadingPlace n (blockValue b) }

/-- Longer leading-largest members whose remainder reaches the trailing place value. -/
def LargeRemainderLeadingLargestMembers : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsLargest (b :: rest) ∧
      digitLength (blockValue b) < digitLength n ∧
      leadingPlace n (blockValue b) ≤
        remainderSum (b :: rest) (blockValue b) }

/-- Large-remainder leading-largest members whose leading value is at least `8`. -/
def LargeRemainderMiddleBandMembers : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsLargest (b :: rest) ∧
      8 ≤ blockValue b ∧
      digitLength (blockValue b) < digitLength n ∧
      leadingPlace n (blockValue b) ≤
        remainderSum (b :: rest) (blockValue b) }

theorem leadingLargestMembers_subset_equal_or_longer :
    LeadingLargestMembers ⊆
      EqualLengthLeadingLargestMembers ∪ LongerLeadingLargestMembers := by
  intro n hn
  obtain ⟨bs, hT, hS, hL⟩ := hn
  cases bs with
  | nil => exact (hT.1 rfl).elim
  | cons b rest =>
    have hmem : n ∈ LeadingLargestWithValue (blockValue b) :=
      ⟨b, rest, hT, hS, hL, rfl⟩
    have hn0 : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
    have hle := digitLength_leading_le hT hn0 rfl
    by_cases heq : digitLength n = digitLength (blockValue b)
    · exact Or.inl ⟨b, rest, hT, hS, hL, heq⟩
    · have hlt : digitLength (blockValue b) < digitLength n :=
        lt_of_le_of_ne hle (Ne.symm heq)
      exact Or.inr ⟨b, rest, hT, hS, hL, hlt⟩

theorem longerLeadingLargestMembers_infinite_of_leading
    (h : LeadingLargestMembers.Infinite) : LongerLeadingLargestMembers.Infinite := by
  intro hfin
  have hunion :
      (EqualLengthLeadingLargestMembers ∪ LongerLeadingLargestMembers).Finite :=
    equalLengthLeadingLargestMembers_finite.union hfin
  exact h (Set.Finite.subset hunion leadingLargestMembers_subset_equal_or_longer)

theorem longer_subset_small_or_large :
    LongerLeadingLargestMembers ⊆
      SmallRemainderLeadingLargestMembers ∪ LargeRemainderLeadingLargestMembers := by
  intro n hn
  obtain ⟨b, rest, hT, hS, hL, hlt⟩ := hn
  by_cases hsmall :
      remainderSum (b :: rest) (blockValue b) < leadingPlace n (blockValue b)
  · exact Or.inl ⟨b, rest, hT, hS, hL, hlt, hsmall⟩
  · exact Or.inr ⟨b, rest, hT, hS, hL, hlt, Nat.le_of_not_gt hsmall⟩

/-- The classes that could still support an infinite construction. -/
def InfiniteConstructionCandidates : Set ℕ :=
  LongerLeadingLargestMembers ∪
    (TrailingLargestMembers \ LeadingLargestMembers) ∪
    (MiddlePivotMembers \ (LeadingLargestMembers ∪ TrailingLargestMembers))

/-- One of the remaining classes is infinite. -/
def RemainingInfiniteClass : Prop :=
  LongerLeadingLargestMembers.Infinite ∨
    (TrailingLargestMembers \ LeadingLargestMembers).Infinite ∨
    (MiddlePivotMembers \ (LeadingLargestMembers ∪ TrailingLargestMembers)).Infinite

theorem remainingInfiniteClass_of_infinite_seq (h : seq.Infinite) :
    RemainingInfiniteClass := by
  have hclass := infinite_class_of_infinite_seq h
  rcases hclass with hL | hT | hR
  · exact Or.inl (longerLeadingLargestMembers_infinite_of_leading hL)
  · by_cases hlead : LeadingLargestMembers.Finite
    · exact Or.inr (Or.inl (infinite_diff_of_finite hT hlead))
    · exact Or.inl (longerLeadingLargestMembers_infinite_of_leading hlead)
  · right
    right
    intro hfin
    have hsub :
        seq \ (LeadingLargestMembers ∪ TrailingLargestMembers) ⊆
          MiddlePivotMembers \ (LeadingLargestMembers ∪ TrailingLargestMembers) := by
      intro n hn
      exact ⟨remaining_infinite_subset_middlePivot hn, hn.2⟩
    exact hR (Set.Finite.subset hfin hsub)

theorem remainingInfiniteClass_subset_candidates {n : ℕ}
    (hn : n ∈ InfiniteConstructionCandidates) :
    n ∈ LongerLeadingLargestMembers ∨
      n ∈ TrailingLargestMembers \ LeadingLargestMembers ∨
      n ∈ MiddlePivotMembers \ (LeadingLargestMembers ∪ TrailingLargestMembers) := by
  rcases hn with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end A182478
