import Project.A182478.PivotClass

/-!
# Pivot trees of middle-largest witnesses

A middle-largest witness has an interior block of maximal factorial. Each
nonempty side set has its own maximal block, and the side sets of that local
pivot are the children of the tree. The tree belongs to a witness, because one
member can have more than one truncation.

A finite tree for one witness does not prove finiteness of the middle-pivot
class, because the depth can grow with the number of blocks.
-/

namespace A182478

theorem middlePivot_length_ge_three {bs : List (List ℕ)}
    (h : HasMiddlePivot bs) : 3 ≤ bs.length := by
  obtain ⟨i, hi0, hi1, _⟩ := h
  omega

theorem middlePivot_left_ne_nil {bs : List (List ℕ)} {i : Fin bs.length}
    (hi0 : 0 < i.val) : leftBlocks bs i.val ≠ [] := by
  intro hnil
  have hlen : (leftBlocks bs i.val).length = 0 := by simp [hnil]
  have : (leftBlocks bs i.val).length = i.val := by
    simp [leftBlocks, List.length_take]
  omega

theorem middlePivot_right_ne_nil {bs : List (List ℕ)} {i : Fin bs.length}
    (hi1 : i.val + 1 < bs.length) : rightBlocks bs i.val ≠ [] := by
  intro hnil
  have hlen : (rightBlocks bs i.val).length = 0 := by simp [hnil]
  have : (rightBlocks bs i.val).length = bs.length - (i.val + 1) := by
    simp [rightBlocks, List.length_drop]
  omega

theorem leftBlocks_length_lt {bs : List (List ℕ)} {i : ℕ} (hi : i < bs.length) :
    (leftBlocks bs i).length < bs.length := by
  simp [leftBlocks, List.length_take]
  exact hi

theorem rightBlocks_length_lt {bs : List (List ℕ)} {i : ℕ} (hne : bs ≠ []) :
    (rightBlocks bs i).length < bs.length := by
  have hpos : 0 < bs.length := List.length_pos_iff.mpr hne
  simp [rightBlocks, List.length_drop]
  omega

theorem leadingIsLargest_of_index_zero {bs : List (List ℕ)} {i : Fin bs.length}
    (hi0 : i.val = 0)
    (hmax : ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i])
    (hne : bs ≠ []) :
    LeadingIsLargest bs := by
  have hhead := head_max_of_index_zero hi0 hmax hne
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b rest =>
    apply leadingIsLargest_of_head_max
    intro c hc
    have := hhead c hc
    simpa using this

theorem trailingIsLargest_of_index_last {bs : List (List ℕ)} {i : Fin bs.length}
    (hilast : i.val + 1 = bs.length)
    (hmax : ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i])
    (hne : bs ≠ []) :
    TrailingIsLargest bs :=
  trailingIsLargest_of_last_max hne (last_max_of_index_last hilast hmax hne)

/-- A nonempty block list is leading-largest, trailing-largest, or middle-pivot. -/
theorem nonempty_leading_or_trailing_or_middle {bs : List (List ℕ)}
    (hne : bs ≠ []) :
    LeadingIsLargest bs ∨ TrailingIsLargest bs ∨ HasMiddlePivot bs := by
  obtain ⟨i, hmax⟩ := exists_max_blockFactorial hne
  by_cases hi0 : i.val = 0
  · exact Or.inl (leadingIsLargest_of_index_zero hi0 hmax hne)
  · by_cases hilast : i.val + 1 = bs.length
    · exact Or.inr (Or.inl (trailingIsLargest_of_index_last hilast hmax hne))
    · refine Or.inr (Or.inr ⟨i, Nat.pos_of_ne_zero hi0, ?_, hmax⟩)
      have := i.isLt
      omega

/-- A middle-pivot witness has a pivot-tree step. The left side is nonempty, so
it is leading-largest, trailing-largest, or middle-pivot. -/
theorem pivotTreeStep_of_middlePivot {bs : List (List ℕ)}
    (h : HasMiddlePivot bs) : PivotTreeStep bs := by
  obtain ⟨i, hi0, hi1, hmax⟩ := h
  have hleft := middlePivot_left_ne_nil (bs := bs) (i := i) hi0
  have hclass := nonempty_leading_or_trailing_or_middle hleft
  refine ⟨i.val, ⟨i, hi0, hi1, hmax⟩, ?_⟩
  rcases hclass with hL | hT | hM
  · exact Or.inl hL
  · exact Or.inr (Or.inl hT)
  · exact Or.inr (Or.inr (Or.inl hM))

/-- Both side sets of a middle pivot are leading-largest, trailing-largest, or
middle-pivot. The tree branches when both sides are middle-pivot. -/
theorem middlePivot_sides_classified {bs : List (List ℕ)} {i : Fin bs.length}
    (hi0 : 0 < i.val) (hi1 : i.val + 1 < bs.length) :
    (LeadingIsLargest (leftBlocks bs i.val) ∨
        TrailingIsLargest (leftBlocks bs i.val) ∨
        HasMiddlePivot (leftBlocks bs i.val)) ∧
      (LeadingIsLargest (rightBlocks bs i.val) ∨
        TrailingIsLargest (rightBlocks bs i.val) ∨
        HasMiddlePivot (rightBlocks bs i.val)) :=
  ⟨nonempty_leading_or_trailing_or_middle (middlePivot_left_ne_nil hi0),
    nonempty_leading_or_trailing_or_middle (middlePivot_right_ne_nil hi1)⟩

/-- The tree branches at a middle pivot when both side sets are themselves
middle-pivot. -/
def PivotTreeBranches (bs : List (List ℕ)) : Prop :=
  ∃ i : Fin bs.length,
    0 < i.val ∧ i.val + 1 < bs.length ∧
      (∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i]) ∧
      HasMiddlePivot (leftBlocks bs i.val) ∧
      HasMiddlePivot (rightBlocks bs i.val)

/-- A local pivot of a nonempty block list is a maximal-factorial index. -/
noncomputable def localPivotIndex (bs : List (List ℕ)) (hne : bs ≠ []) : ℕ :=
  (Classical.choose (exists_max_blockFactorial hne)).val

theorem localPivotIndex_lt (bs : List (List ℕ)) (hne : bs ≠ []) :
    localPivotIndex bs hne < bs.length :=
  (Classical.choose (exists_max_blockFactorial hne)).isLt

theorem localPivotIndex_max (bs : List (List ℕ)) (hne : bs ≠ []) :
    ∀ j : Fin bs.length,
      blockFactorial bs[j] ≤
        blockFactorial bs[Classical.choose (exists_max_blockFactorial hne)] :=
  Classical.choose_spec (exists_max_blockFactorial hne)

/-- The left child of a local pivot. -/
noncomputable def leftChild (bs : List (List ℕ)) (hne : bs ≠ []) : List (List ℕ) :=
  leftBlocks bs (localPivotIndex bs hne)

/-- The right child of a local pivot. -/
noncomputable def rightChild (bs : List (List ℕ)) (hne : bs ≠ []) : List (List ℕ) :=
  rightBlocks bs (localPivotIndex bs hne)

theorem leftChild_length_lt (bs : List (List ℕ)) (hne : bs ≠ []) :
    (leftChild bs hne).length < bs.length :=
  leftBlocks_length_lt (localPivotIndex_lt bs hne)

theorem rightChild_length_lt (bs : List (List ℕ)) (hne : bs ≠ []) :
    (rightChild bs hne).length < bs.length :=
  rightBlocks_length_lt hne

/-- Pivot-tree depth of a block list. A list with no interior maximum has depth
`0`. A middle-pivot list has depth one more than the larger depth of its two
sides. -/
noncomputable def pivotTreeDepth (bs : List (List ℕ)) : ℕ := by
  classical
  exact
    if h : HasMiddlePivot bs then
      let i := Classical.choose h
      1 + max (pivotTreeDepth (leftBlocks bs i.val))
        (pivotTreeDepth (rightBlocks bs i.val))
    else
      0
termination_by bs.length
decreasing_by
  · simp [leftBlocks, List.length_take]
  · have hpos : 0 < bs.length := by
      have := middlePivot_length_ge_three h
      omega
    simp [rightBlocks, List.length_drop]
    omega

theorem pivotTreeDepth_eq_zero_of_not_middle {bs : List (List ℕ)}
    (h : ¬ HasMiddlePivot bs) : pivotTreeDepth bs = 0 := by
  classical
  rw [pivotTreeDepth]
  simp [h]

theorem pivotTreeDepth_eq_of_middle {bs : List (List ℕ)}
    (h : HasMiddlePivot bs) :
    pivotTreeDepth bs =
      1 + max (pivotTreeDepth (leftBlocks bs (Classical.choose h).val))
        (pivotTreeDepth (rightBlocks bs (Classical.choose h).val)) := by
  classical
  rw [pivotTreeDepth]
  simp [h]

theorem leftBlocks_length_le_sub_two {bs : List (List ℕ)} {i : Fin bs.length}
    (hi1 : i.val + 1 < bs.length) :
    (leftBlocks bs i.val).length ≤ bs.length - 2 := by
  have hlen : (leftBlocks bs i.val).length = i.val := by
    simp [leftBlocks, List.length_take]
  omega

theorem rightBlocks_length_le_sub_two {bs : List (List ℕ)} {i : Fin bs.length}
    (hi0 : 0 < i.val) :
    (rightBlocks bs i.val).length ≤ bs.length - 2 := by
  have hlen : (rightBlocks bs i.val).length = bs.length - (i.val + 1) := by
    simp [rightBlocks, List.length_drop]
  have := i.isLt
  omega

theorem pivotTreeDepth_le_length (bs : List (List ℕ)) :
    pivotTreeDepth bs ≤ bs.length := by
  classical
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | h n ih =>
    by_cases hm : HasMiddlePivot bs
    · have hi := Classical.choose_spec hm
      have hleft :
          pivotTreeDepth (leftBlocks bs (Classical.choose hm).val) ≤
            (leftBlocks bs (Classical.choose hm).val).length := by
        apply ih (leftBlocks bs (Classical.choose hm).val).length
        · have := leftBlocks_length_lt (bs := bs) (i := (Classical.choose hm).val)
            (Classical.choose hm).isLt
          omega
        · rfl
      have hright :
          pivotTreeDepth (rightBlocks bs (Classical.choose hm).val) ≤
            (rightBlocks bs (Classical.choose hm).val).length := by
        apply ih (rightBlocks bs (Classical.choose hm).val).length
        · have hne : bs ≠ [] := by
            intro hz
            have := middlePivot_length_ge_three hm
            simp [hz] at this
          have := rightBlocks_length_lt (bs := bs) (i := (Classical.choose hm).val) hne
          omega
        · rfl
      have hleftLen := leftBlocks_length_le_sub_two (bs := bs)
        (i := Classical.choose hm) hi.2.1
      have hrightLen := rightBlocks_length_le_sub_two (bs := bs)
        (i := Classical.choose hm) hi.1
      have hmax :
          max (pivotTreeDepth (leftBlocks bs (Classical.choose hm).val))
            (pivotTreeDepth (rightBlocks bs (Classical.choose hm).val)) ≤
            bs.length - 2 := by
        apply max_le
        · exact le_trans hleft hleftLen
        · exact le_trans hright hrightLen
      have hge : 2 ≤ bs.length := by
        have := middlePivot_length_ge_three hm
        omega
      rw [pivotTreeDepth_eq_of_middle hm]
      omega
    · rw [pivotTreeDepth_eq_zero_of_not_middle hm]
      exact Nat.zero_le _

/-- A bound on the pivot-tree depth of every middle-pivot witness. This remains
open: the depth of one witness is at most its block count, and the block count
is not bounded here. -/
def PivotTreeDepthBounded : Prop :=
  ∃ D : ℕ, ∀ bs, HasMiddlePivot bs → pivotTreeDepth bs ≤ D

/-- Number of branching nodes in the pivot tree of a block list. A node branches
when both of its side sets are middle-pivot. -/
noncomputable def pivotTreeBranchCount (bs : List (List ℕ)) : ℕ := by
  classical
  exact
    if h : HasMiddlePivot bs then
      let i := Classical.choose h
      let sides :=
        pivotTreeBranchCount (leftBlocks bs i.val) +
          pivotTreeBranchCount (rightBlocks bs i.val)
      if HasMiddlePivot (leftBlocks bs i.val) ∧
          HasMiddlePivot (rightBlocks bs i.val) then
        sides + 1
      else
        sides
    else
      0
termination_by bs.length
decreasing_by
  all_goals
    first
    | exact leftBlocks_length_lt (Classical.choose h).isLt
    | exact rightBlocks_length_lt (by
        intro hz
        have := middlePivot_length_ge_three h
        simp [hz] at this)

/-- A bound on the number of branching nodes in every middle-pivot pivot tree.
This remains open. -/
def PivotTreeBranchingBounded : Prop :=
  ∃ B : ℕ, ∀ bs, HasMiddlePivot bs → pivotTreeBranchCount bs ≤ B

theorem foldl_max_ge_init : ∀ (xs : List ℕ) (a : ℕ), a ≤ xs.foldl max a
  | [], _ => le_rfl
  | y :: ys, a =>
    le_trans (le_max_left a y) (foldl_max_ge_init ys (max a y))

theorem foldl_max_ge_of_mem : ∀ (xs : List ℕ) (a x : ℕ), x ∈ xs → x ≤ xs.foldl max a
  | [], _, _, hx => by simp at hx
  | y :: ys, a, x, hx => by
    have hx' : x = y ∨ x ∈ ys := by simpa using hx
    cases hx' with
    | inl heq =>
      subst heq
      exact le_trans (le_max_right a x) (foldl_max_ge_init ys (max a x))
    | inr hmem =>
      exact foldl_max_ge_of_mem ys (max a y) x hmem

theorem foldl_max_le_of_le : ∀ (xs : List ℕ) (a m : ℕ),
    a ≤ m → (∀ x ∈ xs, x ≤ m) → xs.foldl max a ≤ m
  | [], _, _, ha, _ => ha
  | y :: ys, a, m, ha, hle =>
    foldl_max_le_of_le ys (max a y) m
      (max_le ha (hle y (by simp)))
      (fun x hx => hle x (by simp [hx]))

theorem blockFactorial_le_largestFactorial {bs : List (List ℕ)} {k : ℕ}
    (hk : k < bs.length) :
    blockFactorial bs[k] ≤ largestFactorial bs := by
  unfold largestFactorial
  exact foldl_max_ge_of_mem _ _ _
    (List.mem_map.mpr ⟨bs[k], List.getElem_mem hk, rfl⟩)

theorem largestFactorial_le_of_max {bs : List (List ℕ)} {i : Fin bs.length}
    (hmax : ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i]) :
    largestFactorial bs ≤ blockFactorial bs[i] := by
  unfold largestFactorial
  apply foldl_max_le_of_le
  · exact Nat.zero_le _
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hb
    have := hmax ⟨k, hk⟩
    simpa [hget] using this

theorem isPivotIndex_of_max {bs : List (List ℕ)} {i : Fin bs.length}
    (hmax : ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i]) :
    IsPivotIndex bs i.val := by
  refine ⟨i.isLt, le_antisymm (blockFactorial_le_largestFactorial i.isLt)
    (largestFactorial_le_of_max hmax)⟩

/-- A next-highest factorial index exists among the blocks other than a maximal
index, whenever the list has at least two blocks. -/
theorem exists_nextHighestPivot {bs : List (List ℕ)} (hlen : 2 ≤ bs.length) :
    ∃ i j : ℕ, NextHighestPivot bs i j := by
  have hne : bs ≠ [] := by
    intro hz
    simp [hz] at hlen
  obtain ⟨i, hmax⟩ := exists_max_blockFactorial hne
  classical
  let s : Finset (Fin bs.length) := Finset.univ.filter (fun k => k ≠ i)
  have hs : s.Nonempty := by
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      simp [s]
      intro heq
      have : (1 : ℕ) = i.val := congrArg Fin.val heq
      omega
    · refine ⟨⟨0, by
        have : 0 < bs.length := by omega
        exact this⟩, ?_⟩
      simp [s]
      intro heq
      exact hi0 (congrArg Fin.val heq).symm
  obtain ⟨j, hjmem, hjmax⟩ := s.exists_max_image (fun k => blockFactorial bs[k]) hs
  have hjne : j ≠ i := by
    simpa [s] using hjmem
  refine ⟨i.val, j.val, isPivotIndex_of_max hmax, ?_, j.isLt, ?_⟩
  · intro heq
    exact hjne (Fin.ext heq.symm)
  · intro k hk hki
    have hkmem : (⟨k, hk⟩ : Fin bs.length) ∈ s := by
      simp [s]
      intro heq
      exact hki (congrArg Fin.val heq)
    simpa using hjmax ⟨k, hk⟩ hkmem

/-- A next-highest pivot is a second pivot. -/
theorem hasSecondPivot_of_nextHighestPivot {bs : List (List ℕ)} {i j : ℕ}
    (h : NextHighestPivot bs i j) : HasSecondPivot bs := by
  obtain ⟨hpivot, hne, hj, hnext⟩ := h
  refine ⟨i, j, hne, hpivot, hj, hnext, blockFactorial_le_largestFactorial hj⟩

theorem nextHighestPivot_imp_hasSecondPivot {bs : List (List ℕ)} :
    (∃ i j : ℕ, NextHighestPivot bs i j) → HasSecondPivot bs := by
  intro h
  obtain ⟨i, j, hij⟩ := h
  exact hasSecondPivot_of_nextHighestPivot hij

/-- A list with at least two blocks has a second pivot. -/
theorem hasSecondPivot_of_two_le_length {bs : List (List ℕ)}
    (hlen : 2 ≤ bs.length) : HasSecondPivot bs :=
  nextHighestPivot_imp_hasSecondPivot (exists_nextHighestPivot hlen)

theorem hasSecondPivot_of_middlePivot {bs : List (List ℕ)}
    (h : HasMiddlePivot bs) : HasSecondPivot bs :=
  hasSecondPivot_of_two_le_length (by
    have := middlePivot_length_ge_three h
    omega)

theorem getElem_eq_of_val_eq {bs : List (List ℕ)} {i : Fin bs.length} {k : ℕ}
    (hk : k < bs.length) (hi : i.val = k) : bs[i.val] = bs[k] := by
  simp [hi]

theorem factorial_le_of_all {bs : List (List ℕ)} {i : ℕ}
    (hi : i < bs.length)
    (h : (List.range bs.length).all (fun k =>
      decide (blockFactorial (bs.getD k []) ≤ blockFactorial (bs.getD i []))) = true) :
    ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i] := by
  intro j
  have hj : j.val ∈ List.range bs.length := List.mem_range.mpr j.isLt
  have hdec := of_decide_eq_true ((List.all_eq_true.mp h) j.val hj)
  have hjget : bs.getD j.val [] = bs[j.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt]
    rfl
  have higet : bs.getD i [] = bs[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  rw [hjget, higet] at hdec
  exact hdec

/-! ### Known middle-largest examples -/

def exampleBlocks40585 : List (List ℕ) :=
  [[4], [0], [5], [8], [5]]

theorem hasMiddlePivot_40585 : HasMiddlePivot exampleBlocks40585 := by
  refine ⟨⟨3, by decide⟩, by decide, by decide, ?_⟩
  exact factorial_le_of_all (by decide) (by decide)

theorem leftBlocks_40585 :
    leftBlocks exampleBlocks40585 3 = [[4], [0], [5]] := by
  decide

theorem rightBlocks_40585 :
    rightBlocks exampleBlocks40585 3 = [[5]] := by
  decide

theorem trailingIsLargest_left_40585 :
    TrailingIsLargest (leftBlocks exampleBlocks40585 3) := by
  rw [leftBlocks_40585]
  intro c hc
  simp at hc
  rcases hc with rfl | rfl <;> decide

theorem leadingIsLargest_right_40585 :
    LeadingIsLargest (rightBlocks exampleBlocks40585 3) := by
  rw [rightBlocks_40585]
  intro c hc
  simp at hc

theorem not_middlePivot_left_40585 :
    ¬ HasMiddlePivot (leftBlocks exampleBlocks40585 3) := by
  rw [leftBlocks_40585]
  intro h
  obtain ⟨i, hi0, hi1, hmax⟩ := h
  have hi : i.val = 1 := by
    have hlt : i.val < ([[4], [0], [5]] : List (List ℕ)).length := i.isLt
    have hlen : ([[4], [0], [5]] : List (List ℕ)).length = 3 := rfl
    omega
  have hle := hmax ⟨2, by decide⟩
  have hblock : ([[4], [0], [5]] : List (List ℕ))[i.val] = [0] := by
    simp [hi]
  have hle' : blockFactorial [5] ≤ blockFactorial [0] := by
    simpa [hblock] using hle
  exact (by decide : ¬ blockFactorial [5] ≤ blockFactorial [0]) hle'

theorem not_middlePivot_right_40585 :
    ¬ HasMiddlePivot (rightBlocks exampleBlocks40585 3) := by
  rw [rightBlocks_40585]
  intro h
  have := middlePivot_length_ge_three h
  simp at this

theorem unique_max_index_40585 {i : Fin exampleBlocks40585.length}
    (hmax : ∀ j : Fin exampleBlocks40585.length,
      blockFactorial exampleBlocks40585[j] ≤ blockFactorial exampleBlocks40585[i]) :
    i.val = 3 := by
  have hle := hmax ⟨3, by decide⟩
  have hlt : i.val < 5 := by simpa [exampleBlocks40585] using i.isLt
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hblock : exampleBlocks40585.getD i.val [] = [4] := by
      rw [h0]
      decide
    have h8 : exampleBlocks40585.getD 3 [] = [8] := by decide
    have hiGet : exampleBlocks40585.getD i.val [] = exampleBlocks40585[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
      rfl
    have h3Get : exampleBlocks40585.getD 3 [] = exampleBlocks40585[3] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide)]
      rfl
    have : blockFactorial [8] ≤ blockFactorial [4] := by
      rw [← h8, h3Get, ← hblock, hiGet]
      exact hle
    exact ((by decide : ¬ blockFactorial [8] ≤ blockFactorial [4]) this).elim
  · have hblock : exampleBlocks40585.getD i.val [] = [0] := by
      rw [h1]
      decide
    have h8 : exampleBlocks40585.getD 3 [] = [8] := by decide
    have hiGet : exampleBlocks40585.getD i.val [] = exampleBlocks40585[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
      rfl
    have h3Get : exampleBlocks40585.getD 3 [] = exampleBlocks40585[3] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide)]
      rfl
    have : blockFactorial [8] ≤ blockFactorial [0] := by
      rw [← h8, h3Get, ← hblock, hiGet]
      exact hle
    exact ((by decide : ¬ blockFactorial [8] ≤ blockFactorial [0]) this).elim
  · have hblock : exampleBlocks40585.getD i.val [] = [5] := by
      rw [h2]
      decide
    have h8 : exampleBlocks40585.getD 3 [] = [8] := by decide
    have hiGet : exampleBlocks40585.getD i.val [] = exampleBlocks40585[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
      rfl
    have h3Get : exampleBlocks40585.getD 3 [] = exampleBlocks40585[3] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide)]
      rfl
    have : blockFactorial [8] ≤ blockFactorial [5] := by
      rw [← h8, h3Get, ← hblock, hiGet]
      exact hle
    exact ((by decide : ¬ blockFactorial [8] ≤ blockFactorial [5]) this).elim
  · exact h3
  · have hblock : exampleBlocks40585.getD i.val [] = [5] := by
      rw [h4]
      decide
    have h8 : exampleBlocks40585.getD 3 [] = [8] := by decide
    have hiGet : exampleBlocks40585.getD i.val [] = exampleBlocks40585[i.val] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
      rfl
    have h3Get : exampleBlocks40585.getD 3 [] = exampleBlocks40585[3] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by decide)]
      rfl
    have : blockFactorial [8] ≤ blockFactorial [5] := by
      rw [← h8, h3Get, ← hblock, hiGet]
      exact hle
    exact ((by decide : ¬ blockFactorial [8] ≤ blockFactorial [5]) this).elim

/-- The pivot tree of `40585` does not branch at the root: the left side is
trailing-largest, and the right side is a single block. -/
theorem not_pivotTreeBranches_40585 : ¬ PivotTreeBranches exampleBlocks40585 := by
  intro h
  obtain ⟨i, _hi0, _hi1, hmax, hL, hR⟩ := h
  have hi : i.val = 3 := unique_max_index_40585 hmax
  have hL' : HasMiddlePivot (leftBlocks exampleBlocks40585 3) := by
    simpa [hi] using hL
  exact not_middlePivot_left_40585 hL'

theorem pivotTreeStep_40585 : PivotTreeStep exampleBlocks40585 :=
  pivotTreeStep_of_middlePivot hasMiddlePivot_40585

theorem hasSecondPivot_40585 : HasSecondPivot exampleBlocks40585 :=
  hasSecondPivot_of_middlePivot hasMiddlePivot_40585

theorem hasMiddlePivot_A5 : HasMiddlePivot exampleBlocksA5 := by
  refine ⟨⟨6, by decide⟩, by decide, by decide, ?_⟩
  exact factorial_le_of_all (by decide) (by decide)

theorem centeredPivot_A5 : CenteredPivot exampleBlocksA5 := by
  refine ⟨6, hasMiddlePivot_A5, by decide, by decide⟩

theorem leftBlocks_A5 :
    leftBlocks exampleBlocksA5 6 =
      [[6], [4], [0, 2], [3], [7], [4]] := by
  decide

theorem rightBlocks_A5 :
    rightBlocks exampleBlocksA5 6 =
      [[4], [7], [4], [1, 2], [2], [6]] := by
  decide

theorem hasMiddlePivot_left_A5 :
    HasMiddlePivot (leftBlocks exampleBlocksA5 6) := by
  rw [leftBlocks_A5]
  refine ⟨⟨4, by decide⟩, by decide, by decide, ?_⟩
  exact factorial_le_of_all (by decide) (by decide)

theorem hasMiddlePivot_right_A5 :
    HasMiddlePivot (rightBlocks exampleBlocksA5 6) := by
  rw [rightBlocks_A5]
  refine ⟨⟨3, by decide⟩, by decide, by decide, ?_⟩
  exact factorial_le_of_all (by decide) (by decide)

/-- The pivot tree of `6402374184741226` branches at the root: both sides are
middle-pivot. The left maximum is `7!`, and the right maximum is `12!`. -/
theorem pivotTreeBranches_A5 : PivotTreeBranches exampleBlocksA5 := by
  refine ⟨⟨6, by decide⟩, by decide, by decide, ?_, hasMiddlePivot_left_A5,
    hasMiddlePivot_right_A5⟩
  exact factorial_le_of_all (by decide) (by decide)

theorem repeatedFactorials_A5 :
    HasRepeatedFactorialsAcrossPivot exampleBlocksA5 6 := by
  refine ⟨[4], ?_, [4], ?_, rfl⟩
  · rw [leftBlocks_A5]
    simp
  · rw [rightBlocks_A5]
    simp

theorem left_of_left_A5 :
    leftBlocks (leftBlocks exampleBlocksA5 6) 4 = [[6], [4], [0, 2], [3]] := by
  rw [leftBlocks_A5]
  decide

theorem right_of_left_A5 :
    rightBlocks (leftBlocks exampleBlocksA5 6) 4 = [[4]] := by
  rw [leftBlocks_A5]
  decide

theorem leadingIsLargest_left_of_left_A5 :
    LeadingIsLargest (leftBlocks (leftBlocks exampleBlocksA5 6) 4) := by
  rw [left_of_left_A5]
  intro c hc
  simp at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem singleton_right_of_left_A5 :
    LeadingIsLargest (rightBlocks (leftBlocks exampleBlocksA5 6) 4) := by
  rw [right_of_left_A5]
  intro c hc
  simp at hc

theorem left_of_right_A5 :
    leftBlocks (rightBlocks exampleBlocksA5 6) 3 = [[4], [7], [4]] := by
  rw [rightBlocks_A5]
  decide

theorem right_of_right_A5 :
    rightBlocks (rightBlocks exampleBlocksA5 6) 3 = [[2], [6]] := by
  rw [rightBlocks_A5]
  decide

theorem hasMiddlePivot_left_of_right_A5 :
    HasMiddlePivot (leftBlocks (rightBlocks exampleBlocksA5 6) 3) := by
  rw [left_of_right_A5]
  refine ⟨⟨1, by decide⟩, by decide, by decide, ?_⟩
  exact factorial_le_of_all (by decide) (by decide)

theorem trailingIsLargest_right_of_right_A5 :
    TrailingIsLargest (rightBlocks (rightBlocks exampleBlocksA5 6) 3) := by
  rw [right_of_right_A5]
  intro c hc
  simp at hc
  subst hc
  decide

theorem left_of_left_of_right_A5 :
    leftBlocks (leftBlocks (rightBlocks exampleBlocksA5 6) 3) 1 = [[4]] := by
  rw [left_of_right_A5]
  decide

theorem right_of_left_of_right_A5 :
    rightBlocks (leftBlocks (rightBlocks exampleBlocksA5 6) 3) 1 = [[4]] := by
  rw [left_of_right_A5]
  decide

theorem singleton_left_of_left_of_right_A5 :
    LeadingIsLargest
      (leftBlocks (leftBlocks (rightBlocks exampleBlocksA5 6) 3) 1) := by
  rw [left_of_left_of_right_A5]
  intro c hc
  simp at hc

theorem singleton_right_of_left_of_right_A5 :
    LeadingIsLargest
      (rightBlocks (leftBlocks (rightBlocks exampleBlocksA5 6) 3) 1) := by
  rw [right_of_left_of_right_A5]
  intro c hc
  simp at hc

theorem pivotTreeStep_A5 : PivotTreeStep exampleBlocksA5 :=
  pivotTreeStep_of_middlePivot hasMiddlePivot_A5

theorem hasSecondPivot_A5 : HasSecondPivot exampleBlocksA5 :=
  hasSecondPivot_of_middlePivot hasMiddlePivot_A5

/-- `145` with blocks `1|4|5` is trailing-largest, so it is not middle-largest. -/
theorem not_middlePivot_145 : ¬ HasMiddlePivot [[1], [4], [5]] := by
  intro h
  obtain ⟨i, hi0, hi1, hmax⟩ := h
  have hi : i.val = 1 := by
    have hlt : i.val < ([[1], [4], [5]] : List (List ℕ)).length := i.isLt
    have hlen : ([[1], [4], [5]] : List (List ℕ)).length = 3 := rfl
    omega
  have hle := hmax ⟨2, by decide⟩
  have hblock : ([[1], [4], [5]] : List (List ℕ))[i.val] = [4] := by simp [hi]
  have hle' : blockFactorial [5] ≤ blockFactorial [4] := by
    simpa [hblock] using hle
  exact (by decide : ¬ blockFactorial [5] ≤ blockFactorial [4]) hle'

theorem not_middleLargest_145 :
    ¬ HasMiddlePivot [[1], [4], [5]] ∧ TrailingIsLargest [[1], [4], [5]] :=
  ⟨not_middlePivot_145, trailing_largest_145⟩

end A182478
