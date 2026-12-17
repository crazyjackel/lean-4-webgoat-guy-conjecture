import Project.Workspace.Common.Hierarchy
import Project.Workspace.Common.Examples

/-!
# Factorial ranking on pivot-tree sides

Leading-largest tails, trailing-largest prefixes, and middle-pivot sides are
block collections to which side-sum subtraction and factorial ranking apply.
The second hierarchy level matches a next-highest pivot when the maximal value
occurs once. Repeated maximal values are kept separate, because a next-highest
factorial can then equal the largest factorial.

These statements recover magnitude and multiplicity. They do not bound pivot-tree
depth or branching, which still need a position argument.
-/

namespace A182478

theorem truncationSum_append (A B : List (List ℕ)) :
    truncationSum (A ++ B) = truncationSum A + truncationSum B := by
  simp [truncationSum, List.map_append, List.sum_append]

theorem truncationSum_singleton (b : List ℕ) :
    truncationSum [b] = blockFactorial b := by
  simp [truncationSum]

theorem blockValue_lt_of_factorial_lt {a M : ℕ} (_hM : 2 ≤ M)
    (h : Nat.factorial a < Nat.factorial M) : a < M := by
  by_contra hle
  have hle' : M ≤ a := Nat.le_of_not_gt hle
  exact Nat.not_lt_of_ge (Nat.factorial_le hle') h

theorem truncationSum_split_at {bs : List (List ℕ)} {i : ℕ} (hi : i < bs.length) :
    truncationSum bs =
      truncationSum (leftBlocks bs i) + blockFactorial bs[i] +
        truncationSum (rightBlocks bs i) := by
  have hdrop : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hsplit : bs = leftBlocks bs i ++ bs[i] :: rightBlocks bs i := by
    calc
      bs = bs.take i ++ bs.drop i := (List.take_append_drop i bs).symm
      _ = leftBlocks bs i ++ bs[i] :: rightBlocks bs i := by
        rw [leftBlocks, rightBlocks, hdrop]
  have hsum :
      truncationSum (leftBlocks bs i ++ bs[i] :: rightBlocks bs i) =
        truncationSum (leftBlocks bs i) + blockFactorial bs[i] +
          truncationSum (rightBlocks bs i) := by
    rw [truncationSum_append]
    simp [truncationSum]
    omega
  calc
    truncationSum bs =
        truncationSum (leftBlocks bs i ++ bs[i] :: rightBlocks bs i) := by
      rw [← hsplit]
    _ = truncationSum (leftBlocks bs i) + blockFactorial bs[i] +
          truncationSum (rightBlocks bs i) := hsum

/-! ## Leading-largest sides -/

theorem leading_tail_values_le_pred {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ rest, blockFactorial c < blockFactorial b) :
    ∀ c ∈ rest, blockValue c ≤ blockValue b - 1 := by
  intro c hc
  have hlt : blockValue c < blockValue b :=
    blockValue_lt_of_factorial_lt hM (by simpa [blockFactorial] using hstrict c hc)
  exact Nat.le_pred_of_lt hlt

theorem leading_tail_isBlock {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) : ∀ c ∈ rest, IsBlock c :=
  fun c hc => hT.2.1 c (by simp [hc])

/-- The tail of a leading-largest witness is the opposing collection. -/
theorem leading_largest_ranking {n : ℕ} {b : List ℕ} {rest : List (List ℕ)} {L : ℕ}
    (hT : IsTruncation n (b :: rest))
    (_hLrg : LeadingIsLargest (b :: rest))
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ rest, blockFactorial c < blockFactorial b)
    (hbudget : digitBudget rest ≤ L)
    (hL : L < blockValue b * digitLength (blockValue b - 1)) :
    truncationSum rest < blockFactorial b := by
  have hblocks := leading_tail_isBlock hT
  have hvals := leading_tail_values_le_pred hM hstrict
  have hA : ∃ c ∈ [b], blockValue c = blockValue b := ⟨b, by simp, rfl⟩
  have := factorial_ranking_gt hM hA hblocks hvals hbudget hL
  simpa [truncationSum_singleton] using this

theorem leading_largest_values_le {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ rest, blockFactorial c < blockFactorial b) :
    ∀ c ∈ b :: rest, blockValue c ≤ blockValue b := by
  intro c hc
  simp only [List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact le_rfl
  · exact le_trans (leading_tail_values_le_pred hM hstrict c hc) (Nat.sub_le _ _)

theorem leading_largest_multiplicity {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (_hLrg : LeadingIsLargest (b :: rest))
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ rest, blockFactorial c < blockFactorial b)
    (hD : digitLength n < blockValue b * digitLength (blockValue b - 1)) :
    maxBlockCount (b :: rest) (blockValue b) =
      n / Nat.factorial (blockValue b) :=
  maxBlockCount_eq_div_of_digitLength hM hT hS
    (leading_largest_values_le hM hstrict) hD

/-! ## Trailing-largest sides -/

theorem trailing_prefix_values_le_pred {pref : List (List ℕ)} {b : List ℕ}
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ pref, blockFactorial c < blockFactorial b) :
    ∀ c ∈ pref, blockValue c ≤ blockValue b - 1 := by
  intro c hc
  have hlt : blockValue c < blockValue b :=
    blockValue_lt_of_factorial_lt hM (by simpa [blockFactorial] using hstrict c hc)
  exact Nat.le_pred_of_lt hlt

theorem trailing_prefix_isBlock {n : ℕ} {pref : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (pref ++ [b])) : ∀ c ∈ pref, IsBlock c :=
  fun c hc => hT.2.1 c (List.mem_append_left _ hc)

/-- The prefix of a trailing-largest witness is the opposing collection. -/
theorem trailing_largest_ranking {n : ℕ} {pref : List (List ℕ)} {b : List ℕ} {L : ℕ}
    (hT : IsTruncation n (pref ++ [b]))
    (_hTr : TrailingIsLargest (pref ++ [b]))
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ pref, blockFactorial c < blockFactorial b)
    (hbudget : digitBudget pref ≤ L)
    (hL : L < blockValue b * digitLength (blockValue b - 1)) :
    truncationSum pref < blockFactorial b := by
  have hblocks := trailing_prefix_isBlock hT
  have hvals := trailing_prefix_values_le_pred hM hstrict
  have hA : ∃ c ∈ [b], blockValue c = blockValue b := ⟨b, by simp, rfl⟩
  have := factorial_ranking_gt hM hA hblocks hvals hbudget hL
  simpa [truncationSum_singleton] using this

theorem trailing_largest_values_le {pref : List (List ℕ)} {b : List ℕ}
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ pref, blockFactorial c < blockFactorial b) :
    ∀ c ∈ pref ++ [b], blockValue c ≤ blockValue b := by
  intro c hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact le_trans (trailing_prefix_values_le_pred hM hstrict c hc) (Nat.sub_le _ _)
  · exact le_rfl

theorem trailing_largest_multiplicity {n : ℕ} {pref : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (pref ++ [b]))
    (hS : truncationSum (pref ++ [b]) = n)
    (_hTr : TrailingIsLargest (pref ++ [b]))
    (hM : 2 ≤ blockValue b)
    (hstrict : ∀ c ∈ pref, blockFactorial c < blockFactorial b)
    (hD : digitLength n < blockValue b * digitLength (blockValue b - 1)) :
    maxBlockCount (pref ++ [b]) (blockValue b) =
      n / Nat.factorial (blockValue b) :=
  maxBlockCount_eq_div_of_digitLength hM hT hS
    (trailing_largest_values_le hM hstrict) hD

theorem trailing_ranking_145 :
    truncationSum [[1], [4]] < blockFactorial [5] := by
  have hT : IsTruncation 145 ([[1], [4]] ++ [[5]]) := by
    refine ⟨by decide, ?_, ?_⟩
    · intro b hb
      simp at hb
      rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · decide
  have hstrict : ∀ c ∈ [[1], [4]], blockFactorial c < blockFactorial [5] := by
    intro c hc
    simp at hc
    rcases hc with rfl | rfl <;> decide
  have hbudget : digitBudget [[1], [4]] ≤ 2 := by decide
  have hL : 2 < blockValue [5] * digitLength (blockValue [5] - 1) := by decide
  exact trailing_largest_ranking hT trailing_largest_145 (by decide) hstrict hbudget hL

/-! ## Middle-pivot sides -/

/-- After removing the pivot block, the two sides carry the remaining factorial sum. -/
theorem middlePivot_sides_sum {bs : List (List ℕ)} {i : ℕ} (hi : i < bs.length) :
    truncationSum (leftBlocks bs i) + truncationSum (rightBlocks bs i) =
      truncationSum bs - blockFactorial bs[i] := by
  have hsplit := truncationSum_split_at hi
  omega

/-- Shared side values cancel, so the side sums differ by the unmatched factorials. -/
theorem middlePivot_sideSum_sub_eq_unmatched {bs : List (List ℕ)} {i : ℕ}
    {U : Finset ℕ}
    (h : AgreeOutside (leftBlocks bs i) (rightBlocks bs i) U) :
    (truncationSum (leftBlocks bs i) : ℤ) - truncationSum (rightBlocks bs i) =
      ∑ v ∈ U,
        ((maxBlockCount (leftBlocks bs i) v : ℤ) -
          maxBlockCount (rightBlocks bs i) v) * Nat.factorial v :=
  sideSum_sub_eq_unmatched h

theorem middlePivot_sideSum_sub_A5 :
    (truncationSum (rightBlocks exampleBlocksA5 6) : ℤ) -
        truncationSum (leftBlocks exampleBlocksA5 6) =
      (Nat.factorial 12 : ℤ) - Nat.factorial 3 :=
  sideSum_diff_A5

/-- A local maximum dominates the rest of its side when the other values are
smaller and the opposing digit budget satisfies ranking. -/
theorem local_max_dominates_side {side : List (List ℕ)} {j L : ℕ}
    (hj : 2 ≤ j)
    (hocc : ∃ b ∈ side, blockValue b = j)
    (hblocks : ∀ b ∈ side, IsBlock b)
    (hvals : ∀ b ∈ side, blockValue b ≠ j → blockValue b ≤ j - 1)
    (hbudget : digitBudget (side.filter fun b => decide (blockValue b ≠ j)) ≤ L)
    (hL : L < j * digitLength (j - 1)) :
    truncationSum (side.filter fun b => decide (blockValue b ≠ j)) <
      truncationSum side := by
  have hBblocks :
      ∀ b ∈ side.filter fun c => decide (blockValue c ≠ j), IsBlock b :=
    filter_isBlock hblocks
  have hBvals :
      ∀ b ∈ side.filter fun c => decide (blockValue c ≠ j),
        blockValue b ≤ j - 1 := by
    intro b hb
    have hmem : b ∈ side := (List.mem_filter.mp hb).1
    have hne : blockValue b ≠ j := of_decide_eq_true (List.mem_filter.mp hb).2
    exact hvals b hmem hne
  exact factorial_ranking_gt hj hocc hBblocks hBvals hbudget hL

theorem localPivot_is_max_factorial {side : List (List ℕ)} (hne : side ≠ [])
    (k : Fin side.length) :
    blockFactorial side[k] ≤
      blockFactorial
        side[Classical.choose (exists_max_blockFactorial hne)] :=
  localPivotIndex_max side hne k

/-- The block at the local pivot of a nonempty side. -/
noncomputable def localPivotBlock (side : List (List ℕ)) (hne : side ≠ []) : List ℕ :=
  side.get ⟨localPivotIndex side hne, localPivotIndex_lt side hne⟩

theorem localPivotBlock_eq_getElem (side : List (List ℕ)) (hne : side ≠ []) :
    localPivotBlock side hne =
      side[localPivotIndex side hne]'(localPivotIndex_lt side hne) :=
  rfl

theorem side_values_le_pred_of_strict_local_max {side : List (List ℕ)}
    (hne : side ≠ [])
    (hM : 2 ≤ blockValue (localPivotBlock side hne))
    (hstrict :
      ∀ k : Fin side.length, k.val ≠ localPivotIndex side hne →
        blockFactorial side[k] < blockFactorial (localPivotBlock side hne)) :
    ∀ b ∈ side,
      blockValue b ≠ blockValue (localPivotBlock side hne) →
        blockValue b ≤ blockValue (localPivotBlock side hne) - 1 := by
  intro b hb hneval
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hb
  have hkne : k ≠ localPivotIndex side hne := by
    intro heq
    subst heq
    exact hneval (by
      simp [localPivotBlock, hget, List.get_eq_getElem])
  have hlt := hstrict ⟨k, hk⟩ hkne
  have hvalLt : blockValue b < blockValue (localPivotBlock side hne) := by
    have := blockValue_lt_of_factorial_lt hM (by
      simpa [blockFactorial, hget] using hlt)
    simpa [hget] using this
  exact Nat.le_pred_of_lt hvalLt

/-- When a middle-pivot side satisfies ranking at its local maximum, that local
maximum dominates the side sum. -/
theorem middlePivot_side_local_max_dominates {side : List (List ℕ)} {L : ℕ}
    (hne : side ≠ [])
    (hblocks : ∀ b ∈ side, IsBlock b)
    (hM : 2 ≤ blockValue (localPivotBlock side hne))
    (hstrict :
      ∀ k : Fin side.length, k.val ≠ localPivotIndex side hne →
        blockFactorial side[k] < blockFactorial (localPivotBlock side hne))
    (hbudget :
      digitBudget
          (side.filter fun b =>
            decide (blockValue b ≠ blockValue (localPivotBlock side hne))) ≤
        L)
    (hL :
      L <
        blockValue (localPivotBlock side hne) *
          digitLength (blockValue (localPivotBlock side hne) - 1)) :
    truncationSum
        (side.filter fun b =>
          decide (blockValue b ≠ blockValue (localPivotBlock side hne))) <
      truncationSum side := by
  let j := blockValue (localPivotBlock side hne)
  have hocc : ∃ b ∈ side, blockValue b = j :=
    ⟨localPivotBlock side hne, List.get_mem _ _, rfl⟩
  exact local_max_dominates_side hM hocc hblocks
    (side_values_le_pred_of_strict_local_max hne hM hstrict) hbudget hL

/-! ## Second hierarchy level and next-highest pivots -/

/-- Largest factorial among the blocks whose value is not `M`. -/
def largestRemainingFactorial (bs : List (List ℕ)) (M : ℕ) : ℕ :=
  ((remainingBlocks bs M).map blockFactorial).foldl max 0

theorem factorial_mono_foldl_max :
    ∀ (xs : List ℕ) (a : ℕ),
      (xs.map Nat.factorial).foldl max (Nat.factorial a) =
        Nat.factorial (xs.foldl max a)
  | [], _ => rfl
  | x :: xs, a => by
    have hmax : Nat.factorial (max a x) = max (Nat.factorial a) (Nat.factorial x) := by
      rcases le_total a x with h | h
      · simp [max_eq_right h, max_eq_right (Nat.factorial_le h)]
      · simp [max_eq_left h, max_eq_left (Nat.factorial_le h)]
    simpa [hmax] using factorial_mono_foldl_max xs (max a x)

theorem foldl_max_factorials_eq (xs : List ℕ) :
    (xs.map Nat.factorial).foldl max 0 =
      if xs = [] then 0 else Nat.factorial (xs.foldl max 0) := by
  cases xs with
  | nil => simp
  | cons x rest =>
    have hstart : max 0 (Nat.factorial x) = Nat.factorial x :=
      max_eq_right (Nat.zero_le _)
    have hfold : (x :: rest).foldl max 0 = rest.foldl max x := by
      simp
    simp [hfold]
    exact factorial_mono_foldl_max rest x

theorem largestRemainingFactorial_eq_factorial_next {bs : List (List ℕ)} {M : ℕ}
    (hne : remainingBlocks bs M ≠ []) :
    largestRemainingFactorial bs M =
      Nat.factorial (nextMaximalValue bs M) := by
  have hvals : (remainingBlocks bs M).map blockValue ≠ [] := by
    simpa using hne
  have hmap :
      (remainingBlocks bs M).map blockFactorial =
        ((remainingBlocks bs M).map blockValue).map Nat.factorial := by
    simp [blockFactorial, List.map_map]
  unfold largestRemainingFactorial nextMaximalValue
  rw [hmap, foldl_max_factorials_eq]
  simp [hvals]

theorem maxBlockCount_cons_eq {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (h : blockValue b = M) :
    maxBlockCount (b :: rest) M = maxBlockCount rest M + 1 := by
  simp [maxBlockCount, h]

theorem maxBlockCount_cons_ne {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (h : blockValue b ≠ M) :
    maxBlockCount (b :: rest) M = maxBlockCount rest M := by
  simp [maxBlockCount, h]

theorem maxBlockCount_eq_zero_of_forall_ne {bs : List (List ℕ)} {M : ℕ}
    (h : ∀ b ∈ bs, blockValue b ≠ M) : maxBlockCount bs M = 0 := by
  have : bs.filter (fun b => decide (blockValue b = M)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b hb
    simp [h b hb]
  simp [maxBlockCount, this]

theorem maxBlockCount_le_one_of_no_other :
    ∀ (bs : List (List ℕ)) (i M : ℕ),
      i < bs.length →
      (∀ k, ∀ hk : k < bs.length, k ≠ i → blockValue bs[k] ≠ M) →
      maxBlockCount bs M ≤ 1
  | [], _, _, hi, _ => by cases hi
  | b :: rest, 0, M, _hi, h => by
    have hzero : maxBlockCount rest M = 0 := by
      apply maxBlockCount_eq_zero_of_forall_ne
      intro c hc
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hc
      have hk' : k + 1 < (b :: rest).length := by simp [hk]
      have := h (k + 1) hk' (by omega)
      simpa [hget] using this
    by_cases hb : blockValue b = M
    · have : maxBlockCount (b :: rest) M = maxBlockCount rest M + 1 := by
        simp [maxBlockCount, hb]
      omega
    · have : maxBlockCount (b :: rest) M = maxBlockCount rest M := by
        simp [maxBlockCount, hb]
      omega
  | b :: rest, i + 1, M, hi, h => by
    have hb : blockValue b ≠ M := h 0 (by simp) (by omega)
    have hrest : i < rest.length := by
      simp at hi
      omega
    have hother : ∀ k, ∀ hk : k < rest.length, k ≠ i → blockValue rest[k] ≠ M := by
      intro k hk hki
      have hk' : k + 1 < (b :: rest).length := by simp [hk]
      have := h (k + 1) hk' (by omega)
      simpa using this
    have ih := maxBlockCount_le_one_of_no_other rest i M hrest hother
    rw [maxBlockCount_cons_ne hb]
    exact ih

theorem two_le_maxBlockCount_of_two_indices :
    ∀ (bs : List (List ℕ)) (i k M : ℕ),
      ∀ (hi : i < bs.length) (hk : k < bs.length),
      i ≠ k →
      blockValue (bs[i]'hi) = M →
      blockValue (bs[k]'hk) = M →
      2 ≤ maxBlockCount bs M
  | [], _, _, _, hi, _, _, _, _ => by cases hi
  | b :: rest, i, k, M, hi, hk, hne, hvi, hvk => by
    cases i with
    | zero =>
      cases k with
      | zero => exact (hne rfl).elim
      | succ k' =>
        have hk' : k' < rest.length := by
          simp at hk
          omega
        have hvk' : blockValue rest[k'] = M := by
          simpa using hvk
        have hpos : 0 < maxBlockCount rest M :=
          maxBlockCount_pos_of_mem (List.getElem_mem hk') hvk'
        have hb : blockValue b = M := by simpa using hvi
        rw [maxBlockCount_cons_eq hb]
        omega
    | succ i' =>
      cases k with
      | zero =>
        have hi' : i' < rest.length := by
          simp at hi
          omega
        have hvi' : blockValue rest[i'] = M := by
          simpa using hvi
        have hpos : 0 < maxBlockCount rest M :=
          maxBlockCount_pos_of_mem (List.getElem_mem hi') hvi'
        have hb : blockValue b = M := by simpa using hvk
        rw [maxBlockCount_cons_eq hb]
        omega
      | succ k' =>
        have hi' : i' < rest.length := by
          simp at hi
          omega
        have hk' : k' < rest.length := by
          simp at hk
          omega
        have hne' : i' ≠ k' := by omega
        have hvi' : blockValue rest[i'] = M := by simpa using hvi
        have hvk' : blockValue rest[k'] = M := by simpa using hvk
        have ih := two_le_maxBlockCount_of_two_indices rest i' k' M hi' hk' hne' hvi' hvk'
        have : 2 ≤ maxBlockCount rest M := ih
        by_cases hb : blockValue b = M
        · rw [maxBlockCount_cons_eq hb]
          omega
        · rw [maxBlockCount_cons_ne hb]
          omega

theorem exists_other_index_of_repeated {bs : List (List ℕ)} {i M : ℕ}
    (hi : i < bs.length) (_hv : blockValue bs[i] = M)
    (hc : 2 ≤ maxBlockCount bs M) :
    ∃ k, ∃ hk : k < bs.length, k ≠ i ∧ blockValue bs[k] = M := by
  by_contra hnone
  have hother : ∀ k, ∀ hk : k < bs.length, k ≠ i → blockValue bs[k] ≠ M := by
    intro k hk hki heq
    exact hnone ⟨k, hk, hki, heq⟩
  have := maxBlockCount_le_one_of_no_other bs i M hi hother
  omega

theorem blockFactorial_le_largestRemaining_of_ne {bs : List (List ℕ)} {M k : ℕ}
    (hk : k < bs.length) (hne : blockValue bs[k] ≠ M) :
    blockFactorial bs[k] ≤ largestRemainingFactorial bs M := by
  have hmem : bs[k] ∈ remainingBlocks bs M := by
    simp [remainingBlocks, List.mem_filter, List.getElem_mem hk, hne]
  unfold largestRemainingFactorial
  exact le_foldl_max_of_mem (List.mem_map.mpr ⟨bs[k], hmem, rfl⟩)

theorem largestRemainingFactorial_le_of_bound {bs : List (List ℕ)} {M F : ℕ}
    (h : ∀ b ∈ remainingBlocks bs M, blockFactorial b ≤ F) :
    largestRemainingFactorial bs M ≤ F := by
  unfold largestRemainingFactorial
  apply foldl_max_le
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact h b hb
  · exact Nat.zero_le _

/-- If the maximal value occurs once, a next-highest pivot has the largest
factorial among the blocks of every other value. That factorial is the second
hierarchy level. -/
theorem value_ne_of_unique_max {bs : List (List ℕ)} {i k M : ℕ}
    (hi : i < bs.length) (hk : k < bs.length) (hki : k ≠ i)
    (hval : blockValue bs[i] = M) (huniq : maxBlockCount bs M = 1) :
    blockValue bs[k] ≠ M := by
  intro heq
  have := two_le_maxBlockCount_of_two_indices bs i k M hi hk hki.symm hval heq
  omega

theorem nextHighest_factorial_eq_second_level {bs : List (List ℕ)} {i j M : ℕ}
    (hnext : NextHighestPivot bs i j)
    (hi : i < bs.length)
    (hj : j < bs.length)
    (hval : blockValue bs[i] = M)
    (huniq : maxBlockCount bs M = 1)
    (_hmax : ∀ k : Fin bs.length, blockFactorial bs[k] ≤ blockFactorial bs[i]) :
    blockFactorial bs[j] = largestRemainingFactorial bs M ∧
      (remainingBlocks bs M ≠ [] →
        largestRemainingFactorial bs M = Nat.factorial (nextMaximalValue bs M)) := by
  obtain ⟨_hpivot, hneij, _hj', hnextle⟩ := hnext
  have hjne : j ≠ i := hneij.symm
  have hjval : blockValue bs[j] ≠ M :=
    value_ne_of_unique_max hi hj hjne hval huniq
  have hle : blockFactorial bs[j] ≤ largestRemainingFactorial bs M :=
    blockFactorial_le_largestRemaining_of_ne hj hjval
  have hge : largestRemainingFactorial bs M ≤ blockFactorial bs[j] := by
    apply largestRemainingFactorial_le_of_bound
    intro b hb
    have hbmem : b ∈ bs := (List.mem_filter.mp hb).1
    have hbne : blockValue b ≠ M := of_decide_eq_true (List.mem_filter.mp hb).2
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hbmem
    have hki : k ≠ i := by
      intro heq
      subst heq
      exact hbne (by simpa [hget] using hval)
    have := hnextle k hk hki
    simpa [hget] using this
  refine ⟨le_antisymm hle hge, ?_⟩
  intro hne
  exact largestRemainingFactorial_eq_factorial_next hne

/-- If several blocks share the maximal value, a next-highest pivot can have the
same factorial as the largest factorial. -/
theorem nextHighest_factorial_eq_largest_of_repeated {bs : List (List ℕ)} {i j M : ℕ}
    (hnext : NextHighestPivot bs i j)
    (hi : i < bs.length)
    (hj : j < bs.length)
    (hval : blockValue bs[i] = M)
    (hpivot : blockFactorial bs[i] = largestFactorial bs)
    (hrepeat : 2 ≤ maxBlockCount bs M) :
    blockFactorial bs[j] = largestFactorial bs := by
  obtain ⟨_hp, hneij, _hj', hnextle⟩ := hnext
  obtain ⟨k, hk, hki, hkval⟩ := exists_other_index_of_repeated hi hval hrepeat
  have hfac : blockFactorial bs[k] = blockFactorial bs[i] := by
    simp [blockFactorial, hkval, hval]
  have hge : blockFactorial bs[i] ≤ blockFactorial bs[j] := by
    have := hnextle k hk hki
    simpa [hfac] using this
  have hle : blockFactorial bs[j] ≤ largestFactorial bs :=
    blockFactorial_le_largestFactorial hj
  have hge' : largestFactorial bs ≤ blockFactorial bs[j] := by
    simpa [hpivot] using hge
  exact le_antisymm hle hge'

theorem nextHighest_second_level_40585 :
    nextMaximalValue exampleBlocks40585 8 = 5 ∧
      largestRemainingFactorial exampleBlocks40585 8 = Nat.factorial 5 := by
  constructor
  · decide
  · decide

theorem nextHighest_second_level_A5 :
    nextMaximalValue exampleBlocksA5 18 = 12 ∧
      largestRemainingFactorial exampleBlocksA5 18 = Nat.factorial 12 := by
  constructor
  · decide
  · native_decide

end A182478
