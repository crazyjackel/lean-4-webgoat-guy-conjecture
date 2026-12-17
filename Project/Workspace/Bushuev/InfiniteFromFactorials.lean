import Project.Workspace.Bushuev.SuffixConstruction
import Project.Workspace.TrailingLargest.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Infinitude from the trailing construction

The translated construction produces a member near `m!` for every `m` above the
construction threshold. Those members are unbounded, so A182478 is infinite.
The same witnesses are trailing-largest with unbounded trailing values.
-/

namespace A182478

theorem member_of_final_block {m r : ℕ} {tail : List (List ℕ)}
    (hm : 0 < m)
    (hflat : (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (Nat.factorial m + r))
    (hblocks : ∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2)
    (hcost : leastSignificantCost (Nat.digits 10 m :: tail) = Nat.factorial m + r) :
    IsMember (Nat.factorial m + r) := by
  refine isMember_of_leastSignificant (Nat.add_pos_left (Nat.factorial_pos m) r) hflat ?_ hcost
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hm)
  · intro he
    have hlen := (hblocks b hb).1
    simp [he] at hlen

theorem constructed_above_threshold {m : ℕ}
    (hm : factorialConstructionThreshold ≤ m) :
    ∃ r tail, r ≤ (Nat.digits 10 (Nat.factorial m)).length * 362880 + 20 * m ∧
      (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (Nat.factorial m + r) ∧
      (∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) ∧
      leastSignificantCost (Nat.digits 10 m :: tail) = Nat.factorial m + r := by
  have h := (le_max_right (10 ^ 11) (max (40 * Nat.factorial 99) (2 * 10 ^ 200))).trans hm
  exact construct ((le_max_left (10 ^ 11) _).trans hm) (le_refl (Nat.factorial 99))
    ((le_max_left (40 * Nat.factorial 99) (2 * 10 ^ 200)).trans h)
    (factorial_length_lower ((le_max_right (40 * Nat.factorial 99) (2 * 10 ^ 200)).trans h))

theorem threshold_pos : 0 < factorialConstructionThreshold := by
  unfold factorialConstructionThreshold
  exact lt_of_lt_of_le (by decide : 0 < 10 ^ 11) (le_max_left _ _)

theorem threshold_gt_ninety_nine : 99 < factorialConstructionThreshold := by
  have hthr : 2 * 10 ^ 200 ≤ factorialConstructionThreshold := by
    unfold factorialConstructionThreshold
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have : 99 < 2 * 10 ^ 200 := by decide
  omega

theorem exists_member_above (bound : ℕ) : ∃ n > bound, IsMember n := by
  let m := factorialConstructionThreshold + bound + 1
  have hm : factorialConstructionThreshold ≤ m := by omega
  obtain ⟨r, tail, -, hflat, hblocks, hcost⟩ := constructed_above_threshold hm
  have hpositive : 0 < m := lt_of_lt_of_le threshold_pos hm
  have hbound : bound < Nat.factorial m + r := by
    have hfac := Nat.self_le_factorial m
    have hmb : bound < m := by omega
    omega
  exact ⟨Nat.factorial m + r, hbound, member_of_final_block hpositive hflat hblocks hcost⟩

/-- A182478 has infinitely many members. -/
theorem infiniteSequence : InfiniteSequence := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨bound, hbound⟩
  obtain ⟨n, hn, hp⟩ := exists_member_above bound
  exact (not_le_of_gt hn) (hbound hp)

theorem ofDigits_le_of_length_le_two {b : List ℕ}
    (hlen : b.length ≤ 2) (hd : ∀ d ∈ b, d < 10) :
    Nat.ofDigits 10 b ≤ 99 := by
  match b with
  | [] => simp [Nat.ofDigits]
  | [a] =>
    have ha : a < 10 := hd a (by simp)
    simp [Nat.ofDigits]
    omega
  | [a, c] =>
    have ha : a < 10 := hd a (by simp)
    have hc : c < 10 := hd c (by simp)
    simp [Nat.ofDigits]
    omega
  | _ :: _ :: _ :: _ =>
    simp at hlen

theorem digit_lt_ten_of_tail {m r : ℕ} {tail : List (List ℕ)} {b : List ℕ} {d : ℕ}
    (hflat : (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (Nat.factorial m + r))
    (hb : b ∈ tail) (hd : d ∈ b) : d < 10 := by
  have hmem : d ∈ (Nat.digits 10 m :: tail).flatten := by
    simp only [List.flatten_cons, List.mem_append]
    exact Or.inr (mem_flatten_of_mem hb hd)
  have hdig : d ∈ Nat.digits 10 (Nat.factorial m + r) := by
    simpa [hflat] using hmem
  exact Nat.digits_lt_base (by decide : 1 < 10) hdig

theorem reverseBlockOrder_cons (b : List ℕ) (bs : List (List ℕ)) :
    reverseBlockOrder (b :: bs) = reverseBlockOrder bs ++ [b.reverse] := by
  simp [reverseBlockOrder, List.reverse_cons]

theorem constructed_trailing_largest {m r : ℕ} {tail : List (List ℕ)}
    (hm : 99 < m)
    (hflat : (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (Nat.factorial m + r))
    (hblocks : ∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) :
    TrailingIsLargest (reverseBlockOrder (Nat.digits 10 m :: tail)) := by
  unfold TrailingIsLargest
  have hrev :
      (reverseBlockOrder (Nat.digits 10 m :: tail)).reverse =
        (Nat.digits 10 m).reverse :: tail.map List.reverse := by
    simp [reverseBlockOrder]
  rw [hrev]
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  have hval : Nat.ofDigits 10 b ≤ 99 :=
    ofDigits_le_of_length_le_two (hblocks b hb).2
      (fun d hd => digit_lt_ten_of_tail hflat hb hd)
  have hfac : blockFactorial b.reverse ≤ Nat.factorial 99 := by
    simpa [blockFactorial, blockValue_reverse] using Nat.factorial_le hval
  have htrail :
      blockFactorial (Nat.digits 10 m).reverse = Nat.factorial m := by
    simp [blockFactorial, blockValue_reverse, Nat.ofDigits_digits]
  rw [htrail]
  exact hfac.trans (Nat.factorial_le (Nat.le_of_lt hm))

theorem constructed_trailing_value {m : ℕ} {tail : List (List ℕ)}
    (hne : reverseBlockOrder (Nat.digits 10 m :: tail) ≠ []) :
    blockValue ((reverseBlockOrder (Nat.digits 10 m :: tail)).getLast hne) = m := by
  have hlist := reverseBlockOrder_cons (Nat.digits 10 m) tail
  have hlast :
      (reverseBlockOrder (Nat.digits 10 m :: tail)).getLast hne =
        (Nat.digits 10 m).reverse := by
    simp [hlist]
  rw [hlast, blockValue_reverse, Nat.ofDigits_digits]

theorem constructed_witness_ne_nil {m : ℕ} {tail : List (List ℕ)} :
    reverseBlockOrder (Nat.digits 10 m :: tail) ≠ [] := by
  intro hnil
  have hempty : Nat.digits 10 m :: tail = [] := reverseBlockOrder_eq_nil hnil
  simp at hempty

theorem constructed_truncation {m r : ℕ} {tail : List (List ℕ)}
    (hm : 0 < m)
    (hflat : (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (Nat.factorial m + r))
    (hblocks : ∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) :
    IsTruncation (Nat.factorial m + r)
      (reverseBlockOrder (Nat.digits 10 m :: tail)) := by
  refine ⟨constructed_witness_ne_nil, ?_, ?_⟩
  · intro b hb
    have horig : b.reverse ∈ Nat.digits 10 m :: tail := mem_reverseBlockOrder hb
    refine ⟨?_, ?_⟩
    · intro hnil
      have hrev : b.reverse = [] := by
        simpa using congrArg List.reverse hnil
      rcases List.mem_cons.mp horig with heq | htail
      · exact (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hm)) (heq ▸ hrev)
      · exact Nat.ne_of_gt (hblocks b.reverse htail).1 (by simp [hrev])
    · intro d hd
      have hd' : d ∈ b.reverse := by simpa using hd
      have hmemd : d ∈ (Nat.digits 10 m :: tail).flatten :=
        mem_flatten_of_mem horig hd'
      have hdig : d ∈ Nat.digits 10 (Nat.factorial m + r) := by
        simpa [hflat] using hmemd
      exact Nat.digits_lt_base (by decide : 1 < 10) hdig
  · rw [flatten_reverseBlockOrder, hflat]
    rfl

theorem exists_trailing_member_above (bound : ℕ) :
    ∃ n > bound, n ∈ TrailingLargestMembers := by
  let m := factorialConstructionThreshold + bound + 1
  have hm : factorialConstructionThreshold ≤ m := by omega
  obtain ⟨r, tail, -, hflat, hblocks, hcost⟩ := constructed_above_threshold hm
  have hpositive : 0 < m := lt_of_lt_of_le threshold_pos hm
  have hm99 : 99 < m := lt_of_lt_of_le threshold_gt_ninety_nine hm
  have hbound : bound < Nat.factorial m + r := by
    have hfac := Nat.self_le_factorial m
    have hmb : bound < m := by omega
    omega
  refine ⟨Nat.factorial m + r, hbound,
    reverseBlockOrder (Nat.digits 10 m :: tail),
    constructed_truncation hpositive hflat hblocks, ?_,
    constructed_trailing_largest hm99 hflat hblocks⟩
  rw [truncationSum_reverseBlockOrder, hcost]

theorem exists_trailing_value_above (bound : ℕ) :
    ∃ T, bound < T ∧ (TrailingLargestWithValue T).Nonempty := by
  let m := factorialConstructionThreshold + bound + 1
  have hm : factorialConstructionThreshold ≤ m := by omega
  obtain ⟨r, tail, -, hflat, hblocks, hcost⟩ := constructed_above_threshold hm
  have hpositive : 0 < m := lt_of_lt_of_le threshold_pos hm
  have hm99 : 99 < m := lt_of_lt_of_le threshold_gt_ninety_nine hm
  let witness := reverseBlockOrder (Nat.digits 10 m :: tail)
  have hne : witness ≠ [] := constructed_witness_ne_nil
  have hT : IsTruncation (Nat.factorial m + r) witness :=
    constructed_truncation hpositive hflat hblocks
  have hS : truncationSum witness = Nat.factorial m + r := by
    rw [truncationSum_reverseBlockOrder, hcost]
  have hL : TrailingIsLargest witness :=
    constructed_trailing_largest hm99 hflat hblocks
  have hval : blockValue (witness.getLast hne) = m :=
    constructed_trailing_value hne
  have hsplit : witness.dropLast ++ [witness.getLast hne] = witness :=
    List.dropLast_append_getLast hne
  refine ⟨m, by omega, Nat.factorial m + r, witness.dropLast, witness.getLast hne, ?_, ?_, ?_, hval⟩
  · simpa [hsplit] using hT
  · simpa [hsplit] using hS
  · simpa [hsplit] using hL

/-- Trailing block values of trailing-largest witnesses are unbounded. -/
theorem not_trailingValueBounded : ¬ TrailingValueBounded := by
  intro hB
  obtain ⟨B, hB⟩ := hB
  obtain ⟨T, hT, hne⟩ := exists_trailing_value_above B
  exact (not_le_of_gt hT) (hB T hne)

/-- The trailing-largest class is infinite. -/
theorem not_trailingLargestFinite : ¬ TrailingLargestFinite := by
  intro hfin
  obtain ⟨bound, hbound⟩ := hfin.bddAbove
  obtain ⟨n, hn, hmem⟩ := exists_trailing_member_above bound
  exact (not_le_of_gt hn) (hbound hmem)

end A182478
