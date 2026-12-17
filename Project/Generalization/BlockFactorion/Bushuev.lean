import Project.Workspace.Bushuev.InfiniteFromFactorials
import Project.Generalization.BlockFactorion.Construction
import Mathlib.Data.Set.Finite.Lattice

/-!
# Bushuev construction

The Bushuev construction places a large value `m` as the trailing block of a
member near `m!`. The other blocks have length at most two. This family is
infinite.
-/

namespace BlockFactorion

open A182478

/-- A witness of the Bushuev shape for the parameter `m`. -/
def IsBushuevWitness (m n : ℕ) (tail : List (List ℕ)) : Prop :=
  factorialConstructionThreshold ≤ m ∧
    (Nat.digits 10 m :: tail).flatten = Nat.digits 10 n ∧
    (∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) ∧
    leastSignificantCost (Nat.digits 10 m :: tail) = n ∧
    ∃ r, n = Nat.factorial m + r

/-- Members produced by the Bushuev construction. -/
def BushuevMembers : Set ℕ :=
  { n | ∃ m tail, IsBushuevWitness m n tail }

theorem bushuevMembers_subset_seq : BushuevMembers ⊆ seq := by
  intro n hn
  obtain ⟨m, tail, hm, hflat, hblocks, hcost, r, rfl⟩ := hn
  have hpositive : 0 < m := lt_of_lt_of_le threshold_pos hm
  exact member_of_final_block hpositive hflat hblocks hcost

/-- The Bushuev construction, named as a construction of block factorions. -/
def bushuevConstruction : NamedConstruction where
  name := "Bushuev"
  members := BushuevMembers
  subset_seq := bushuevMembers_subset_seq

theorem bushuev_member_above (bound : ℕ) :
    ∃ n > bound, n ∈ BushuevMembers := by
  let m := factorialConstructionThreshold + bound + 1
  have hm : factorialConstructionThreshold ≤ m := by omega
  obtain ⟨r, tail, -, hflat, hblocks, hcost⟩ := constructed_above_threshold hm
  have hbound : bound < Nat.factorial m + r := by
    have hfac := Nat.self_le_factorial m
    have hmb : bound < m := by omega
    omega
  exact ⟨Nat.factorial m + r, hbound, m, tail, hm, hflat, hblocks, hcost, r, rfl⟩

/-- The Bushuev construction produces infinitely many members. -/
theorem bushuevMembers_infinite : BushuevMembers.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨bound, hbound⟩
  obtain ⟨n, hn, hmem⟩ := bushuev_member_above bound
  exact (not_le_of_gt hn) (hbound hmem)

theorem bushuevConstruction_infinite : bushuevConstruction.Infinite :=
  bushuevMembers_infinite

theorem bushuev_trailing_largest {n : ℕ} (hn : n ∈ BushuevMembers) :
    n ∈ TrailingLargestMembers := by
  obtain ⟨m, tail, hm, hflat, hblocks, hcost, r, rfl⟩ := hn
  have hpositive : 0 < m := lt_of_lt_of_le threshold_pos hm
  have hm99 : 99 < m := lt_of_lt_of_le threshold_gt_ninety_nine hm
  refine ⟨reverseBlockOrder (Nat.digits 10 m :: tail),
    constructed_truncation hpositive hflat hblocks, ?_,
    constructed_trailing_largest hm99 hflat hblocks⟩
  rw [truncationSum_reverseBlockOrder, hcost]

theorem bushuevMembers_subset_trailing : BushuevMembers ⊆ TrailingLargestMembers :=
  fun _ hn => bushuev_trailing_largest hn

end BlockFactorion
