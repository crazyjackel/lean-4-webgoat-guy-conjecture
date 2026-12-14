import Project.Workspace.Edge.Link
import Project.Workspace.TrailingLargest.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Single-block members
-/

namespace A182478

/-- Members whose witnessing truncation is a single block. -/
def SingleBlockMembers : Set ℕ :=
  { n | ∃ b, IsTruncation n [b] ∧ truncationSum [b] = n }

theorem singleBlock_mem_leading {n : ℕ} (hn : n ∈ SingleBlockMembers) :
    n ∈ LeadingLargestMembers := by
  obtain ⟨b, hT, hS⟩ := hn
  exact ⟨[b], hT, hS, leadingIsLargest_singleton b⟩

theorem singleBlock_mem_trailing {n : ℕ} (hn : n ∈ SingleBlockMembers) :
    n ∈ TrailingLargestMembers := by
  obtain ⟨b, hT, hS⟩ := hn
  exact ⟨[b], hT, hS, trailingIsLargest_singleton b⟩

theorem singleBlock_ne_zero {n : ℕ} (hn : n ∈ SingleBlockMembers) : n ≠ 0 := by
  obtain ⟨b, hT, _⟩ := hn
  intro hz
  have hflat : b = decimalDigits n := by
    simpa using hT.2.2
  have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
  have : decimalDigits n = [] := by simp [hz, decimalDigits]
  exact hbne (hflat.trans this)

theorem singleBlock_eq_one_or_two {n : ℕ} (hn : n ∈ SingleBlockMembers) :
    n = 1 ∨ n = 2 := by
  obtain ⟨b, hT, hS⟩ := hn
  have hle : blockValue b ≤ 2 :=
    trailing_value_le_two_of_single_block hT hS rfl
  have hnfac : n = Nat.factorial (blockValue b) := by
    simpa [truncationSum, blockFactorial] using hS.symm
  have hmod : blockValue b = n % 10 ^ b.length :=
    trailing_value_eq_mod (init := []) hT
  have hlen : b.length = digitLength n := by
    have hflat : b = decimalDigits n := by
      simpa using hT.2.2
    simp [digitLength, hflat]
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hnT : n = blockValue b := by
    have : n % 10 ^ digitLength n = n := Nat.mod_eq_of_lt hnlt
    simpa [hlen, this] using hmod.symm
  have hval : blockValue b = 1 ∨ blockValue b = 2 := by
    have hfac : blockValue b = Nat.factorial (blockValue b) := hnT.symm.trans hnfac
    interval_cases blockValue b
    · have : Nat.factorial 0 = 1 := rfl
      omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hval with h1 | h2
  · left
    rw [hnT, h1]
  · right
    rw [hnT, h2]

theorem singleBlockMembers_finite : SingleBlockMembers.Finite := by
  refine Set.Finite.subset ((Set.finite_singleton 2).insert 1) ?_
  intro n hn
  have := singleBlock_eq_one_or_two hn
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this

theorem singleBlockMembers_subset_leading :
    SingleBlockMembers ⊆ LeadingLargestMembers :=
  fun _ hn => singleBlock_mem_leading hn

theorem singleBlockMembers_subset_trailing :
    SingleBlockMembers ⊆ TrailingLargestMembers :=
  fun _ hn => singleBlock_mem_trailing hn

end A182478
