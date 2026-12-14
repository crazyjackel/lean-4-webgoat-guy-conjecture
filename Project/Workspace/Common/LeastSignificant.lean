import Project.Workspace.Common.Membership
import Project.Workspace.Common.Examples
import Project.Workspace.Common.Modular
import Project.Workspace.Common.FactorialCompare
import Project.Workspace.Factorion.Basic
import Project.Workspace.CenteredPivot.Basic
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Least-significant witnesses for A182478

A witness written least significant digit first becomes a project witness after
each block is reversed and the block list is reversed. The factorial sum is
unchanged, and the flattened digits become `decimalDigits n`.
-/

namespace A182478

/-- Factorial sum of blocks written least significant digit first. -/
def leastSignificantCost (blocks : List (List ℕ)) : ℕ :=
  (blocks.map fun block => Nat.factorial (Nat.ofDigits 10 block)).sum

/-- Reverse each block and reverse the block list. -/
def reverseBlockOrder (blocks : List (List ℕ)) : List (List ℕ) :=
  (blocks.map List.reverse).reverse

theorem flatten_reverseBlockOrder (blocks : List (List ℕ)) :
    (reverseBlockOrder blocks).flatten = blocks.flatten.reverse := by
  induction blocks with
  | nil => simp [reverseBlockOrder]
  | cons b bs ih =>
    have hmap :
        reverseBlockOrder (b :: bs) =
          reverseBlockOrder bs ++ [b.reverse] := by
      simp [reverseBlockOrder, List.map_cons, List.reverse_cons]
    rw [hmap, List.flatten_append, ih]
    simp [List.flatten_cons, List.reverse_append]

theorem blockValue_reverse (b : List ℕ) :
    blockValue b.reverse = Nat.ofDigits 10 b := by
  simp [blockValue]

theorem blockFactorial_reverse (b : List ℕ) :
    blockFactorial b.reverse = Nat.factorial (Nat.ofDigits 10 b) := by
  simp [blockFactorial, blockValue_reverse]

theorem sum_map_reverse_blocks (blocks : List (List ℕ)) :
    ((blocks.map List.reverse).map blockFactorial).sum = leastSignificantCost blocks := by
  induction blocks with
  | nil => simp [leastSignificantCost]
  | cons b bs ih =>
    simp only [List.map_cons, List.map_map, List.sum_cons, leastSignificantCost,
      blockFactorial_reverse] at ih ⊢
    exact congrArg (fun s => Nat.factorial (Nat.ofDigits 10 b) + s) ih

theorem sum_map_reverse_list {α : Type*} (f : α → ℕ) (l : List α) :
    (l.reverse.map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, ih]
    omega

theorem truncationSum_reverseBlockOrder (blocks : List (List ℕ)) :
    truncationSum (reverseBlockOrder blocks) = leastSignificantCost blocks := by
  unfold truncationSum reverseBlockOrder
  rw [sum_map_reverse_list, sum_map_reverse_blocks]

theorem mem_flatten_of_mem {blocks : List (List ℕ)} {b : List ℕ} {d : ℕ}
    (hb : b ∈ blocks) (hd : d ∈ b) : d ∈ blocks.flatten := by
  induction blocks with
  | nil => cases hb
  | cons c cs ih =>
    simp only [List.mem_cons] at hb
    simp only [List.flatten_cons, List.mem_append]
    rcases hb with rfl | hb
    · exact Or.inl hd
    · exact Or.inr (ih hb)

theorem reverseBlockOrder_eq_nil {blocks : List (List ℕ)}
    (h : reverseBlockOrder blocks = []) : blocks = [] := by
  have hlen : (reverseBlockOrder blocks).length = blocks.length := by
    simp [reverseBlockOrder]
  have : blocks.length = 0 := by
    simpa [h] using hlen.symm
  exact List.length_eq_zero_iff.mp this

theorem mem_reverseBlockOrder {blocks : List (List ℕ)} {b : List ℕ}
    (hb : b ∈ reverseBlockOrder blocks) : b.reverse ∈ blocks := by
  have hb' : b ∈ (blocks.map List.reverse).reverse := hb
  have hb'' : b ∈ blocks.map List.reverse := by
    simpa using hb'
  obtain ⟨c, hc, hcb⟩ := List.mem_map.mp hb''
  have : b.reverse = c := by
    rw [← hcb, List.reverse_reverse]
  simpa [this] using hc

theorem isMember_of_leastSignificant {n : ℕ} {blocks : List (List ℕ)}
    (hn : 0 < n)
    (hflat : blocks.flatten = Nat.digits 10 n)
    (hne : ∀ b ∈ blocks, b ≠ [])
    (hcost : leastSignificantCost blocks = n) :
    IsMember n := by
  refine ⟨reverseBlockOrder blocks, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro hnil
      have hblocks : blocks = [] := reverseBlockOrder_eq_nil hnil
      have hdigits : Nat.digits 10 n = [] := by
        simpa [hblocks] using hflat.symm
      exact (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn)) hdigits
    · intro b hb
      have horig : b.reverse ∈ blocks := mem_reverseBlockOrder hb
      refine ⟨?_, ?_⟩
      · intro hnil
        have : b.reverse = [] := by
          simpa using congrArg List.reverse hnil
        exact hne b.reverse horig this
      · intro d hd
        have hd' : d ∈ b.reverse := by
          simpa using hd
        have hmem : d ∈ blocks.flatten := mem_flatten_of_mem horig hd'
        have hdig : d ∈ Nat.digits 10 n := by
          simpa [hflat] using hmem
        exact Nat.digits_lt_base (by decide : 1 < 10) hdig
    · rw [flatten_reverseBlockOrder, hflat]
      rfl
  · rw [truncationSum_reverseBlockOrder, hcost]

end A182478
