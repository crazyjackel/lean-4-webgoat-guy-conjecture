import Project.Workspace.Factorion.Basic
import Project.Workspace.Common.Membership

/-!
# Known block-factorion examples
-/

namespace A182478


theorem mem_one : IsMember 1 := by
  refine isMember_of_truncation (bs := [[1]]) ?_ ?_
  · refine ⟨by decide, ?_, ?_⟩
    · intro b hb
      simp at hb
      subst hb
      exact ⟨by decide, by decide⟩
    · decide
  · decide

theorem mem_two : IsMember 2 := by
  refine isMember_of_truncation (bs := [[2]]) ?_ ?_
  · refine ⟨by decide, ?_, ?_⟩
    · intro b hb
      simp at hb
      subst hb
      exact ⟨by decide, by decide⟩
    · decide
  · decide

theorem mem_145 : IsMember 145 := by
  refine isMember_of_truncation (bs := [[1], [4], [5]]) ?_ ?_
  · refine ⟨by decide, ?_, ?_⟩
    · intro b hb
      simp at hb
      rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · decide
  · decide

theorem trailing_largest_145 : TrailingIsLargest [[1], [4], [5]] := by
  intro c hc
  simp at hc
  rcases hc with rfl | rfl <;> decide

theorem mem_40585 : IsMember 40585 := by
  refine isMember_of_truncation (bs := [[4], [0], [5], [8], [5]]) ?_ ?_
  · refine ⟨by decide, ?_, ?_⟩
    · intro b hb
      simp at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · decide
  · decide

def exampleBlocksA5 : List (List ℕ) :=
  [[6], [4], [0, 2], [3], [7], [4], [1, 8], [4], [7], [4], [1, 2], [2], [6]]

theorem mem_6402374184741226 : IsMember 6402374184741226 := by
  refine isMember_of_truncation (bs := exampleBlocksA5) ?_ ?_
  · refine ⟨by decide, ?_, ?_⟩
    · intro b hb
      simp [exampleBlocksA5] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact ⟨by decide, by decide⟩
    · decide
  · native_decide

theorem example_145_mod10 :
    truncationSum [[1], [4], [5]] % 10 = 145 % 10 := by
  decide

theorem factorion_one : IsFactorion 1 := by
  constructor
  · decide
  · decide

theorem factorion_two : IsFactorion 2 := by
  constructor
  · decide
  · decide

theorem factorion_145 : IsFactorion 145 := by
  constructor
  · decide
  · decide

theorem factorion_40585 : IsFactorion 40585 := by
  constructor
  · decide
  · decide


end A182478
