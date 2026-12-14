import Project.Workspace.MiddlePivot.Tree
import Project.Workspace.Common.Examples
import Project.Workspace.Common.Membership

/-!
# Centered pivots
-/

namespace A182478

/-- The largest block sits in the middle, with equally many blocks on each side. -/
def CenteredPivot (bs : List (List ℕ)) : Prop :=
  ∃ i, HasMiddlePivot bs ∧ i = bs.length / 2 ∧
    (leftBlocks bs i).length = (rightBlocks bs i).length

theorem centeredPivot_A5 : CenteredPivot exampleBlocksA5 := by
  refine ⟨6, hasMiddlePivot_A5, by decide, by decide⟩

end A182478
