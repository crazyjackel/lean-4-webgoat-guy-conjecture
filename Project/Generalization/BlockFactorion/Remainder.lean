import Project.Generalization.BlockFactorion.Questions
import Project.Generalization.BlockFactorion.Bushuev
import Project.Generalization.BlockFactorion.Classes.Factorion
import Project.Generalization.BlockFactorion.Classes.SingleBlock
import Project.Generalization.BlockFactorion.Classes.SmallValue
import Project.Generalization.BlockFactorion.Classes.LeadingLargest
import Project.Generalization.BlockFactorion.Classes.TrailingLargest
import Project.Generalization.BlockFactorion.Classes.MiddlePivot
import Project.Generalization.BlockFactorion.Classes.CenteredPivot
import Project.Generalization.BlockFactorion.Classes.Palindromic
import Project.Generalization.BlockFactorion.Classes.BidirectionalPivot

/-!
# Remainder after the Bushuev construction

A member remains after the Bushuev construction when it has no Bushuev witness.
A remaining member may still belong to more than one other construction.
-/

namespace BlockFactorion

open A182478

/-- Members that have no Bushuev witness. -/
def NonBushuevMembers : Set ℕ :=
  RemainderAfter BushuevMembers

/-- Leading-largest members outside the Bushuev construction. -/
def LeadingLargestOutsideBushuev : Set ℕ :=
  LeadingLargestConstructionMembers \ BushuevMembers

/-- Middle-pivot members outside both edge classes and outside the Bushuev construction. -/
def MiddlePivotOutsideBushuev : Set ℕ :=
  MiddlePivotOutsideEdges \ BushuevMembers

/-- Palindromic members outside the Bushuev construction. -/
def PalindromicOutsideBushuev : Set ℕ :=
  PalindromicConstructionMembers \ BushuevMembers

/-- Centered-pivot members outside the Bushuev construction. -/
def CenteredPivotOutsideBushuev : Set ℕ :=
  CenteredPivotMembers \ BushuevMembers

/-- The remaining candidates that can still be infinite after the Bushuev
construction is excluded. -/
def RemainingInfiniteCandidates : List (Set ℕ) :=
  [ LeadingLargestOutsideBushuev
  , TrailingLargestOutsideBushuev
  , MiddlePivotOutsideBushuev
  , PalindromicOutsideBushuev
  , CenteredPivotOutsideBushuev
  ]

end BlockFactorion
