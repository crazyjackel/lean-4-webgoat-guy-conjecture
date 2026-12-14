import Project.BlockFactorion.Construction

/-!
# Central questions for block factorions

Infinitude of A182478 is already proved. The remaining goal is to characterize
the constructions that generate block factorions, and to decide which infinite
constructions remain after the Bushuev construction is excluded.
-/

namespace BlockFactorion

/-- Every member belongs to at least one construction from a given list. -/
def CoveredBy (constructions : List NamedConstruction) : Prop :=
  ∀ n ∈ A182478.seq, ∃ c ∈ constructions, n ∈ c.members

/-- Each listed construction is finite or infinite. -/
def ClassifiedByFiniteness (constructions : List NamedConstruction) : Prop :=
  ∀ c ∈ constructions, c.Finite ∨ c.Infinite

/-- After a construction is excluded, the remaining members are those outside it. -/
def RemainderAfter (excluded : Set ℕ) : Set ℕ :=
  A182478.seq \ excluded

/-- The remaining members after an exclusion are infinite. -/
def RemainderInfinite (excluded : Set ℕ) : Prop :=
  (RemainderAfter excluded).Infinite

/-- A remaining construction is infinite outside the excluded family. -/
def InfiniteOutside (members excluded : Set ℕ) : Prop :=
  (members \ excluded).Infinite

end BlockFactorion
