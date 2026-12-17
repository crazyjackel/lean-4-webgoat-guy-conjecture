import Project.Generalization.BlockFactorion.Construction

/-!
# Central questions for block factorions

Infinitude of A182478 is already proved. The remaining goal is to characterize
the constructions that generate members of `S(factorial, +, 10)`, and to decide
which infinite constructions remain after the Bushuev construction is excluded.
These statements are the factorial-addition case of the questions in
`Concatenation`.
-/

namespace BlockFactorion

/-- Every member belongs to at least one construction from a given list. -/
abbrev CoveredBy (constructions : List NamedConstruction) : Prop :=
  Concatenation.CoveredBy constructions

/-- Each listed construction is finite or infinite. -/
abbrev ClassifiedByFiniteness (constructions : List NamedConstruction) : Prop :=
  Concatenation.ClassifiedByFiniteness constructions

/-- After a construction is excluded, the remaining members are those outside it. -/
abbrev RemainderAfter (excluded : Set ℕ) : Set ℕ :=
  Concatenation.RemainderAfter A182478.seq excluded

/-- The remaining members after an exclusion are infinite. -/
abbrev RemainderInfinite (excluded : Set ℕ) : Prop :=
  Concatenation.RemainderInfinite A182478.seq excluded

/-- A remaining construction is infinite outside the excluded family. -/
abbrev InfiniteOutside (members excluded : Set ℕ) : Prop :=
  Concatenation.InfiniteOutside members excluded

end BlockFactorion
