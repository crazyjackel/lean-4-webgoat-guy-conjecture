import Project.Workspace.Common.Membership
import Project.Generalization.Concatenation.Questions

/-!
# Named constructions of block factorions

A named construction is a set of members of `S(factorial, +, 10)` together with
the witness shape that generates them. The general interface lives in
`Concatenation.NamedConstruction`. This module specializes it to A182478.
-/

namespace BlockFactorion

/-- A named construction of A182478 members. -/
abbrev NamedConstruction := Concatenation.NamedConstruction A182478.seq

end BlockFactorion
