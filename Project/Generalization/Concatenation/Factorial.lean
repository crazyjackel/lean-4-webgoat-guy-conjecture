import Project.Workspace.Common.Membership
import Project.Generalization.Concatenation.Basic

/-!
# Factorial addition

A182478 is the concatenation problem whose unary operation is the factorial,
whose binary operation is addition, and whose base is `10`.
-/

namespace Concatenation

/-- The concatenation problem `S(factorial, +, 10)`. -/
def factorialAddition : Problem where
  base := 10
  base_ge := by decide
  unary := Nat.factorial
  combine := (· + ·)
  combine_comm := Nat.add_comm
  combine_assoc := Nat.add_assoc

theorem blockValue_factorial (b : List ℕ) :
    blockValue factorialAddition b = A182478.blockValue b :=
  rfl

theorem isBlock_factorial {b : List ℕ} :
    IsBlock factorialAddition b ↔ A182478.IsBlock b := by
  simp [IsBlock, IsDigit, factorialAddition, A182478.IsBlock]

/-- Folding addition recovers the sum of the unary images. -/
theorem foldl_add (v : ℕ) (vs : List ℕ) :
    vs.foldl (· + ·) v = v + vs.sum := by
  induction vs generalizing v with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    omega

theorem foldValues_factorial (blocks : List (List ℕ)) :
    foldValues factorialAddition (unaryImages factorialAddition blocks) =
      A182478.truncationSum blocks := by
  cases blocks with
  | nil => simp [foldValues, unaryImages, A182478.truncationSum]
  | cons b bs =>
    have hhead : factorialAddition.unary (blockValue factorialAddition b) =
        A182478.blockFactorial b := by
      simp [factorialAddition, blockValue, A182478.blockFactorial, A182478.blockValue]
    have htail :
        bs.map (fun c => factorialAddition.unary (blockValue factorialAddition c)) =
          bs.map A182478.blockFactorial := by
      apply List.map_congr_left
      intro c _
      simp [factorialAddition, blockValue, A182478.blockFactorial, A182478.blockValue]
    simp only [unaryImages, List.map_cons, foldValues, A182478.truncationSum, List.sum_cons]
    rw [hhead, htail]
    have hfold := foldl_add (A182478.blockFactorial b) (bs.map A182478.blockFactorial)
    simpa [factorialAddition] using hfold

theorem isWitness_factorial {n : ℕ} {blocks : List (List ℕ)} :
    IsWitness factorialAddition n blocks ↔
      A182478.IsTruncation n blocks ∧ A182478.truncationSum blocks = n := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_, ?_⟩, ?_⟩
    · intro b hb
      exact (isBlock_factorial).mp (h.2.1 b hb)
    · simpa [A182478.decimalDigits, factorialAddition] using h.2.2.1
    · rw [← foldValues_factorial]
      exact h.2.2.2
  · intro h
    refine ⟨h.1.1, ?_, ?_, ?_⟩
    · intro b hb
      exact (isBlock_factorial).mpr (h.1.2.1 b hb)
    · simpa [A182478.decimalDigits, factorialAddition] using h.1.2.2
    · rw [foldValues_factorial]
      exact h.2

/-- Membership for factorial addition is OEIS A182478. -/
theorem factorialAddition_membership :
    membership factorialAddition = A182478.seq := by
  ext n
  constructor
  · rintro ⟨blocks, h⟩
    exact A182478.isMember_of_truncation (isWitness_factorial.mp h).1
      (isWitness_factorial.mp h).2
  · intro hn
    obtain ⟨blocks, hT, hS⟩ := hn
    exact ⟨blocks, isWitness_factorial.mpr ⟨hT, hS⟩⟩

end Concatenation
