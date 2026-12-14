import Project.Workspace.Common.Membership
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Block and digit reversal
-/

namespace A182478

/-- Reverse the order of the blocks. -/
def blockOrderReverse (bs : List (List ℕ)) : List (List ℕ) :=
  bs.reverse

/-- Reverse the digits inside each block and reverse the block order. -/
def digitReversedBlocks (bs : List (List ℕ)) : List (List ℕ) :=
  (bs.reverse).map List.reverse

/-- The number written by the reversed decimal digits of `n`. -/
def digitReversal (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (decimalDigits n)

theorem sum_nat_reverse (l : List ℕ) : l.reverse.sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.sum_append, ih]
    simp [Nat.add_comm]

theorem truncationSum_blockOrderReverse (bs : List (List ℕ)) :
    truncationSum (blockOrderReverse bs) = truncationSum bs := by
  simp [truncationSum, blockOrderReverse, List.map_reverse]

end A182478
