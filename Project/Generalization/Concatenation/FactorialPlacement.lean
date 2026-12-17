import Project.Generalization.Concatenation.Factorial
import Project.Generalization.Concatenation.Placement
import Project.Workspace.Edge.Smallest
import Project.Workspace.Factorion.OneDigit
import Project.Workspace.Palindromic.Basic

/-!
# Factorial-addition placement

The placement decisions for `factorialAddition` agree with the A182478
predicates. Comparison by unary image is comparison by block factorial.
-/

namespace Concatenation

theorem weight_factorial (b : List ℕ) :
    weight factorialAddition b = A182478.blockFactorial b := by
  simp [weight, factorialAddition, blockValue, A182478.blockFactorial, A182478.blockValue]

theorem leadingLargest_factorial (blocks : List (List ℕ)) :
    LeadingLargest factorialAddition blocks ↔ A182478.LeadingIsLargest blocks := by
  cases blocks with
  | nil => simp [LeadingLargest, A182478.LeadingIsLargest]
  | cons _ _ => simp [LeadingLargest, A182478.LeadingIsLargest, weight_factorial]

theorem trailingLargest_factorial (blocks : List (List ℕ)) :
    TrailingLargest factorialAddition blocks ↔ A182478.TrailingIsLargest blocks := by
  unfold TrailingLargest A182478.TrailingIsLargest
  cases blocks.reverse <;> simp [weight_factorial]

theorem middleLargest_factorial (blocks : List (List ℕ)) :
    MiddleLargest factorialAddition blocks ↔ A182478.HasMiddlePivot blocks := by
  simp [MiddleLargest, A182478.HasMiddlePivot, weight_factorial]

theorem leadingSmallest_factorial (blocks : List (List ℕ)) :
    LeadingSmallest factorialAddition blocks ↔ A182478.LeadingIsSmallest blocks := by
  cases blocks with
  | nil => simp [LeadingSmallest, A182478.LeadingIsSmallest]
  | cons _ _ => simp [LeadingSmallest, A182478.LeadingIsSmallest, weight_factorial]

theorem trailingSmallest_factorial (blocks : List (List ℕ)) :
    TrailingSmallest factorialAddition blocks ↔ A182478.TrailingIsSmallest blocks := by
  unfold TrailingSmallest A182478.TrailingIsSmallest
  cases blocks.reverse <;> simp [weight_factorial]

theorem singleDigitBlocks_factorial (blocks : List (List ℕ)) :
    SingleDigitBlocks blocks ↔ A182478.OneDigitBlocks blocks := by
  unfold SingleDigitBlocks A182478.OneDigitBlocks
  rfl

theorem leadingLargestMembers_factorial :
    leadingLargestMembers factorialAddition = A182478.LeadingLargestMembers := by
  ext n
  constructor
  · rintro ⟨blocks, hW, hL⟩
    rcases (isWitness_factorial (blocks := blocks) (n := n)).mp hW with ⟨hT, hS⟩
    exact ⟨blocks, hT, hS, (leadingLargest_factorial blocks).mp hL⟩
  · rintro ⟨blocks, hT, hS, hL⟩
    exact ⟨blocks, (isWitness_factorial).mpr ⟨hT, hS⟩, (leadingLargest_factorial blocks).mpr hL⟩

theorem trailingLargestMembers_factorial :
    trailingLargestMembers factorialAddition = A182478.TrailingLargestMembers := by
  ext n
  constructor
  · rintro ⟨blocks, hW, hL⟩
    rcases (isWitness_factorial (blocks := blocks) (n := n)).mp hW with ⟨hT, hS⟩
    exact ⟨blocks, hT, hS, (trailingLargest_factorial blocks).mp hL⟩
  · rintro ⟨blocks, hT, hS, hL⟩
    exact ⟨blocks, (isWitness_factorial).mpr ⟨hT, hS⟩, (trailingLargest_factorial blocks).mpr hL⟩

theorem middleLargestMembers_factorial :
    middleLargestMembers factorialAddition = A182478.MiddlePivotMembers := by
  ext n
  constructor
  · rintro ⟨blocks, hW, hL⟩
    rcases (isWitness_factorial (blocks := blocks) (n := n)).mp hW with ⟨hT, hS⟩
    exact ⟨blocks, hT, hS, (middleLargest_factorial blocks).mp hL⟩
  · rintro ⟨blocks, hT, hS, hL⟩
    exact ⟨blocks, (isWitness_factorial).mpr ⟨hT, hS⟩, (middleLargest_factorial blocks).mpr hL⟩

theorem leadingSmallestMembers_factorial :
    leadingSmallestMembers factorialAddition = A182478.LeadingSmallestMembers := by
  ext n
  constructor
  · rintro ⟨blocks, hW, hL⟩
    rcases (isWitness_factorial (blocks := blocks) (n := n)).mp hW with ⟨hT, hS⟩
    exact ⟨blocks, hT, hS, (leadingSmallest_factorial blocks).mp hL⟩
  · rintro ⟨blocks, hT, hS, hL⟩
    exact ⟨blocks, (isWitness_factorial).mpr ⟨hT, hS⟩, (leadingSmallest_factorial blocks).mpr hL⟩

theorem trailingSmallestMembers_factorial :
    trailingSmallestMembers factorialAddition = A182478.TrailingSmallestMembers := by
  ext n
  constructor
  · rintro ⟨blocks, hW, hL⟩
    rcases (isWitness_factorial (blocks := blocks) (n := n)).mp hW with ⟨hT, hS⟩
    exact ⟨blocks, hT, hS, (trailingSmallest_factorial blocks).mp hL⟩
  · rintro ⟨blocks, hT, hS, hL⟩
    exact ⟨blocks, (isWitness_factorial).mpr ⟨hT, hS⟩, (trailingSmallest_factorial blocks).mpr hL⟩

theorem singleDigitBlockMembers_factorial :
    singleDigitBlockMembers factorialAddition = A182478.OneDigitBlockMembers := by
  ext n
  constructor
  · rintro ⟨blocks, hW, hL⟩
    rcases (isWitness_factorial (blocks := blocks) (n := n)).mp hW with ⟨hT, hS⟩
    exact ⟨blocks, hT, hS, (singleDigitBlocks_factorial blocks).mp hL⟩
  · rintro ⟨blocks, hT, hS, hL⟩
    exact ⟨blocks, (isWitness_factorial).mpr ⟨hT, hS⟩, (singleDigitBlocks_factorial blocks).mpr hL⟩

/-- A factorial-addition member is palindromic exactly when its decimal digits are. -/
theorem palindromicMembers_factorial {n : ℕ} (hn : A182478.IsMember n) :
    n ∈ palindromicMembers factorialAddition ↔
      A182478.decimalDigits n = (A182478.decimalDigits n).reverse := by
  have hmem : n ∈ membership factorialAddition := by
    rw [factorialAddition_membership]
    simpa [A182478.seq] using hn
  rw [palindromicMembers_iff]
  constructor
  · rintro ⟨_, hdig⟩
    simpa [IsPalindromicDigits, factorialAddition, A182478.decimalDigits] using hdig
  · intro hpal
    exact ⟨hmem, by
      simpa [IsPalindromicDigits, factorialAddition, A182478.decimalDigits] using hpal⟩

/-- Digit reversal agrees with the digit-string palindrome for a member. -/
theorem palindromicMembers_iff_digitReversal {n : ℕ} (hn : A182478.IsMember n) :
    n ∈ palindromicMembers factorialAddition ↔ A182478.digitReversal n = n := by
  rw [palindromicMembers_factorial hn]
  constructor
  · intro hpal
    have hrev : (Nat.digits 10 n).reverse = Nat.digits 10 n := by
      simpa [A182478.decimalDigits] using hpal
    calc
      A182478.digitReversal n = Nat.ofDigits 10 (A182478.decimalDigits n) := rfl
      _ = Nat.ofDigits 10 ((Nat.digits 10 n).reverse) := rfl
      _ = Nat.ofDigits 10 (Nat.digits 10 n) := by rw [hrev]
      _ = n := Nat.ofDigits_digits 10 n
  · intro hrev
    exact A182478.palindrome_digits (A182478.member_ne_zero hn) hrev

end Concatenation
