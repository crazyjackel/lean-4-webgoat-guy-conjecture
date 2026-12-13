import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# OEIS A182478

Numbers whose decimal digits can be split into contiguous blocks so that the
sum of the factorials of those blocks equals the number.
-/

namespace A182478

/-- Decimal digits of `n`, most significant digit first. -/
def decimalDigits (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

/-- A block is a nonempty list of decimal digits. Internal leading zeros are allowed. -/
def IsBlock (b : List ℕ) : Prop :=
  b ≠ [] ∧ ∀ d ∈ b, d < 10

/-- Value of a digit block written most-significant digit first. -/
def blockValue (b : List ℕ) : ℕ :=
  Nat.ofDigits 10 b.reverse

/-- Factorial of a block value. -/
def blockFactorial (b : List ℕ) : ℕ :=
  Nat.factorial (blockValue b)

/-- `bs` is a truncation of `n` into contiguous decimal blocks. -/
def IsTruncation (n : ℕ) (bs : List (List ℕ)) : Prop :=
  bs ≠ [] ∧ (∀ b ∈ bs, IsBlock b) ∧ bs.flatten = decimalDigits n

/-- Sum of the factorials of the block values. -/
def truncationSum (bs : List (List ℕ)) : ℕ :=
  (bs.map blockFactorial).sum

/-- `n` belongs to A182478. -/
def IsMember (n : ℕ) : Prop :=
  ∃ bs, IsTruncation n bs ∧ truncationSum bs = n

/-- The set of A182478 members. -/
def seq : Set ℕ :=
  { n | IsMember n }

/-- A182478 is a finite sequence. -/
def FiniteSequence : Prop :=
  seq.Finite

/-- A182478 is an infinite sequence. -/
def InfiniteSequence : Prop :=
  seq.Infinite

/-- The set of A182478 members is finite or infinite. -/
theorem finite_or_infinite : seq.Finite ∨ seq.Infinite := by
  by_cases h : seq.Finite
  · exact Or.inl h
  · exact Or.inr h

theorem isMember_of_truncation {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n) : IsMember n :=
  ⟨bs, hT, hS⟩

/-- One-digit blocks of `n`, used for ordinary factorions. -/
def digitBlocks (n : ℕ) : List (List ℕ) :=
  (decimalDigits n).map fun d => [d]

/-- `n` equals the sum of the factorials of its decimal digits. -/
def IsFactorion (n : ℕ) : Prop :=
  decimalDigits n ≠ [] ∧ truncationSum (digitBlocks n) = n

theorem flatten_map_singleton (l : List ℕ) : (l.map fun d => [d]).flatten = l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp [ih]

theorem flatten_digitBlocks (n : ℕ) : (digitBlocks n).flatten = decimalDigits n :=
  flatten_map_singleton (decimalDigits n)

theorem factorion_mem {n : ℕ} (h : IsFactorion n) : IsMember n := by
  refine ⟨digitBlocks n, ?_, h.2⟩
  refine ⟨?_, ?_, flatten_digitBlocks n⟩
  · intro hnil
    apply h.1
    have hflat : decimalDigits n = (digitBlocks n).flatten := (flatten_digitBlocks n).symm
    simpa [hnil] using hflat
  · intro b hb
    simp [digitBlocks] at hb
    obtain ⟨digit, hdigit, hbdigit⟩ := hb
    subst hbdigit
    refine ⟨by simp, ?_⟩
    intro x hx
    have hxeq : x = digit := by simpa using hx
    rw [hxeq]
    have hmem : digit ∈ Nat.digits 10 n := by
      simpa [decimalDigits] using hdigit
    exact Nat.digits_lt_base (by decide : 1 < 10) hmem

/-- The leading block has maximal factorial among the blocks. -/
def LeadingIsLargest (bs : List (List ℕ)) : Prop :=
  match bs with
  | [] => False
  | b :: rest => ∀ c ∈ rest, blockFactorial c ≤ blockFactorial b

/-- The trailing block has maximal factorial among the blocks. -/
def TrailingIsLargest (bs : List (List ℕ)) : Prop :=
  match bs.reverse with
  | [] => False
  | b :: rest => ∀ c ∈ rest, blockFactorial c ≤ blockFactorial b

/-- Some interior block has maximal factorial. -/
def HasMiddlePivot (bs : List (List ℕ)) : Prop :=
  ∃ i : Fin bs.length,
    0 < i.val ∧ i.val + 1 < bs.length ∧
      ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i]

def LeadingLargestMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ LeadingIsLargest bs }

def TrailingLargestMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ TrailingIsLargest bs }

def MiddlePivotMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ HasMiddlePivot bs }

/-- Sub-conjecture: only finitely many members have a leading largest block. -/
def LeadingLargestFinite : Prop :=
  LeadingLargestMembers.Finite

/-- Sub-conjecture: only finitely many members have a trailing largest block. -/
def TrailingLargestFinite : Prop :=
  TrailingLargestMembers.Finite

/-- If the sequence is infinite and the edge classes are finite, the remainder is infinite. -/
def InfiniteRemainder : Prop :=
  seq.Infinite → LeadingLargestFinite → TrailingLargestFinite →
    (seq \ (LeadingLargestMembers ∪ TrailingLargestMembers)).Infinite

/-- Members outside the leading and trailing classes have a middle pivot. -/
def RemainingAreMiddlePivot : Prop :=
  ∀ n ∈ seq, n ∉ LeadingLargestMembers → n ∉ TrailingLargestMembers → n ∈ MiddlePivotMembers

def leftBlocks (bs : List (List ℕ)) (i : ℕ) : List (List ℕ) :=
  bs.take i

def rightBlocks (bs : List (List ℕ)) (i : ℕ) : List (List ℕ) :=
  bs.drop (i + 1)

/-- Upper and lower bounds on block values in a side set. -/
def SideSetBound (side : List (List ℕ)) (lo hi : ℕ) : Prop :=
  ∀ b ∈ side, lo ≤ blockValue b ∧ blockValue b ≤ hi

/-- Upper and lower bounds on block lengths in a side set. -/
def SideSetLengthBound (side : List (List ℕ)) (lo hi : ℕ) : Prop :=
  ∀ b ∈ side, lo ≤ b.length ∧ b.length ≤ hi

/-- A member has a middle-pivot truncation whose left or right side has size `k`. -/
def HasAdmissibleSideSize (n k : ℕ) : Prop :=
  ∃ bs i,
    IsTruncation n bs ∧ truncationSum bs = n ∧ HasMiddlePivot bs ∧
      ((leftBlocks bs i).length = k ∨ (rightBlocks bs i).length = k)

def admissibleSizes : Set ℕ :=
  { k | ∃ n, IsMember n ∧ HasAdmissibleSideSize n k }

def InfinitelyManyAdmissibleSizes : Prop :=
  admissibleSizes.Infinite

def FinitelyManyAdmissibleSizes : Prop :=
  admissibleSizes.Finite

/-- Infinitely many admissible side-set sizes imply infinitely many members. -/
def InfiniteOfInfinitelyManySizes : Prop :=
  InfinitelyManyAdmissibleSizes → InfiniteSequence

/-- Finitely many admissible sizes, each with finitely many members, imply finiteness. -/
def FiniteOfFinitelyManySizes : Prop :=
  FinitelyManyAdmissibleSizes →
    (∀ k, { n | IsMember n ∧ HasAdmissibleSideSize n k }.Finite) →
      FiniteSequence

def largestFactorial (bs : List (List ℕ)) : ℕ :=
  (bs.map blockFactorial).foldl max 0

def IsPivotIndex (bs : List (List ℕ)) (i : ℕ) : Prop :=
  ∃ h : i < bs.length, blockFactorial bs[i] = largestFactorial bs

/-- A second pivot of equal or smaller factorial size. -/
def HasSecondPivot (bs : List (List ℕ)) : Prop :=
  ∃ i j : ℕ,
    i ≠ j ∧ IsPivotIndex bs i ∧
      ∃ hj : j < bs.length,
        (∀ k (hk : k < bs.length), k ≠ i → blockFactorial bs[k] ≤ blockFactorial bs[j]) ∧
          blockFactorial bs[j] ≤ largestFactorial bs

/-- A pivot-tree step: a side set itself has a leading, trailing, or middle largest block. -/
def PivotTreeStep (bs : List (List ℕ)) : Prop :=
  ∃ i,
    HasMiddlePivot bs ∧
      (LeadingIsLargest (leftBlocks bs i) ∨ TrailingIsLargest (leftBlocks bs i) ∨
        HasMiddlePivot (leftBlocks bs i) ∨ LeadingIsLargest (rightBlocks bs i) ∨
        TrailingIsLargest (rightBlocks bs i) ∨ HasMiddlePivot (rightBlocks bs i))

theorem factorial_succ_eq (n : ℕ) : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
  Nat.factorial_succ n

/-- The gap between consecutive factorials grows. -/
theorem factorial_gap_grows {n : ℕ} (hn : 1 ≤ n) :
    Nat.factorial n - Nat.factorial (n - 1) ≤ Nat.factorial (n + 1) - Nat.factorial n := by
  have hnpos : 0 < n := hn
  have hpred : Nat.factorial n = n * Nat.factorial (n - 1) :=
    (Nat.mul_factorial_pred (Nat.ne_of_gt hnpos)).symm
  have hsucc : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
  have hgap1 : Nat.factorial n - Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 1) := by
    rw [hpred, Nat.mul_sub_right_distrib, Nat.one_mul]
  have hgap2 : Nat.factorial (n + 1) - Nat.factorial n = n * Nat.factorial n := by
    rw [hsucc, Nat.succ_mul, Nat.add_sub_cancel]
  rw [hgap1, hgap2, hpred]
  have hle : n - 1 ≤ n * n :=
    le_trans (Nat.sub_le n 1) (Nat.le_mul_of_pos_right n hnpos)
  calc
    (n - 1) * Nat.factorial (n - 1) ≤ (n * n) * Nat.factorial (n - 1) :=
      Nat.mul_le_mul_right _ hle
    _ = n * (n * Nat.factorial (n - 1)) := by rw [Nat.mul_assoc]

/-- If `L!` dominates, `n` lies in a multiple window of that factorial. -/
def DominantLargestFactorial (n m L : ℕ) : Prop :=
  m * Nat.factorial L ≤ n ∧ n < (m + 1) * Nat.factorial L

/-- Only finitely many multiples of `L!` can occur below a fixed bound. -/
theorem finite_multiples_below (L bound : ℕ) : { m : ℕ | m * Nat.factorial L ≤ bound }.Finite := by
  refine Set.Finite.subset (Set.finite_le_nat bound) ?_
  intro m hm
  have hpos : 0 < Nat.factorial L := Nat.factorial_pos L
  exact le_trans (Nat.le_mul_of_pos_right m hpos) hm

/-- The last digits of a truncation sum match the last digits of the number. -/
def ModularConstraint (n modulus : ℕ) (bs : List (List ℕ)) : Prop :=
  truncationSum bs % modulus = n % modulus

theorem modularConstraint_of_sum {n modulus : ℕ} {bs : List (List ℕ)}
    (h : truncationSum bs = n) : ModularConstraint n modulus bs := by
  simp [ModularConstraint, h]

/-- The largest block sits in the middle, with equally many blocks on each side. -/
def CenteredPivot (bs : List (List ℕ)) : Prop :=
  ∃ i, HasMiddlePivot bs ∧ i = bs.length / 2 ∧
    (leftBlocks bs i).length = (rightBlocks bs i).length

/-- Some block value is repeated across a pivot. -/
def HasRepeatedFactorialsAcrossPivot (bs : List (List ℕ)) (i : ℕ) : Prop :=
  ∃ b ∈ leftBlocks bs i, ∃ c ∈ rightBlocks bs i, blockValue b = blockValue c

/-- A next-highest pivot among the non-maximal blocks. -/
def NextHighestPivot (bs : List (List ℕ)) (i j : ℕ) : Prop :=
  IsPivotIndex bs i ∧ i ≠ j ∧
    ∃ hj : j < bs.length,
      ∀ k (hk : k < bs.length), k ≠ i → blockFactorial bs[k] ≤ blockFactorial bs[j]

/-! ### Known examples -/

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
