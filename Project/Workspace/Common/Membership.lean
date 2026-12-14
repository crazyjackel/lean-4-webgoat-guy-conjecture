import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Membership for block factorions

Decimal digits, blocks, truncations, and the set of A182478 members.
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


/-- If `L!` dominates, `n` lies in a multiple window of that factorial. -/
def DominantLargestFactorial (n m L : ℕ) : Prop :=
  m * Nat.factorial L ≤ n ∧ n < (m + 1) * Nat.factorial L

/-- Only finitely many multiples of `L!` can occur below a fixed bound. -/
theorem finite_multiples_below (L bound : ℕ) : { m : ℕ | m * Nat.factorial L ≤ bound }.Finite := by
  refine Set.Finite.subset (Set.finite_le_nat bound) ?_
  intro m hm
  have hpos : 0 < Nat.factorial L := Nat.factorial_pos L
  exact le_trans (Nat.le_mul_of_pos_right m hpos) hm


/-- Some block value is repeated across a pivot. -/
def HasRepeatedFactorialsAcrossPivot (bs : List (List ℕ)) (i : ℕ) : Prop :=
  ∃ b ∈ leftBlocks bs i, ∃ c ∈ rightBlocks bs i, blockValue b = blockValue c

/-- A next-highest pivot among the non-maximal blocks. -/
def NextHighestPivot (bs : List (List ℕ)) (i j : ℕ) : Prop :=
  IsPivotIndex bs i ∧ i ≠ j ∧
    ∃ hj : j < bs.length,
      ∀ k (hk : k < bs.length), k ≠ i → blockFactorial bs[k] ≤ blockFactorial bs[j]


end A182478
