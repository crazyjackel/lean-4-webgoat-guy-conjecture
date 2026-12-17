import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-!
# Signed integer radices

A radix is an integer `s` with `|s| ≥ 2`. Digits lie in `0, …, |s| - 1`.
A digit string is evaluated by place values `s ^ i`, counting from the right.
An admissible block has nonnegative value. A weighted solution equals the sum
of the weights of the block values in an admissible partition.
-/

namespace RadixFactorion

/-- Absolute value of a signed radix, used as the digit bound. -/
def radixBase (s : ℤ) : ℕ :=
  s.natAbs

/-- Digits permitted in radix `s`. -/
def IsRadixDigit (s : ℤ) (d : ℕ) : Prop :=
  d < radixBase s

/-- A radix is usable when its absolute value is at least `2`. -/
def IsSignedRadix (s : ℤ) : Prop :=
  2 ≤ radixBase s

/-- Place value of a least-significant-first digit string in radix `s`. -/
def signedOfDigits (s : ℤ) : List ℕ → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) + s * signedOfDigits s ds

theorem signedOfDigits_nil (s : ℤ) : signedOfDigits s [] = 0 :=
  rfl

theorem signedOfDigits_cons (s : ℤ) (d : ℕ) (ds : List ℕ) :
    signedOfDigits s (d :: ds) = (d : ℤ) + s * signedOfDigits s ds :=
  rfl

theorem signedOfDigits_append (s : ℤ) (xs ys : List ℕ) :
    signedOfDigits s (xs ++ ys) =
      signedOfDigits s xs + s ^ xs.length * signedOfDigits s ys := by
  induction xs with
  | nil =>
    simp [signedOfDigits]
  | cons d ds ih =>
    simp only [List.cons_append, signedOfDigits, List.length_cons, ih, pow_succ]
    ring

theorem signedOfDigits_single (s : ℤ) (d : ℕ) :
    signedOfDigits s [d] = d := by
  simp [signedOfDigits]

/-- Value of a block written least significant digit first. -/
def blockRadixValue (s : ℤ) (b : List ℕ) : ℤ :=
  signedOfDigits s b

/-- A block is admissible when it is nonempty, uses legal digits, and has
nonnegative value. Internal leading zeros are allowed. -/
def IsAdmissibleBlock (s : ℤ) (b : List ℕ) : Prop :=
  b ≠ [] ∧ (∀ d ∈ b, IsRadixDigit s d) ∧ 0 ≤ blockRadixValue s b

/-- Natural-number value of an admissible block. -/
def blockNatValue (s : ℤ) (b : List ℕ) : ℕ :=
  (blockRadixValue s b).toNat

/-- Weight of a block under `f`. -/
def blockWeight (s : ℤ) (f : ℕ → ℕ) (b : List ℕ) : ℕ :=
  f (blockNatValue s b)

/-- Sum of block weights. -/
def partitionWeight (s : ℤ) (f : ℕ → ℕ) (bs : List (List ℕ)) : ℕ :=
  (bs.map (blockWeight s f)).sum

/-- `bs` is an admissible partition of the least-significant digit string `ds`. -/
def IsAdmissiblePartition (s : ℤ) (ds : List ℕ) (bs : List (List ℕ)) : Prop :=
  bs ≠ [] ∧ (∀ b ∈ bs, IsAdmissibleBlock s b) ∧ bs.flatten = ds

/-- A positive integer is a weighted solution in radix `s` when some admissible
partition of its digit string has weight sum equal to the integer. The digit
string is supplied least significant digit first. -/
def IsWeightedSolution (s : ℤ) (f : ℕ → ℕ) (n : ℕ) (ds : List ℕ) : Prop :=
  0 < n ∧ signedOfDigits s ds = n ∧
    ∃ bs, IsAdmissiblePartition s ds bs ∧ partitionWeight s f bs = n

/-- Factorial weight, with `0! = 1`. -/
def factorialWeight (v : ℕ) : ℕ :=
  Nat.factorial v

theorem factorialWeight_zero : factorialWeight 0 = 1 :=
  rfl

/-- Factorial solution in radix `s`. -/
def IsRadixFactorion (s : ℤ) (n : ℕ) (ds : List ℕ) : Prop :=
  IsWeightedSolution s factorialWeight n ds

theorem signedOfDigits_nonneg_of_nonneg_radix {s : ℤ} (hs : 0 ≤ s) :
    ∀ ds : List ℕ, 0 ≤ signedOfDigits s ds
  | [] => by simp [signedOfDigits]
  | d :: ds => by
    have ih := signedOfDigits_nonneg_of_nonneg_radix hs ds
    have hd : (0 : ℤ) ≤ d := Nat.cast_nonneg d
    have : 0 ≤ s * signedOfDigits s ds := mul_nonneg hs ih
    simp only [signedOfDigits]
    omega

theorem blockNatValue_cast {s : ℤ} {b : List ℕ}
    (h : 0 ≤ blockRadixValue s b) :
    (blockNatValue s b : ℤ) = blockRadixValue s b :=
  Int.toNat_of_nonneg h

theorem partitionWeight_append (s : ℤ) (f : ℕ → ℕ) (xs ys : List (List ℕ)) :
    partitionWeight s f (xs ++ ys) =
      partitionWeight s f xs + partitionWeight s f ys := by
  simp [partitionWeight, List.map_append, List.sum_append]

theorem partitionWeight_singleton (s : ℤ) (f : ℕ → ℕ) (b : List ℕ) :
    partitionWeight s f [b] = blockWeight s f b := by
  simp [partitionWeight]

/-- Positive radix evaluation agrees with `Nat.ofDigits`. -/
theorem signedOfDigits_ofNat (b : ℕ) (ds : List ℕ) :
    signedOfDigits (b : ℤ) ds = (Nat.ofDigits b ds : ℤ) := by
  induction ds with
  | nil => simp [signedOfDigits, Nat.ofDigits]
  | cons d ds ih =>
    simp [signedOfDigits, Nat.ofDigits, ih]

end RadixFactorion
