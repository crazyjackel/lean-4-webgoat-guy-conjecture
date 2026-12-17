import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Basic

/-!
# Concatenation problems

A concatenation problem has a base `b`, a unary operation `$`, and a commutative
associative binary operation `∗`. A block-string solves the problem when

```text
a_k$ ∗ … ∗ a_0$  =  a_k || … || a_0
```

The left side depends only on the multiset of block values. The right side is
the ordered place value of the concatenated digits. Membership is existence of
one ordered witness. Placement is a property of that witness.
-/

namespace Concatenation

/-- A base, a unary operation, and a commutative associative binary operation. -/
structure Problem where
  /-- Radix in which blocks are concatenated. -/
  base : ℕ
  /-- The radix has at least two digits. -/
  base_ge : 2 ≤ base
  /-- Unary operation applied to each block value. -/
  unary : ℕ → ℕ
  /-- Commutative associative operation that folds the unary images. -/
  combine : ℕ → ℕ → ℕ
  /-- The fold does not depend on the order of two blocks. -/
  combine_comm : ∀ a b, combine a b = combine b a
  /-- The fold does not depend on the association of three blocks. -/
  combine_assoc : ∀ a b c, combine (combine a b) c = combine a (combine b c)

/-- A digit legal in the problem's base. -/
def IsDigit (P : Problem) (d : ℕ) : Prop :=
  d < P.base

/-- A nonempty block of legal digits. Internal leading zeros are allowed. -/
def IsBlock (P : Problem) (b : List ℕ) : Prop :=
  b ≠ [] ∧ ∀ d ∈ b, IsDigit P d

/-- Value of a block written most significant digit first. -/
def blockValue (P : Problem) (b : List ℕ) : ℕ :=
  Nat.ofDigits P.base b.reverse

/-- Fold of a nonempty list of unary images. The empty list contributes `0`. -/
def foldValues (P : Problem) : List ℕ → ℕ
  | [] => 0
  | v :: vs => vs.foldl P.combine v

/-- Unary images of the blocks, in concatenation order. -/
def unaryImages (P : Problem) (blocks : List (List ℕ)) : List ℕ :=
  blocks.map fun b => P.unary (blockValue P b)

/-- `blocks` is an ordered witness that `n` solves the concatenation equation. -/
def IsWitness (P : Problem) (n : ℕ) (blocks : List (List ℕ)) : Prop :=
  blocks ≠ [] ∧
    (∀ b ∈ blocks, IsBlock P b) ∧
    blocks.flatten = (Nat.digits P.base n).reverse ∧
    foldValues P (unaryImages P blocks) = n

/-- `n` belongs to the membership set: some ordered block partition solves the equation. -/
def IsSolution (P : Problem) (n : ℕ) : Prop :=
  ∃ blocks, IsWitness P n blocks

/-- The membership set `S($, ∗, b)`. -/
def membership (P : Problem) : Set ℕ :=
  { n | IsSolution P n }

theorem foldValues_cons (P : Problem) (v : ℕ) (vs : List ℕ) :
    foldValues P (v :: vs) = vs.foldl P.combine v :=
  rfl

end Concatenation
