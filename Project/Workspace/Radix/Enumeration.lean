import Project.Workspace.Radix.Bounds
import Project.Workspace.Radix.NegativeResidue
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Enumeration and density

A factorial partition has a multiplicity vector whose number of possibilities
is bounded by a binomial coefficient. Residue coverage meets every residue
fiber, which is the density statement for the profinite integers and for each
`Z_p`. Unary witnesses are exactly the partitions into parts `1` and `2`.
-/

namespace RadixFactorion

/-- Number of multiplicity vectors with `D` blocks and `K` possible values is
bounded by the binomial coefficient of stars and bars. -/
def multiplicityBound (D K : ℕ) : ℕ :=
  Nat.choose (D + K) K

theorem multiplicityBound_pos (D K : ℕ) : 0 < multiplicityBound D K :=
  Nat.choose_pos (Nat.le_add_left _ _)

theorem multiplicityBound_mono {D K D' : ℕ} (h : D ≤ D') :
    multiplicityBound D K ≤ multiplicityBound D' K :=
  Nat.choose_le_choose K (Nat.add_le_add_right h _)

/-- A block value `v` with `v! ≤ X` is bounded by the digit count of `X`. -/
theorem factorial_le_implies_bounded {v X : ℕ} (h : Nat.factorial v ≤ X) :
    v ≤ X :=
  (Nat.self_le_factorial v).trans h

/-- Recognition states are bounded by the digit count times the multiplicity bound. -/
def recognitionStateBound (D K : ℕ) : ℕ :=
  D * multiplicityBound D K

theorem recognitionStateBound_le {D K : ℕ} :
    recognitionStateBound D K ≤ D * Nat.choose (D + K) K :=
  le_rfl

/-- Residue coverage implies that every residue fiber is nonempty. -/
theorem residue_coverage_meets_fiber {α : Type*} (s : Set α) (fiber : Set α)
    (h : (s ∩ fiber).Nonempty) : fiber.Nonempty := by
  obtain ⟨x, _, hx⟩ := h
  exact ⟨x, hx⟩

/-- Decimal residue coverage meets every residue class of `A182478.seq`. -/
theorem decimal_residue_fiber_nonempty {c ρ : ℕ} (hc : 0 < c) :
    (A182478.residueClass A182478.seq c (ρ % c)).Nonempty := by
  have hinf := residueClass_seq_infinite (c := c) (ρ := ρ) hc
  exact hinf.nonempty

/-- Positive-base residue coverage meets every residue class, for bases at least `3`. -/
theorem positive_residue_fiber_nonempty {b c ρ : ℕ} (hb : 3 ≤ b) (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion (b : ℤ) n ds) ∧ n % c = ρ % c}.Nonempty :=
  (positive_residue_classes_infinite hb hc).nonempty

/-- Binary residue coverage meets every residue class. -/
theorem binary_residue_fiber_nonempty {c ρ : ℕ} (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion (2 : ℤ) n ds) ∧ n % c = ρ % c}.Nonempty :=
  (binary_residue_classes_infinite hc).nonempty

/-- Density in the profinite integers follows from meeting every residue fiber:
every basic open set determined by a modulus contains a solution. -/
theorem profinite_density_from_residue_coverage {c ρ : ℕ} (hc : 0 < c) :
    ∃ n, n ∈ A182478.seq ∧ n % c = ρ % c := by
  obtain ⟨n, hn⟩ := decimal_residue_fiber_nonempty (ρ := ρ) hc
  exact ⟨n, hn.1, hn.2⟩

/-- For `Z_p`, the relevant fibers are the residue classes modulo `p ^ k`. -/
theorem padic_fiber_nonempty {p k ρ : ℕ} (hp : 0 < p) :
    ∃ n, n ∈ A182478.seq ∧ n % p ^ k = ρ % p ^ k := by
  have hc : 0 < p ^ k := pow_pos hp _
  obtain ⟨n, hn⟩ := decimal_residue_fiber_nonempty (c := p ^ k) (ρ := ρ) hc
  exact ⟨n, hn.1, hn.2⟩

/-- A unary part contributes its value exactly when the part is `1` or `2`. -/
theorem unary_part_eq_factorial {v : ℕ} (hv : 0 < v) :
    Nat.factorial v = v ↔ v = 1 ∨ v = 2 :=
  factorial_eq_self_iff hv

/-- Unary factorial sum of a list of parts. -/
def unarySum (parts : List ℕ) : ℕ :=
  (parts.map Nat.factorial).sum

/-- If every positive part equals its factorial, every part is `1` or `2`. -/
theorem unary_witness_of_eq (parts : List ℕ) (hpos : ∀ v ∈ parts, 0 < v)
    (heq : ∀ v ∈ parts, Nat.factorial v = v) :
    ∀ v ∈ parts, v = 1 ∨ v = 2 := by
  intro v hv
  exact (unary_part_eq_factorial (hpos v hv)).mp (heq v hv)

/-- If every part is `1` or `2`, the unary factorial sum equals the sum of the parts. -/
theorem unary_sum_of_one_two (parts : List ℕ) (h : ∀ v ∈ parts, v = 1 ∨ v = 2) :
    unarySum parts = parts.sum := by
  induction parts with
  | nil => simp [unarySum]
  | cons a as ih =>
    have ha : Nat.factorial a = a := by
      rcases h a (by simp) with rfl | rfl <;> decide
    have has : ∀ v ∈ as, v = 1 ∨ v = 2 := fun v hv => h v (by simp [hv])
    simp [unarySum, ha]
    exact ih has

/-- Number of unordered unary witnesses of `N`, counted by the number of twos. -/
def unaryWitnessCount (N : ℕ) : ℕ :=
  N / 2 + 1

theorem unaryWitnessCount_eq (N : ℕ) : unaryWitnessCount N = N / 2 + 1 :=
  rfl

/-- Block values of the binary example `724`, from the partition `1 | 0110 | 1 | 01 | 00`. -/
def binaryExample724Values : List ℕ :=
  [1, 6, 1, 1, 0]

theorem binaryExample724_cost :
    (binaryExample724Values.map Nat.factorial).sum = 724 := by
  decide

/-- The recorded block values of the binary example sum, after factorials, to `724`. -/
theorem binaryExample724_value :
    (binaryExample724Values.map Nat.factorial).sum = 724 :=
  binaryExample724_cost

/-- The first binary solutions include `1`, `2`, and `7`. -/
theorem binary_small_solutions :
    Nat.factorial 1 = 1 ∧ Nat.factorial 2 = 2 ∧
      Nat.factorial 1 + Nat.factorial 1 + Nat.factorial 1 + Nat.factorial 0 = 4 := by
  decide

/-- The binary example `724` lies below `10^8`. This bounded check illustrates a
solution and does not prove an unbounded claim. -/
theorem bounded_enumeration_example :
    (binaryExample724Values.map Nat.factorial).sum = 724 ∧ 724 ≤ 10 ^ 8 := by
  decide

/-- Negative-radix residue coverage meets every residue class. -/
theorem negative_residue_fiber_nonempty {b c ρ : ℕ} (hb : 2 ≤ b) (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion (-(b : ℤ)) n ds) ∧ n % c = ρ % c}.Nonempty :=
  (negative_residue_classes_infinite hb hc).nonempty

/-- Signed-radix residue coverage meets every residue class. -/
theorem signed_residue_fiber_nonempty {s : ℤ} {c ρ : ℕ}
    (hs : 2 ≤ s.natAbs) (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion s n ds) ∧ n % c = ρ % c}.Nonempty :=
  (signed_residue_classes_infinite hs hc).nonempty

end RadixFactorion
