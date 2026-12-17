import Project.Workspace.Radix.BinaryConstruction
import Project.Workspace.Radix.NegativeDigits

/-!
# Negative integer radices

In radix `-b`, a group of four digits admits a pair or triple comparison.
The merged value of the triple used by the comparison is at least `b`, and the
factorial costs differ. Other blocks in the resulting partitions have length at
most three.
-/

namespace RadixFactorion

/-- Factorial cost of a nonnegative negative-radix block. -/
def negativeBlockCost (b : ℕ) (blk : List ℕ) : ℕ :=
  Nat.factorial (negativeBlockValue b blk).toNat

/-- The zero pair in a negative radix has merge cost `1` and split cost `2`. -/
theorem negative_zero_pair_costs_differ (b : ℕ) :
    negativeBlockCost b [0, 0] ≠ Nat.factorial 0 + Nat.factorial 0 := by
  simp [negativeBlockCost, negativeBlockValue]

/-- A pair ending in zero has value equal to its first digit. -/
theorem negative_pair_ending_zero_value (b x : ℕ) :
    negativeBlockValue b [x, 0] = x :=
  negativeBlockValue_followed_by_zero b x

/-- Merge and split costs of a pair ending in zero differ by one. -/
theorem negative_pair_ending_zero_costs_differ (b x : ℕ) :
    Nat.factorial x ≠ Nat.factorial x + Nat.factorial 0 := by
  simp

/-- A triple whose highest digit is positive has value at least `b`. -/
theorem negative_triple_value_ge_base {b x y z : ℕ} (hb : 2 ≤ b) (hz : 1 ≤ z)
    (hy : y < b) :
    (b : ℤ) ≤ negativeTripleValue b x y z :=
  negativeTripleValue_ge hb hz hy

theorem negativeTripleValue_nonneg {b x y z : ℕ} (hb : 2 ≤ b) (hz : 1 ≤ z)
    (hy : y < b) :
    0 ≤ negativeTripleValue b x y z := by
  have hge := negativeTripleValue_ge (x := x) hb hz hy
  have : (0 : ℤ) ≤ b := by omega
  omega

/-- For bases at least `4`, the merged triple weight dominates four singleton weights. -/
theorem negative_triple_factorial_ge_four {b v a u w : ℕ}
    (hb : 4 ≤ b) (hv : b ≤ v) (ha : a < b) (hu : u < b) (hw : w < b) :
    4 * max (Nat.factorial a) (max (Nat.factorial u) (Nat.factorial w)) ≤ Nat.factorial v := by
  have hmax : max (Nat.factorial a) (max (Nat.factorial u) (Nat.factorial w)) ≤
      Nat.factorial (b - 1) := by
    have ha' : Nat.factorial a ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt ha)
    have hu' : Nat.factorial u ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt hu)
    have hw' : Nat.factorial w ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt hw)
    exact max_le ha' (max_le hu' hw')
  have hfac : Nat.factorial b ≤ Nat.factorial v := Nat.factorial_le hv
  have hmul : Nat.factorial b = b * Nat.factorial (b - 1) := by
    have hsucc : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
    calc
      Nat.factorial b = Nat.factorial (b - 1 + 1) := by rw [hsucc]
      _ = (b - 1 + 1) * Nat.factorial (b - 1) := Nat.factorial_succ _
      _ = b * Nat.factorial (b - 1) := by rw [hsucc]
  have hfour : 4 * Nat.factorial (b - 1) ≤ b * Nat.factorial (b - 1) :=
    Nat.mul_le_mul_right _ hb
  have : 4 * max (Nat.factorial a) (max (Nat.factorial u) (Nat.factorial w)) ≤
      4 * Nat.factorial (b - 1) :=
    Nat.mul_le_mul_left _ hmax
  exact this.trans (hfour.trans (hmul ▸ hfac))

/-- The base-`3` exception is the triple whose digits give value `3`. -/
theorem negative_base_three_exception :
    Nat.factorial 3 ≠ Nat.factorial 1 + Nat.factorial 2 + Nat.factorial 0 := by
  decide

/-- Away from value `3`, a base-`3` triple weight differs from the split weight. -/
theorem negative_base_three_costs_differ {v a u w : ℕ}
    (hv : 3 ≤ v) (hne : v ≠ 3) (ha : a < 3) (hu : u < 3) (hw : w < 3) :
    Nat.factorial v ≠ Nat.factorial a + Nat.factorial u + Nat.factorial w := by
  have hv4 : 4 ≤ v := by omega
  have hfac : 24 ≤ Nat.factorial v :=
    (Nat.factorial_le hv4).trans' (by decide)
  have ha' : Nat.factorial a ≤ 2 :=
    (Nat.factorial_le (Nat.le_pred_of_lt ha)).trans (by decide)
  have hu' : Nat.factorial u ≤ 2 :=
    (Nat.factorial_le (Nat.le_pred_of_lt hu)).trans (by decide)
  have hw' : Nat.factorial w ≤ 2 :=
    (Nat.factorial_le (Nat.le_pred_of_lt hw)).trans (by decide)
  omega

/-- In radix `-2`, a triple of digits `0` or `1` has split weight `3`. -/
theorem negative_base_two_split_weight {a u w : ℕ} (ha : a < 2) (hu : u < 2) (hw : w < 2) :
    Nat.factorial a + Nat.factorial u + Nat.factorial w = 3 := by
  have ha' : Nat.factorial a = 1 := by
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have hu' : Nat.factorial u = 1 := by
    have : u = 0 ∨ u = 1 := by omega
    rcases this with rfl | rfl <;> decide
  have hw' : Nat.factorial w = 1 := by
    have : w = 0 ∨ w = 1 := by omega
    rcases this with rfl | rfl <;> decide
  omega

/-- The integer `3` is not a factorial. -/
theorem three_ne_factorial (n : ℕ) : Nat.factorial n ≠ 3 := by
  by_cases hn : n ≤ 2
  · interval_cases n <;> decide
  · have : 6 ≤ Nat.factorial n :=
      (Nat.factorial_le (by omega : 3 ≤ n)).trans' (by decide)
    omega

theorem negative_base_two_split_ne_merge {v a u w : ℕ}
    (ha : a < 2) (hu : u < 2) (hw : w < 2) :
    Nat.factorial a + Nat.factorial u + Nat.factorial w ≠ Nat.factorial v := by
  rw [negative_base_two_split_weight ha hu hw]
  exact Ne.symm (three_ne_factorial v)

/-- Other blocks in the negative-radix comparison have length at most three. -/
theorem negative_comparison_block_length :
    corollaryBlockBound (-2) = 3 :=
  corollaryBlockBound_neg (by decide)

/-- Positive radices use blocks of length at most two. -/
theorem positive_comparison_block_length {s : ℤ} (hs : 0 < s) :
    corollaryBlockBound s = 2 :=
  corollaryBlockBound_pos hs

/-- Every integer radix with absolute value at least `2` has local alternatives
for the factorial weight, using the comparisons of Corollary 2. -/
theorem corollary2_local_alternatives {s : ℤ} (hs : IsSignedRadix s) :
    (0 < s ∧ corollaryBlockBound s = 2) ∨ (s < 0 ∧ corollaryBlockBound s = 3) := by
  by_cases hpos : 0 < s
  · exact Or.inl ⟨hpos, corollaryBlockBound_pos hpos⟩
  · have hneg : s < 0 := by
      have : s ≠ 0 := by
        intro hz
        have : radixBase s = 0 := by simp [radixBase, hz]
        have : 2 ≤ radixBase s := hs
        omega
      omega
    exact Or.inr ⟨hneg, corollaryBlockBound_neg hneg⟩

/-- Positive bases, including base `2` and base `10`, have infinitely many
factorial solutions in every residue class. -/
theorem positive_radix_residue_infinite {b c ρ : ℕ} (hb : 2 ≤ b) (hc : 0 < c) :
    (b = 2 → ({n : ℕ | (∃ ds, IsRadixFactorion (2 : ℤ) n ds) ∧ n % c = ρ % c}.Infinite)) ∧
    (3 ≤ b → ({n : ℕ | (∃ ds, IsRadixFactorion (b : ℤ) n ds) ∧ n % c = ρ % c}.Infinite)) := by
  constructor
  · intro _
    exact binary_residue_classes_infinite hc
  · intro hb3
    exact positive_residue_classes_infinite hb3 hc

/-- Decimal residue classes of A182478 are infinite, the base-10 case of Corollary 2. -/
theorem corollary2_decimal_residue {c ρ : ℕ} (hc : 0 < c) :
    (A182478.residueClass A182478.seq c (ρ % c)).Infinite :=
  residueClass_seq_infinite hc

/-- A constructed positive-base witness stays within a linear multiple of the
digit count of the factorial, which is `O(M log M)`. -/
theorem corollary2_distance_positive {b M c : ℕ} (hb : 3 ≤ b) (hc : 0 < c)
    (hM : positiveConstructionThreshold b c ≤ M) :
    ∃ r : ℕ, ∃ tail : List (List ℕ),
      IsRadixFactorion (b : ℤ) (Nat.factorial M + r) (Nat.digits b (Nat.factorial M + r)) ∧
      r ≤ (Nat.digits b (Nat.factorial M)).length * pairCostBound b + (c + 2) * b * M := by
  obtain ⟨r, tail, hsol, _, hr⟩ := constructedPositive_mod hb hc hM
  exact ⟨r, tail, hsol, hr⟩

end RadixFactorion
