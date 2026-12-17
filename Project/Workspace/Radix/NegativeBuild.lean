import Project.Workspace.Radix.NegativeConstruction
import Mathlib.Tactic.Ring

/-!
# Negative-radix factorial construction

In radix `-b`, groups of four digits admit two partitions with different
factorial costs and blocks of length at most three. The interval cover then
produces solutions in every residue class.

Digits are stored least significant first. The final block is the negative-radix
expansion of the parameter, padded with zeros to an even width so that the
following place value is positive.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace RadixFactorion

/-- Natural value of a negative-radix block. -/
def negBlockNat (b : ℕ) (blk : List ℕ) : ℕ :=
  (negativeBlockValue b blk).toNat

/-- Factorial cost of a negative-radix partition. -/
def negCost (b : ℕ) (blocks : List (List ℕ)) : ℕ :=
  (blocks.map fun blk => Nat.factorial (negBlockNat b blk)).sum

/-- A short-block partition whose blocks have nonnegative negative-radix value. -/
def NegPartition (b : ℕ) (digits : List ℕ) (s : ℕ) : Prop :=
  ∃ blocks : List (List ℕ), blocks.flatten = digits ∧
    (∀ blk ∈ blocks, 0 < blk.length ∧ blk.length ≤ 3 ∧ 0 ≤ negativeBlockValue b blk) ∧
    negCost b blocks = s

theorem NegPartition.append {b : ℕ} {x y : List ℕ} {u v : ℕ}
    (hx : NegPartition b x u) (hy : NegPartition b y v) :
    NegPartition b (x ++ y) (u + v) := by
  obtain ⟨xs, rfl, hxs, rfl⟩ := hx
  obtain ⟨ys, rfl, hys, rfl⟩ := hy
  refine ⟨xs ++ ys, by simp, ?_, ?_⟩
  · intro blk hblk
    rcases List.mem_append.mp hblk with h | h
    · exact hxs _ h
    · exact hys _ h
  · simp [negCost, List.map_append, List.sum_append]

theorem neg_empty (b : ℕ) : NegPartition b [] 0 :=
  ⟨[], rfl, by simp, rfl⟩

theorem negativeBlockValue_single (b d : ℕ) : negativeBlockValue b [d] = d := by
  simp [negativeBlockValue]

theorem neg_single (b d : ℕ) : NegPartition b [d] (Nat.factorial d) := by
  refine ⟨[[d]], rfl, ?_, ?_⟩
  · intro blk hblk
    simp at hblk
    subst hblk
    refine ⟨by simp, by simp, ?_⟩
    simp [negativeBlockValue]
  · simp [negCost, negBlockNat, negativeBlockValue]

theorem neg_pair_end_zero (b x : ℕ) :
    NegPartition b [x, 0] (Nat.factorial x) := by
  refine ⟨[[x, 0]], rfl, ?_, ?_⟩
  · intro blk hblk
    simp at hblk
    subst hblk
    refine ⟨by simp, by simp, ?_⟩
    simp [negativeBlockValue]
  · simp [negCost, negBlockNat, negativeBlockValue]

theorem neg_pair_end_zero_split (b x : ℕ) :
    NegPartition b [x, 0] (Nat.factorial x + Nat.factorial 0) :=
  (neg_single b x).append (neg_single b 0)

/-- Every sum from `lo` through `lo + width` has a negative-radix partition. -/
def NegCovers (b : ℕ) (ds : List ℕ) (lo width : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ lo + width → NegPartition b ds s

theorem NegCovers.append_fixed {b : ℕ} {ds tail : List ℕ} {lo w c : ℕ}
    (h : NegCovers b ds lo w) (ht : NegPartition b tail c) :
    NegCovers b (ds ++ tail) (lo + c) w := by
  intro s h₁ h₂
  have hp := (h (s - c) (by omega) (by omega)).append ht
  rwa [Nat.sub_add_cancel (by omega : c ≤ s)] at hp

theorem NegCovers.append_choice {b : ℕ} {ds tail : List ℕ} {lo w u v : ℕ}
    (h : NegCovers b ds lo w) (hu : NegPartition b tail u) (hv : NegPartition b tail v)
    (hle : u ≤ v) (hgap : v - u ≤ w + 1) :
    NegCovers b (ds ++ tail) (lo + u) (w + (v - u)) := by
  intro s h₁ h₂
  by_cases hs : s ≤ lo + u + w
  · exact (h.append_fixed hu) s h₁ hs
  · exact (h.append_fixed hv) s (by omega) (by omega)

theorem neg_zeros_cover (b k : ℕ) : NegCovers b (List.replicate (2 * k) 0) k k := by
  induction k with
  | zero =>
    intro s h₁ h₂
    have : s = 0 := by omega
    subst s
    exact neg_empty b
  | succ k ih =>
    have h₁ : NegPartition b [0, 0] 1 := by
      simpa using neg_pair_end_zero b 0
    have h₂ : NegPartition b [0, 0] 2 := by
      simpa using neg_pair_end_zero_split b 0
    have h := ih.append_choice h₁ h₂ (by omega) (by omega)
    simpa [Nat.mul_succ, List.replicate_add] using h

/-- Gap bound for negative-radix group switches. -/
def negGapBound (b : ℕ) : ℕ :=
  Nat.factorial (b ^ 3) + 3 * Nat.factorial (b - 1) + 2

theorem negGapBound_pos (b : ℕ) : 1 ≤ negGapBound b := by
  unfold negGapBound
  have := Nat.factorial_pos (b ^ 3)
  omega

/-- Cost bound for the low endpoint of a negative-radix interval. -/
def negCostBound (b : ℕ) : ℕ :=
  4 * Nat.factorial (b - 1) + Nat.factorial (b ^ 3) + 2

theorem negCostBound_pos (b : ℕ) : 1 ≤ negCostBound b := by
  unfold negCostBound
  omega

theorem neg_pair_switch_values {b x : ℕ} (hb : 2 ≤ b) (hx : x < b) :
    ∃ u v, NegPartition b [x, 0] u ∧ NegPartition b [x, 0] v ∧
      u < v ∧ v - u ≤ negGapBound b ∧ u ≤ negCostBound b := by
  refine ⟨Nat.factorial x, Nat.factorial x + 1, neg_pair_end_zero b x, ?_, by omega, ?_, ?_⟩
  · simpa using neg_pair_end_zero_split b x
  · unfold negGapBound
    omega
  · have hxle : Nat.factorial x ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt hx)
    unfold negCostBound
    omega

theorem negativeBlockValue_triple (b x y z : ℕ) :
    negativeBlockValue b [x, y, z] = negativeTripleValue b x y z := by
  simp [negativeBlockValue, negativeTripleValue]
  ring

theorem neg_triple {b x y z : ℕ} (h : 0 ≤ negativeBlockValue b [x, y, z]) :
    NegPartition b [x, y, z]
      (Nat.factorial (negativeBlockValue b [x, y, z]).toNat) := by
  refine ⟨[[x, y, z]], rfl, ?_, ?_⟩
  · intro blk hblk
    simp at hblk
    subst hblk
    exact ⟨by simp, by simp, h⟩
  · simp [negCost, negBlockNat]

theorem neg_triple_split (b x y z : ℕ) :
    NegPartition b [x, y, z] (Nat.factorial x + Nat.factorial y + Nat.factorial z) := by
  have := ((neg_single b x).append (neg_single b y)).append (neg_single b z)
  simpa [Nat.add_assoc] using this

theorem neg_four_singletons (b d0 d1 d2 d3 : ℕ) :
    NegPartition b [d0, d1, d2, d3]
      (Nat.factorial d0 + Nat.factorial d1 + Nat.factorial d2 + Nat.factorial d3) := by
  have := (((neg_single b d0).append (neg_single b d1)).append (neg_single b d2)).append
    (neg_single b d3)
  simpa [Nat.add_assoc] using this

/-- A pair switch inside a group of four digits. -/
theorem neg_switch_first {b d0 d2 d3 : ℕ} (hb : 2 ≤ b) (h0 : d0 < b)
    (h2 : d2 < b) (h3 : d3 < b) :
    ∃ u v, NegPartition b [d0, 0, d2, d3] u ∧ NegPartition b [d0, 0, d2, d3] v ∧
      u < v ∧ v - u ≤ negGapBound b ∧ u ≤ 4 * negCostBound b := by
  obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ := neg_pair_switch_values hb h0
  have hd2 : Nat.factorial d2 ≤ Nat.factorial (b - 1) :=
    Nat.factorial_le (Nat.le_pred_of_lt h2)
  have hd3 : Nat.factorial d3 ≤ Nat.factorial (b - 1) :=
    Nat.factorial_le (Nat.le_pred_of_lt h3)
  refine ⟨u + Nat.factorial d2 + Nat.factorial d3,
    v + Nat.factorial d2 + Nat.factorial d3,
    (hu.append (neg_single b d2)).append (neg_single b d3),
    (hv.append (neg_single b d2)).append (neg_single b d3), by omega, by omega, ?_⟩
  unfold negCostBound at huBound ⊢
  omega

theorem neg_triple_value_le {b x y z : ℕ} (hx : x < b) (hz : z < b) :
    negativeTripleValue b x y z ≤ ((b ^ 3 : ℕ) : ℤ) := by
  unfold negativeTripleValue
  have hx' : (x : ℤ) ≤ (b : ℤ) - 1 := by omega
  have hz' : (z : ℤ) ≤ (b : ℤ) - 1 := by omega
  have hy' : (0 : ℤ) ≤ y := Nat.cast_nonneg y
  have hb' : (0 : ℤ) ≤ b := Nat.cast_nonneg b
  have hle : (x : ℤ) - (b : ℤ) * y + (b : ℤ) * b * z ≤
      ((b : ℤ) - 1) + (b : ℤ) * b * ((b : ℤ) - 1) := by
    nlinarith
  have hbpos : 1 ≤ b := by
    by_contra h
    have : b = 0 := by omega
    subst this
    omega
  have hnat : (b - 1) + b * b * (b - 1) ≤ b ^ 3 := by
    have hprod : (b - 1) + b * b * (b - 1) = (b - 1) * (b * b + 1) := by ring
    rw [hprod]
    have hle : (b - 1) * (b * b + 1) + (b * b + 1) = b * (b * b + 1) := by
      have : b - 1 + 1 = b := Nat.sub_add_cancel hbpos
      calc
        (b - 1) * (b * b + 1) + (b * b + 1)
            = (b - 1 + 1) * (b * b + 1) := by ring
        _ = b * (b * b + 1) := by rw [this]
    have hexpand : b * (b * b + 1) = b ^ 3 + b := by ring
    have hbb : b ≤ b * b := Nat.le_mul_of_pos_left _ (by omega)
    have hsub : b * b + 1 ≤ b ^ 3 + b := by
      have : b * b + 1 ≤ b ^ 3 + 1 := by
        have : b * b ≤ b ^ 3 := by
          have : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
          simpa [pow_two] using this
        omega
      have : b ^ 3 + 1 ≤ b ^ 3 + b := by omega
      omega
    omega
  have hbound : ((b : ℤ) - 1) + (b : ℤ) * b * ((b : ℤ) - 1) ≤ ((b ^ 3 : ℕ) : ℤ) := by
    have hb1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    have hcast : (((b - 1) + b * b * (b - 1) : ℕ) : ℤ) =
        ((b : ℤ) - 1) + (b : ℤ) * b * ((b : ℤ) - 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hb1]
    rw [← hcast]
    exact_mod_cast hnat
  exact hle.trans hbound

theorem neg_triple_costs_differ {b x y z : ℕ} (hb : 2 ≤ b) (hx : x < b) (hy : y < b)
    (hz : z < b) (hz1 : 1 ≤ z) :
    Nat.factorial (negativeTripleValue b x y z).toNat ≠
      Nat.factorial x + Nat.factorial y + Nat.factorial z := by
  have hge := negativeTripleValue_ge (x := x) hb hz1 hy
  have hnonneg := negativeTripleValue_nonneg (x := x) hb hz1 hy
  have hv : b ≤ (negativeTripleValue b x y z).toNat := by
    have : (b : ℤ) ≤ negativeTripleValue b x y z := hge
    have hcast : ((negativeTripleValue b x y z).toNat : ℤ) = negativeTripleValue b x y z :=
      Int.toNat_of_nonneg hnonneg
    omega
  by_cases hb4 : 4 ≤ b
  · have hfour := negative_triple_factorial_ge_four hb4 hv hx hy hz
    have hmax : Nat.factorial x + Nat.factorial y + Nat.factorial z ≤
        3 * max (Nat.factorial x) (max (Nat.factorial y) (Nat.factorial z)) := by
      have hx' : Nat.factorial x ≤ max (Nat.factorial x) (max (Nat.factorial y) (Nat.factorial z)) :=
        le_max_left _ _
      have hy' : Nat.factorial y ≤ max (Nat.factorial x) (max (Nat.factorial y) (Nat.factorial z)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hz' : Nat.factorial z ≤ max (Nat.factorial x) (max (Nat.factorial y) (Nat.factorial z)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      omega
    have hpos : 1 ≤ max (Nat.factorial x) (max (Nat.factorial y) (Nat.factorial z)) := by
      have : 1 ≤ Nat.factorial x := Nat.succ_le_of_lt (Nat.factorial_pos _)
      exact this.trans (le_max_left _ _)
    have hlt : Nat.factorial x + Nat.factorial y + Nat.factorial z <
        Nat.factorial (negativeTripleValue b x y z).toNat := by
      have : 3 * max (Nat.factorial x) (max (Nat.factorial y) (Nat.factorial z)) <
          4 * max (Nat.factorial x) (max (Nat.factorial y) (Nat.factorial z)) := by omega
      omega
    exact hlt.ne'
  · by_cases hb3 : b = 3
    · subst hb3
      have hv3 : 3 ≤ (negativeTripleValue 3 x y z).toNat := hv
      by_cases heq : (negativeTripleValue 3 x y z).toNat = 3
      · -- A value of `3` cannot have split cost `3!`.
        intro hcost
        have hsum : Nat.factorial x + Nat.factorial y + Nat.factorial z = 6 := by
          rw [← hcost, heq]
          decide
        have hx2 : x = 2 := by
          by_contra hne
          have : x ≤ 1 := by omega
          have : Nat.factorial x = 1 := by
            have : x = 0 ∨ x = 1 := by omega
            rcases this with rfl | rfl <;> decide
          have hy' : Nat.factorial y ≤ 2 :=
            (Nat.factorial_le (Nat.le_pred_of_lt hy)).trans (by decide)
          have hz' : Nat.factorial z ≤ 2 :=
            (Nat.factorial_le (Nat.le_pred_of_lt hz)).trans (by decide)
          omega
        have hy2 : y = 2 := by
          by_contra hne
          have : y ≤ 1 := by omega
          have : Nat.factorial y = 1 := by
            have : y = 0 ∨ y = 1 := by omega
            rcases this with rfl | rfl <;> decide
          have hx' : Nat.factorial x ≤ 2 :=
            (Nat.factorial_le (Nat.le_pred_of_lt hx)).trans (by decide)
          have hz' : Nat.factorial z ≤ 2 :=
            (Nat.factorial_le (Nat.le_pred_of_lt hz)).trans (by decide)
          omega
        have hz2 : z = 2 := by
          by_contra hne
          have : z ≤ 1 := by omega
          have : Nat.factorial z = 1 := by
            have : z = 0 ∨ z = 1 := by omega
            rcases this with rfl | rfl <;> decide
          have hx' : Nat.factorial x ≤ 2 :=
            (Nat.factorial_le (Nat.le_pred_of_lt hx)).trans (by decide)
          have hy' : Nat.factorial y ≤ 2 :=
            (Nat.factorial_le (Nat.le_pred_of_lt hy)).trans (by decide)
          omega
        have hval : negativeTripleValue 3 x y z = 14 := by
          subst hx2; subst hy2; subst hz2
          decide
        have : (negativeTripleValue 3 x y z).toNat = 14 := by
          rw [hval]
          rfl
        omega
      · exact negative_base_three_costs_differ hv3 heq hx hy hz
    · have hb2 : b = 2 := by omega
      subst hb2
      exact Ne.symm (negative_base_two_split_ne_merge hx hy hz)

theorem neg_triple_switch_values {b d0 d1 d2 d3 : ℕ} (hb : 2 ≤ b)
    (h0 : d0 < b) (h1 : d1 < b) (h2 : d2 < b) (h3 : d3 < b) (hz : 1 ≤ d2) :
    ∃ u v, NegPartition b [d0, d1, d2, d3] u ∧ NegPartition b [d0, d1, d2, d3] v ∧
      u < v ∧ v - u ≤ negGapBound b ∧ u ≤ 4 * negCostBound b := by
  have hnonneg := negativeTripleValue_nonneg (x := d0) hb hz h1
  have hval : 0 ≤ negativeBlockValue b [d0, d1, d2] := by
    simpa [negativeBlockValue_triple] using hnonneg
  let merge := Nat.factorial (negativeBlockValue b [d0, d1, d2]).toNat
  let split := Nat.factorial d0 + Nat.factorial d1 + Nat.factorial d2
  have hne := neg_triple_costs_differ hb h0 h1 h2 hz
  have hmerge : NegPartition b [d0, d1, d2, d3] (merge + Nat.factorial d3) :=
    (neg_triple hval).append (neg_single b d3)
  have hsplit : NegPartition b [d0, d1, d2, d3] (split + Nat.factorial d3) :=
    (neg_triple_split b d0 d1 d2).append (neg_single b d3)
  have hne' : merge ≠ split := by
    simpa [merge, split, negativeBlockValue_triple] using hne
  have hmergeBound : merge ≤ Nat.factorial (b ^ 3) := by
    have hle := neg_triple_value_le (y := d1) h0 h2
    have hnat : (negativeBlockValue b [d0, d1, d2]).toNat ≤ b ^ 3 := by
      have hcast : ((negativeBlockValue b [d0, d1, d2]).toNat : ℤ) =
          negativeBlockValue b [d0, d1, d2] := Int.toNat_of_nonneg hval
      have : negativeBlockValue b [d0, d1, d2] ≤ ((b ^ 3 : ℕ) : ℤ) := by
        simpa [negativeBlockValue_triple] using hle
      omega
    exact Nat.factorial_le hnat
  have hsplitBound : split ≤ 3 * Nat.factorial (b - 1) := by
    have h0' : Nat.factorial d0 ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt h0)
    have h1' : Nat.factorial d1 ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt h1)
    have h2' : Nat.factorial d2 ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt h2)
    omega
  have hd3 : Nat.factorial d3 ≤ Nat.factorial (b - 1) :=
    Nat.factorial_le (Nat.le_pred_of_lt h3)
  by_cases hle : split ≤ merge
  · refine ⟨split + Nat.factorial d3, merge + Nat.factorial d3, hsplit, hmerge, by omega, ?_, ?_⟩
    · unfold negGapBound
      omega
    · unfold negCostBound
      omega
  · refine ⟨merge + Nat.factorial d3, split + Nat.factorial d3, hmerge, hsplit, by omega, ?_, ?_⟩
    · unfold negGapBound
      omega
    · unfold negCostBound
      omega

theorem neg_switch_middle {b d0 d1 d3 : ℕ} (hb : 2 ≤ b) (h1 : d1 < b)
    (h0 : d0 < b) (h3 : d3 < b) :
    ∃ u v, NegPartition b [d0, d1, 0, d3] u ∧ NegPartition b [d0, d1, 0, d3] v ∧
      u < v ∧ v - u ≤ negGapBound b ∧ u ≤ 4 * negCostBound b := by
  obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ := neg_pair_switch_values hb h1
  have hd0 : Nat.factorial d0 ≤ Nat.factorial (b - 1) :=
    Nat.factorial_le (Nat.le_pred_of_lt h0)
  have hd3 : Nat.factorial d3 ≤ Nat.factorial (b - 1) :=
    Nat.factorial_le (Nat.le_pred_of_lt h3)
  refine ⟨Nat.factorial d0 + u + Nat.factorial d3,
    Nat.factorial d0 + v + Nat.factorial d3,
    ((neg_single b d0).append hu).append (neg_single b d3),
    ((neg_single b d0).append hv).append (neg_single b d3), by omega, by omega, ?_⟩
  unfold negCostBound at huBound ⊢
  omega

theorem neg_switch_last {b d0 d1 d2 : ℕ} (hb : 2 ≤ b) (h2 : d2 < b)
    (h0 : d0 < b) (h1 : d1 < b) :
    ∃ u v, NegPartition b [d0, d1, d2, 0] u ∧ NegPartition b [d0, d1, d2, 0] v ∧
      u < v ∧ v - u ≤ negGapBound b ∧ u ≤ 4 * negCostBound b := by
  obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ := neg_pair_switch_values hb h2
  have hd0 : Nat.factorial d0 ≤ Nat.factorial (b - 1) :=
    Nat.factorial_le (Nat.le_pred_of_lt h0)
  have hd1 : Nat.factorial d1 ≤ Nat.factorial (b - 1) :=
    Nat.factorial_le (Nat.le_pred_of_lt h1)
  refine ⟨Nat.factorial d0 + Nat.factorial d1 + u,
    Nat.factorial d0 + Nat.factorial d1 + v,
    ((neg_single b d0).append (neg_single b d1)).append hu,
    ((neg_single b d0).append (neg_single b d1)).append hv, by omega, by omega, ?_⟩
  unfold negCostBound at huBound ⊢
  omega

/-- Every group of four legal digits has two short-block partitions with different costs. -/
theorem neg_group_values {b d0 d1 d2 d3 : ℕ} (hb : 2 ≤ b)
    (h0 : d0 < b) (h1 : d1 < b) (h2 : d2 < b) (h3 : d3 < b) :
    ∃ u v, NegPartition b [d0, d1, d2, d3] u ∧ NegPartition b [d0, d1, d2, d3] v ∧
      u < v ∧ v - u ≤ negGapBound b ∧ u ≤ 4 * negCostBound b := by
  by_cases hd1 : d1 = 0
  · subst hd1
    exact neg_switch_first hb h0 h2 h3
  · by_cases hd2 : d2 = 0
    · subst hd2
      exact neg_switch_middle hb h1 h0 h3
    · by_cases hd3 : d3 = 0
      · subst hd3
        exact neg_switch_last hb h2 h0 h1
      · exact neg_triple_switch_values hb h0 h1 h2 h3 (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd2))

/-- Singleton partitions exist for every digit string. -/
theorem neg_singletons (b : ℕ) (ds : List ℕ) :
    ∃ s, NegPartition b ds s := by
  induction ds with
  | nil => exact ⟨0, neg_empty b⟩
  | cons a ds ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨Nat.factorial a + s, (neg_single b a).append hs⟩

theorem neg_singletons_bound {b : ℕ} (_hb : 2 ≤ b) (ds : List ℕ)
    (hd : ∀ i ∈ ds, i < b) :
    ∃ s, NegPartition b ds s ∧ s ≤ ds.length * Nat.factorial (b - 1) := by
  induction ds with
  | nil => exact ⟨0, neg_empty b, by simp⟩
  | cons a ds ih =>
    obtain ⟨s, hs, hsBound⟩ := ih (fun i hi => hd i (by simp [hi]))
    have ha : Nat.factorial a ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt (hd a (by simp)))
    refine ⟨Nat.factorial a + s, (neg_single b a).append hs, ?_⟩
    simp only [List.length_cons]
    have : (ds.length + 1) * Nat.factorial (b - 1) =
        ds.length * Nat.factorial (b - 1) + Nat.factorial (b - 1) := by ring
    omega

/-- Appending groups of four extends a sufficiently wide interval. -/
theorem neg_cover_groups {b : ℕ} (hb : 2 ≤ b) (xs : List ℕ) (hd : ∀ a ∈ xs, a < b)
    (p : List ℕ) (lo w : ℕ) (h : NegCovers b p lo w) (hw : negGapBound b ≤ w)
    (hlo : lo ≤ p.length * (4 * negCostBound b)) :
    ∃ l, NegCovers b (p ++ xs) l (w + xs.length / 4) ∧
      l ≤ (p.length + xs.length) * (4 * negCostBound b) := by
  match xs with
  | [] => exact ⟨lo, by simpa using h, by simpa using hlo⟩
  | [a] =>
    refine ⟨lo + Nat.factorial a, by simpa using h.append_fixed (neg_single b a), ?_⟩
    have ha : Nat.factorial a ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt (hd a (by simp)))
    have hbound : Nat.factorial a ≤ 4 * negCostBound b := by
      unfold negCostBound
      omega
    simp only [List.length_append, List.length_singleton]
    have : lo + Nat.factorial a ≤ p.length * (4 * negCostBound b) + 4 * negCostBound b :=
      Nat.add_le_add hlo hbound
    have heq : p.length * (4 * negCostBound b) + 4 * negCostBound b =
        (p.length + 1) * (4 * negCostBound b) := by ring
    simpa using this.trans_eq heq
  | [a, c] =>
    obtain ⟨s, hs, hsBound⟩ := neg_singletons_bound hb [a, c] (by
      intro i hi
      exact hd i (by simp [hi]))
    refine ⟨lo + s, by simpa using h.append_fixed hs, ?_⟩
    have hbound : s ≤ 4 * negCostBound b := by
      have : s ≤ 2 * Nat.factorial (b - 1) := by simpa using hsBound
      unfold negCostBound
      omega
    simp only [List.length_append, List.length_cons, List.length_nil]
    have : lo + s ≤ p.length * (4 * negCostBound b) + 2 * (4 * negCostBound b) := by
      have : s ≤ 2 * (4 * negCostBound b) := by omega
      exact Nat.add_le_add hlo this
    have heq : p.length * (4 * negCostBound b) + 2 * (4 * negCostBound b) =
        (p.length + 2) * (4 * negCostBound b) := by ring
    simpa using this.trans_eq heq
  | [a, c, e] =>
    obtain ⟨s, hs, hsBound⟩ := neg_singletons_bound hb [a, c, e] (by
      intro i hi
      exact hd i (by simp [hi]))
    refine ⟨lo + s, by simpa using h.append_fixed hs, ?_⟩
    have hbound : s ≤ 3 * (4 * negCostBound b) := by
      have : s ≤ 3 * Nat.factorial (b - 1) := by simpa using hsBound
      unfold negCostBound
      omega
    simp only [List.length_append, List.length_cons, List.length_nil]
    have : lo + s ≤ p.length * (4 * negCostBound b) + 3 * (4 * negCostBound b) :=
      Nat.add_le_add hlo hbound
    have heq : p.length * (4 * negCostBound b) + 3 * (4 * negCostBound b) =
        (p.length + 3) * (4 * negCostBound b) := by ring
    simpa using this.trans_eq heq
  | a :: c :: e :: f :: tail =>
    obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ :=
      neg_group_values hb (hd a (by simp)) (hd c (by simp)) (hd e (by simp)) (hd f (by simp))
    have hgap' : v - u ≤ w + 1 := by
      have : v - u ≤ negGapBound b := hgap
      omega
    have h' := h.append_choice hu hv (Nat.le_of_lt hlt) hgap'
    have hlo' : lo + u ≤ (p ++ [a, c, e, f]).length * (4 * negCostBound b) := by
      have hsum : lo + u ≤ p.length * (4 * negCostBound b) + 4 * negCostBound b :=
        Nat.add_le_add hlo huBound
      have heq : p.length * (4 * negCostBound b) + 4 * negCostBound b =
          (p.length + 1) * (4 * negCostBound b) := by ring
      have hstep : (p.length + 1) * (4 * negCostBound b) ≤
          (p.length + 4) * (4 * negCostBound b) :=
        Nat.mul_le_mul_right _ (by omega)
      have := (hsum.trans_eq heq).trans hstep
      simpa using this
    obtain ⟨l, hl, hlBound⟩ := neg_cover_groups hb tail (fun i hi => hd i (by simp [hi]))
      (p ++ [a, c, e, f]) (lo + u) (w + (v - u)) h' (by omega) hlo'
    refine ⟨l, ?_, ?_⟩
    · intro s hs hs'
      have hwidth : w + (tail.length + 4) / 4 ≤ w + (v - u) + tail.length / 4 := by
        have : 1 ≤ v - u := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)
        omega
      have hs'' : s ≤ l + (w + (v - u) + tail.length / 4) :=
        hs'.trans (Nat.add_le_add_left hwidth _)
      simpa [List.append_assoc] using hl s hs hs''
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlBound

/-- Pad a negative-radix expansion with trailing zeros, which are leading zeros of the block. -/
def padNeg (b n t : ℕ) : List ℕ :=
  negRadixDigits b n ++ List.replicate (t - (negRadixDigits b n).length) 0

theorem padNeg_length {b n t : ℕ} (h : (negRadixDigits b n).length ≤ t) :
    (padNeg b n t).length = t := by
  simp [padNeg, List.length_append, List.length_replicate]
  omega

theorem padNeg_eval {b n t : ℕ} (hb : 2 ≤ b) :
    signedOfDigits (-(b : ℤ)) (padNeg b n t) = n := by
  unfold padNeg
  rw [signedOfDigits_append_replicate_zero, signedOfDigits_negRadixDigits hb]

theorem padNeg_digits_lt {b n t : ℕ} (hb : 2 ≤ b) :
    ∀ d ∈ padNeg b n t, d < b := by
  intro d hd
  simp [padNeg] at hd
  rcases hd with hd | hd
  · exact negRadixDigitsFuel_lt (by omega) _ _ d hd
  · have : d = 0 := hd.2
    omega

theorem neg_pow_even {b t : ℕ} (ht : Even t) :
    (-(b : ℤ)) ^ t = ((b ^ t : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := ht
  have ht2 : t = 2 * k := by omega
  rw [ht2, pow_mul]
  have : (-(b : ℤ)) ^ 2 = (b : ℤ) ^ 2 := by ring
  rw [this, ← pow_mul]
  exact_mod_cast rfl

theorem negativeBlockValue_eq (b : ℕ) (blk : List ℕ) :
    negativeBlockValue b blk = blockRadixValue (-(b : ℤ)) blk := by
  induction blk with
  | nil => rfl
  | cons d ds ih =>
    simp [negativeBlockValue, blockRadixValue, signedOfDigits, ih]

theorem neg_length_le_two_digits {b n : ℕ} (hb : 2 ≤ b) :
    (negRadixDigits b n).length ≤ 2 * (Nat.digits b (n + 1)).length + 10 * b + 8 := by
  have hlen := negRadixDigits_length_le_log hb n
  have hdig : (Nat.digits b (n + 1)).length = Nat.log b (n + 1) + 1 :=
    Nat.length_digits (b := b) (n + 1) (by omega) (by omega)
  omega

/-- Digit length is monotone in the represented number. -/
theorem digits_length_mono_le {b m n : ℕ} (h : m ≤ n) :
    (Nat.digits b m).length ≤ (Nat.digits b n).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact ih.trans (Nat.length_digits_le_length_digits_succ b n)

/-- Even width large enough for the negative-radix expansion of `M` and of smaller values. -/
def negativePadWidth (b M : ℕ) : ℕ :=
  2 * (2 * (Nat.digits b (M + 1)).length + 10 * b + 10)

theorem negativePadWidth_even (b M : ℕ) : Even (negativePadWidth b M) :=
  ⟨2 * (Nat.digits b (M + 1)).length + 10 * b + 10, by
    simp [negativePadWidth]
    ring⟩

theorem negativePadWidth_ge_length {b M : ℕ} (hb : 2 ≤ b) :
    (negRadixDigits b M).length ≤ negativePadWidth b M := by
  have := neg_length_le_two_digits (n := M) hb
  unfold negativePadWidth
  omega

theorem negativePadWidth_ge_small {b M a : ℕ} (hb : 2 ≤ b) (ha : a ≤ M) :
    (negRadixDigits b a).length ≤ negativePadWidth b M := by
  have hlen := neg_length_le_two_digits (n := a) hb
  have hmono' : (Nat.digits b (a + 1)).length ≤ (Nat.digits b (M + 1)).length := by
    have hle : a + 1 ≤ M + 1 := Nat.add_le_add_right ha 1
    exact digits_length_mono_le hle
  unfold negativePadWidth
  omega

end RadixFactorion
