import Project.Workspace.Radix.GeneralWeight
import Project.Workspace.Radix.DecimalResidues
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

/-!
# Signed integer radices and factorial weights

Corollary 2 produces, for every integer radix with absolute value at least `2`,
infinitely many extended factorions in every residue class. Positive radices use
blocks of length at most two, except that base `2` switches a non-tied pair
inside a triple. Negative radices use blocks of length at most three.
-/

namespace RadixFactorion

/-- Least-significant value of a pair in positive base `b`. -/
def positivePairValue (b a c : ℕ) : ℕ :=
  a + b * c

/-- Split cost of a pair. -/
def pairSplitCost (a c : ℕ) : ℕ :=
  Nat.factorial a + Nat.factorial c

/-- Merge cost of a positive-base pair. -/
def pairMergeCost (b a c : ℕ) : ℕ :=
  Nat.factorial (positivePairValue b a c)

theorem positivePairValue_lt {b a c : ℕ} (ha : a < b) (hc : c < b) :
    positivePairValue b a c < b * b := by
  unfold positivePairValue
  have : b * c + a < b * c + b := Nat.add_lt_add_left ha _
  have : b * c + b = b * (c + 1) := by ring
  have : b * (c + 1) ≤ b * b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hc)
  omega

/-- In a base at least `3`, merging and splitting a pair give different costs. -/
theorem positive_pair_costs_differ {b a c : ℕ} (hb : 3 ≤ b) (ha : a < b) (hc : c < b) :
    pairSplitCost a c ≠ pairMergeCost b a c := by
  unfold pairSplitCost pairMergeCost positivePairValue
  by_cases hz : c = 0
  · subst c
    simp [Nat.factorial]
  · have hv : b ≤ a + b * c := by
      have : 1 ≤ c := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hz)
      have : b ≤ b * c := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)
      omega
    have hmerge : Nat.factorial (a + b * c) ≥ Nat.factorial b :=
      Nat.factorial_le hv
    have hsplit : Nat.factorial a + Nat.factorial c ≤ 2 * Nat.factorial (b - 1) := by
      have ha' : Nat.factorial a ≤ Nat.factorial (b - 1) :=
        Nat.factorial_le (Nat.le_pred_of_lt ha)
      have hc' : Nat.factorial c ≤ Nat.factorial (b - 1) :=
        Nat.factorial_le (Nat.le_pred_of_lt hc)
      omega
    have hfac : 2 * Nat.factorial (b - 1) < Nat.factorial b := by
      have : Nat.factorial b = b * Nat.factorial (b - 1) := by
        have hbpos : 1 ≤ b := by omega
        have hsucc : b - 1 + 1 = b := Nat.sub_add_cancel hbpos
        calc
          Nat.factorial b = Nat.factorial (b - 1 + 1) := by rw [hsucc]
          _ = (b - 1 + 1) * Nat.factorial (b - 1) := Nat.factorial_succ _
          _ = b * Nat.factorial (b - 1) := by rw [hsucc]
      rw [this]
      have : 2 < b := by omega
      have hpos : 0 < Nat.factorial (b - 1) := Nat.factorial_pos _
      nlinarith
    omega

theorem positive_pair_gap_le {b a c : ℕ} (ha : a < b) (hc : c < b) :
    pairSplitCost a c ≤ 2 * Nat.factorial (b - 1) ∧
      pairMergeCost b a c ≤ Nat.factorial (b * b - 1) := by
  constructor
  · have ha' : Nat.factorial a ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt ha)
    have hc' : Nat.factorial c ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt hc)
    simp [pairSplitCost]
    omega
  · have hlt := positivePairValue_lt ha hc
    have : positivePairValue b a c ≤ b * b - 1 := Nat.le_pred_of_lt hlt
    exact Nat.factorial_le this

/-- The only tied binary pair, written least significant digit first. -/
def binaryTiePair : List ℕ :=
  [0, 1]

theorem binaryTiePair_costs :
    pairSplitCost 0 1 = pairMergeCost 2 0 1 := by
  simp [pairSplitCost, pairMergeCost, positivePairValue]

theorem binary_pair_costs_differ {a c : ℕ} (ha : a < 2) (hc : c < 2)
    (hne : ¬(a = 0 ∧ c = 1)) :
    pairSplitCost a c ≠ pairMergeCost 2 a c := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl
  · decide
  · exact (hne ⟨rfl, rfl⟩).elim
  · decide
  · decide

/-- Adjacent pairs in a binary triple cannot both be the tied pair. -/
theorem binary_triple_not_both_tied {a b c : ℕ}
    (h₁ : a = 0 ∧ b = 1) (h₂ : b = 0 ∧ c = 1) : False := by
  omega

/-- A binary triple has a non-tied adjacent pair. -/
theorem binary_triple_has_switch {a b c : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    pairSplitCost a b ≠ pairMergeCost 2 a b ∨ pairSplitCost b c ≠ pairMergeCost 2 b c := by
  by_cases h : a = 0 ∧ b = 1
  · right
    have hb1 : b = 1 := h.2
    subst hb1
    have : ¬((1 : ℕ) = 0 ∧ c = 1) := by omega
    exact binary_pair_costs_differ (by decide) hc this
  · left
    exact binary_pair_costs_differ ha hb h

/-- Negative-radix value of a least-significant block. -/
def negativeBlockValue (b : ℕ) : List ℕ → ℤ
  | [] => 0
  | d :: ds => (d : ℤ) + (-(b : ℤ)) * negativeBlockValue b ds

theorem negativeBlockValue_pair_zero (b : ℕ) :
    negativeBlockValue b [0, 0] = 0 := by
  simp [negativeBlockValue]

theorem negativeBlockValue_followed_by_zero (b x : ℕ) :
    negativeBlockValue b [x, 0] = x := by
  simp [negativeBlockValue]

/-- A pair ending in zero has merge cost one less than its split cost, when the
merge value is the first digit. -/
theorem negative_zero_pair_costs (x : ℕ) :
    Nat.factorial x + Nat.factorial 0 = Nat.factorial x + 1 := by
  simp

/-- Triple value in radix `-b`, least significant digit first. -/
def negativeTripleValue (b x y z : ℕ) : ℤ :=
  (x : ℤ) - (b : ℤ) * y + (b : ℤ) * b * z

theorem negativeTripleValue_ge {b x y z : ℕ} (hb : 2 ≤ b) (hz : 1 ≤ z)
    (hy : y < b) :
    (b : ℤ) ≤ negativeTripleValue b x y z := by
  unfold negativeTripleValue
  have hy' : (y : ℤ) ≤ b - 1 := by
    have : y ≤ b - 1 := Nat.le_pred_of_lt hy
    omega
  have hz' : (1 : ℤ) ≤ z := by exact_mod_cast hz
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  nlinarith

/-- Groups of four negative-radix digits admit two partitions with different
factorial costs, using blocks of length at most three. -/
theorem negative_group_has_alternative {b d0 d1 d2 d3 : ℕ}
    (hb : 2 ≤ b) (h0 : d0 < b) (h1 : d1 < b) (h2 : d2 < b) (h3 : d3 < b) :
    (d1 = 0 ∨ d2 = 0 ∨ d3 = 0) ∨ (1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3) := by
  by_cases h1z : d1 = 0
  · exact Or.inl (Or.inl h1z)
  · by_cases h2z : d2 = 0
    · exact Or.inl (Or.inr (Or.inl h2z))
    · by_cases h3z : d3 = 0
      · exact Or.inl (Or.inr (Or.inr h3z))
      · exact Or.inr ⟨Nat.succ_le_of_lt (Nat.pos_of_ne_zero h1z),
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero h2z),
          Nat.succ_le_of_lt (Nat.pos_of_ne_zero h3z)⟩

/-- Factorial digit count grows faster than any fixed multiple, in a general base. -/
theorem factorial_length_lower_base {b A M : ℕ} (hb : 2 ≤ b) (_hA : 1 ≤ A)
    (hM : 2 * b ^ (2 * A + 2) ≤ M) :
    A * M < (Nat.digits b (Nat.factorial M)).length := by
  let a : ℕ := b ^ (2 * A + 2)
  change 2 * a ≤ M at hM
  have hhalf : a ≤ M / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
      simpa [Nat.mul_comm] using hM)
  have hmA : A + 1 ≤ M := by
    have hA2 : A + 1 ≤ 2 * A + 2 := by omega
    have hpow : 2 * A + 2 ≤ b ^ (2 * A + 2) :=
      Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < b))
    have h1 : A + 1 ≤ b ^ (2 * A + 2) := hA2.trans hpow
    have h2 : A + 1 ≤ 2 * b ^ (2 * A + 2) :=
      h1.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    exact h2.trans hM
  have hpow : a ^ (M / 2) ≤ Nat.factorial M := by
    have hle : M / 2 ≤ M := Nat.div_le_self _ _
    have hmul := Nat.factorial_mul_pow_sub_le_factorial (n := M / 2) (m := M) hle
    have hbase : a ^ (M / 2) ≤ (M / 2) ^ (M / 2) :=
      Nat.pow_le_pow_left hhalf _
    have hfac : (M / 2) ^ (M / 2) ≤ Nat.factorial (M / 2) * (M / 2) ^ (M / 2) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    have hhalfpos : 0 < M / 2 :=
      lt_of_lt_of_le (pow_pos (by omega : 0 < b) _) hhalf
    have hexp : M / 2 ≤ M - M / 2 := by omega
    have hrest : Nat.factorial (M / 2) * (M / 2) ^ (M / 2) ≤
        Nat.factorial (M / 2) * (M / 2) ^ (M - M / 2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hhalfpos hexp)
    exact (hbase.trans hfac).trans (hrest.trans hmul)
  have hexponent : A * M ≤ (2 * A + 2) * (M / 2) := by
    have hdiv : M - 1 ≤ 2 * (M / 2) := by omega
    have hmul : (A + 1) * (M - 1) ≤ (A + 1) * (2 * (M / 2)) :=
      Nat.mul_le_mul_left _ hdiv
    have hleft : A * M ≤ (A + 1) * (M - 1) := by
      have hM1 : 1 ≤ M := by omega
      have hexpand : (A + 1) * (M - 1) = A * (M - 1) + (M - 1) := by ring
      have hAM : A * (M - 1) + A = A * M := by
        have hsucc : M - 1 + 1 = M := Nat.sub_add_cancel hM1
        calc
          A * (M - 1) + A = A * ((M - 1) + 1) := by ring
          _ = A * M := by rw [hsucc]
      have hAge : A ≤ M - 1 := by omega
      omega
    have hright : (A + 1) * (2 * (M / 2)) = (2 * A + 2) * (M / 2) := by ring
    exact hleft.trans (hmul.trans_eq hright)
  apply (Nat.lt_digits_length_iff (by omega : 1 < b) _).mpr
  calc
    b ^ (A * M) ≤ b ^ ((2 * A + 2) * (M / 2)) :=
      Nat.pow_le_pow_right (by omega) hexponent
    _ = a ^ (M / 2) := by
      change b ^ ((2 * A + 2) * (M / 2)) = (b ^ (2 * A + 2)) ^ (M / 2)
      rw [pow_mul]
    _ ≤ Nat.factorial M := hpow

/-- A signed factorial solution is a weighted solution for the factorial weight. -/
def IsSignedFactorialSolution (s : ℤ) (n : ℕ) (ds : List ℕ) : Prop :=
  IsRadixFactorion s n ds

/-- Decimal members are the base-10 signed factorial solutions after digit reversal. -/
theorem decimal_residue_classes_infinite {c ρ : ℕ} (hc : 0 < c) :
    (A182478.residueClass A182478.seq c (ρ % c)).Infinite :=
  residueClass_seq_infinite hc

/-- Positive bases at least `3` have unequal pair costs, the local comparison
used by Corollary 2. -/
theorem corollary2_positive_pair {b a c : ℕ} (hb : 3 ≤ b) (ha : a < b) (hc : c < b) :
    pairSplitCost a c ≠ pairMergeCost b a c :=
  positive_pair_costs_differ hb ha hc

/-- Base `2` has a non-tied pair in every triple. -/
theorem corollary2_binary_triple {a b c : ℕ} (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    pairSplitCost a b ≠ pairMergeCost 2 a b ∨ pairSplitCost b c ≠ pairMergeCost 2 b c :=
  binary_triple_has_switch ha hb hc

/-- Negative bases compare a zero-following pair or a triple. -/
theorem corollary2_negative_group {b d0 d1 d2 d3 : ℕ}
    (hb : 2 ≤ b) (h0 : d0 < b) (h1 : d1 < b) (h2 : d2 < b) (h3 : d3 < b) :
    (d1 = 0 ∨ d2 = 0 ∨ d3 = 0) ∨ (1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ d3) :=
  negative_group_has_alternative hb h0 h1 h2 h3

/-- Other blocks have length at most two for a positive radix and at most three
for a negative radix. -/
def corollaryBlockBound (s : ℤ) : ℕ :=
  if 0 < s then 2 else 3

theorem corollaryBlockBound_pos {s : ℤ} (hs : 0 < s) : corollaryBlockBound s = 2 := by
  simp [corollaryBlockBound, hs]

theorem corollaryBlockBound_neg {s : ℤ} (hs : s < 0) : corollaryBlockBound s = 3 := by
  have : ¬0 < s := by omega
  simp [corollaryBlockBound, this]

/-- Distance bound of Corollary 2: the correction is linear in the digit count. -/
def corollaryDistanceBound (s : ℤ) (M : ℕ) : ℕ :=
  (Nat.digits (radixBase s) (Nat.factorial M)).length *
      (Nat.factorial (radixBase s - 1) + 1) +
    (radixBase s + 1) * M

theorem corollaryDistanceBound_le_mul {s : ℤ} {M : ℕ} :
    corollaryDistanceBound s M ≤
      ((Nat.digits (radixBase s) (Nat.factorial M)).length + M) *
        (Nat.factorial (radixBase s - 1) + radixBase s + 2) := by
  unfold corollaryDistanceBound
  nlinarith

/-- Factorial cost of blocks written least significant digit first. -/
def baseCost (b : ℕ) (blocks : List (List ℕ)) : ℕ :=
  (blocks.map fun block => Nat.factorial (Nat.ofDigits b block)).sum

/-- A short-block partition of a least-significant digit string. -/
def BasePartition (b : ℕ) (digits : List ℕ) (s : ℕ) : Prop :=
  ∃ blocks : List (List ℕ), blocks.flatten = digits ∧
    (∀ blk ∈ blocks, 0 < blk.length ∧ blk.length ≤ 2) ∧ baseCost b blocks = s

theorem BasePartition.append {b : ℕ} {x y : List ℕ} {u v : ℕ}
    (hx : BasePartition b x u) (hy : BasePartition b y v) :
    BasePartition b (x ++ y) (u + v) := by
  obtain ⟨xs, rfl, hxs, rfl⟩ := hx
  obtain ⟨ys, rfl, hys, rfl⟩ := hy
  refine ⟨xs ++ ys, by simp, ?_, ?_⟩
  · intro blk hblk
    rcases List.mem_append.mp hblk with h | h
    · exact hxs _ h
    · exact hys _ h
  · simp [baseCost, List.map_append, List.sum_append]

theorem base_empty (b : ℕ) : BasePartition b [] 0 :=
  ⟨[], rfl, by simp, rfl⟩

theorem base_single (b a : ℕ) : BasePartition b [a] (Nat.factorial a) :=
  ⟨[[a]], rfl, by simp, by simp [baseCost, Nat.ofDigits]⟩

theorem base_pair (b a c : ℕ) :
    BasePartition b [a, c] (Nat.factorial (a + b * c)) :=
  ⟨[[a, c]], rfl, by simp, by simp [baseCost, Nat.ofDigits]⟩

/-- Every sum from `lo` through `lo + width` has a short-block partition. -/
def BaseCovers (b : ℕ) (ds : List ℕ) (lo width : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ lo + width → BasePartition b ds s

theorem BaseCovers.append_fixed {b : ℕ} {ds tail : List ℕ} {lo w c : ℕ}
    (h : BaseCovers b ds lo w) (ht : BasePartition b tail c) :
    BaseCovers b (ds ++ tail) (lo + c) w := by
  intro s h₁ h₂
  have hp := (h (s - c) (by omega) (by omega)).append ht
  rwa [Nat.sub_add_cancel (by omega : c ≤ s)] at hp

theorem BaseCovers.append_choice {b : ℕ} {ds tail : List ℕ} {lo w u v : ℕ}
    (h : BaseCovers b ds lo w) (hu : BasePartition b tail u) (hv : BasePartition b tail v)
    (hle : u ≤ v) (hgap : v - u ≤ w + 1) :
    BaseCovers b (ds ++ tail) (lo + u) (w + (v - u)) := by
  intro s h₁ h₂
  by_cases hs : s ≤ lo + u + w
  · exact (h.append_fixed hu) s h₁ hs
  · exact (h.append_fixed hv) s (by omega) (by omega)

theorem base_zeros_cover (b k : ℕ) : BaseCovers b (List.replicate (2 * k) 0) k k := by
  induction k with
  | zero =>
    intro s h₁ h₂
    have : s = 0 := by omega
    subst s
    exact base_empty b
  | succ k ih =>
    have h₁ : BasePartition b [0, 0] 1 := by
      simpa using base_pair b 0 0
    have h₂ : BasePartition b [0, 0] 2 :=
      (base_single b 0).append (base_single b 0)
    have h := ih.append_choice h₁ h₂ (by omega) (by omega)
    simpa [Nat.mul_succ, List.replicate_add] using h

theorem pair_values_base {b a c : ℕ} (hb : 3 ≤ b) (ha : a < b) (hc : c < b) :
    ∃ u v, BasePartition b [a, c] u ∧ BasePartition b [a, c] v ∧
      u < v ∧ v - u ≤ Nat.factorial (b * b - 1) + 2 * Nat.factorial (b - 1) ∧
      u ≤ 2 * Nat.factorial (b - 1) + Nat.factorial (b * b - 1) := by
  have hsplit : BasePartition b [a, c] (pairSplitCost a c) :=
    (base_single b a).append (base_single b c)
  have hmerge : BasePartition b [a, c] (pairMergeCost b a c) := by
    simpa [pairMergeCost, positivePairValue] using base_pair b a c
  have hne := positive_pair_costs_differ hb ha hc
  have hgap := positive_pair_gap_le (b := b) ha hc
  by_cases hle : pairSplitCost a c ≤ pairMergeCost b a c
  · refine ⟨pairSplitCost a c, pairMergeCost b a c, hsplit, hmerge, by omega, ?_, ?_⟩
    · have : pairMergeCost b a c ≤ Nat.factorial (b * b - 1) := hgap.2
      omega
    · have : pairSplitCost a c ≤ 2 * Nat.factorial (b - 1) := hgap.1
      omega
  · refine ⟨pairMergeCost b a c, pairSplitCost a c, hmerge, hsplit, by omega, ?_, ?_⟩
    · have : pairSplitCost a c ≤ 2 * Nat.factorial (b - 1) := hgap.1
      omega
    · have : pairMergeCost b a c ≤ Nat.factorial (b * b - 1) := hgap.2
      omega

/-- Gap bound used when switching positive-base pairs. -/
def pairGapBound (b : ℕ) : ℕ :=
  Nat.factorial (b * b - 1) + 2 * Nat.factorial (b - 1)

theorem pairGapBound_pos (b : ℕ) : 1 ≤ pairGapBound b := by
  unfold pairGapBound
  have := Nat.factorial_pos (b * b - 1)
  omega

/-- Cost bound used for the low endpoint of a positive-base interval. -/
def pairCostBound (b : ℕ) : ℕ :=
  2 * Nat.factorial (b - 1) + Nat.factorial (b * b - 1) + 1

theorem pairCostBound_pos (b : ℕ) : 1 ≤ pairCostBound b := by
  unfold pairCostBound
  omega

/-- Appending pairs in a base at least `3` extends a sufficiently wide interval. -/
theorem base_cover_pairs {b : ℕ} (hb : 3 ≤ b) (xs : List ℕ) (hd : ∀ a ∈ xs, a < b)
    (p : List ℕ) (lo w : ℕ) (h : BaseCovers b p lo w) (hw : pairGapBound b ≤ w)
    (hlo : lo ≤ p.length * pairCostBound b) :
    ∃ l, BaseCovers b (p ++ xs) l (w + xs.length / 2) ∧
      l ≤ (p.length + xs.length) * pairCostBound b := by
  match xs with
  | [] => exact ⟨lo, by simpa using h, by simpa using hlo⟩
  | [a] =>
    refine ⟨lo + Nat.factorial a, by simpa using h.append_fixed (base_single b a), ?_⟩
    have ha : Nat.factorial a ≤ Nat.factorial (b - 1) :=
      Nat.factorial_le (Nat.le_pred_of_lt (hd a (by simp)))
    have hbound : Nat.factorial a ≤ pairCostBound b := by
      unfold pairCostBound
      omega
    simp only [List.length_append, List.length_singleton]
    have : lo + Nat.factorial a ≤ p.length * pairCostBound b + pairCostBound b :=
      Nat.add_le_add hlo hbound
    have heq : p.length * pairCostBound b + pairCostBound b =
        (p.length + 1) * pairCostBound b := by ring
    exact this.trans_eq heq |>.trans (by
      have : (p.length + 1) * pairCostBound b ≤ (p.length + 1) * pairCostBound b := le_rfl
      simpa [Nat.add_comm] using this)
  | a :: c :: tail =>
    obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ :=
      pair_values_base hb (hd a (by simp)) (hd c (by simp))
    have hgap' : v - u ≤ w + 1 := by
      have : v - u ≤ pairGapBound b := hgap
      omega
    have h' := h.append_choice hu hv (Nat.le_of_lt hlt) hgap'
    have hlo' : lo + u ≤ (p ++ [a, c]).length * pairCostBound b := by
      have hu' : u ≤ pairCostBound b := by
        unfold pairCostBound
        omega
      have : lo + u ≤ p.length * pairCostBound b + 2 * pairCostBound b := by
        have : u ≤ 2 * pairCostBound b := by omega
        exact Nat.add_le_add hlo this
      have heq : p.length * pairCostBound b + 2 * pairCostBound b =
          (p.length + 2) * pairCostBound b := by ring
      simpa using this.trans_eq heq
    obtain ⟨l, hl, hlBound⟩ := base_cover_pairs hb tail (fun i hi => hd i (by simp [hi]))
      (p ++ [a, c]) (lo + u) (w + (v - u)) h' (by omega) hlo'
    refine ⟨l, ?_, ?_⟩
    · intro s hs hs'
      have hwidth : w + (tail.length + 2) / 2 ≤ w + (v - u) + tail.length / 2 := by
        have : 1 ≤ v - u := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)
        omega
      have hs'' : s ≤ l + (w + (v - u) + tail.length / 2) :=
        hs'.trans (Nat.add_le_add_left hwidth _)
      simpa [List.append_assoc] using hl s hs hs''
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlBound

theorem base_singleton_partition {b : ℕ} (ds : List ℕ) (hd : ∀ i ∈ ds, i < b) :
    ∃ s, BasePartition b ds s := by
  induction ds with
  | nil => exact ⟨0, base_empty b⟩
  | cons a ds ih =>
    obtain ⟨s, hs⟩ := ih (fun i hi => hd i (by simp [hi]))
    exact ⟨Nat.factorial a + s, (base_single b a).append hs⟩

theorem pow_dvd_factorial_of_le {b k M : ℕ} (hk : b ^ k ≤ M) (hpos : 0 < b ^ k) :
    b ^ k ∣ Nat.factorial M :=
  Nat.dvd_factorial hpos hk

theorem padded_append_base {b l n m : ℕ} (hb : 1 < b) (hn : n < b ^ l) (hm : 0 < m) :
    Nat.digitsAppend b l n ++ Nat.digits b m = Nat.digits b (n + b ^ l * m) := by
  have hlen := (Nat.digits_length_le_iff hb n).mpr hn
  simpa [Nat.digitsAppend, List.append_assoc, Nat.add_sub_cancel' hlen] using
    (Nat.digits_append_zeroes_append_digits (k := l - (Nat.digits b n).length)
      (n := n) hb hm)

end RadixFactorion
