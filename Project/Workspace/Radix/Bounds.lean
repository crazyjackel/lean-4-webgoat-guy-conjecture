import Project.Workspace.Radix.Carlitz

/-!
# Explicit threshold for signed integer radices

Proposition 5 gives constants depending on the base size `b` and the modulus
`c`. The threshold `b ^ E` is large enough for the suffix, reservoir, and
interval estimates used by Corollary 2.
-/

namespace RadixFactorion

/-- Digit-weight bound `F = (b - 1)!`. -/
def thresholdF (b : ℕ) : ℕ :=
  Nat.factorial (b - 1)

/-- Difference bound `K = (b^3 - 1)!`. -/
def thresholdK (b : ℕ) : ℕ :=
  Nat.factorial (b ^ 3 - 1)

/-- Place-value constant `C = b(b + 1)`. -/
def thresholdC (b : ℕ) : ℕ :=
  b * (b + 1)

/-- Interval constant `A = 24(c C + 2)`. -/
def thresholdA (b c : ℕ) : ℕ :=
  24 * (c * thresholdC b + 2)

/-- Exponent `E` of Proposition 5. -/
def thresholdE (b c : ℕ) : ℕ :=
  max 4
    (max (thresholdA b c + 1)
      (max (32 * b * thresholdF b)
        (max (8 * b * (thresholdK b + 1))
          ((b + 1) * (2 * thresholdF b + c * thresholdC b) + 1))))

/-- Explicit threshold `b ^ E`. -/
def explicitThreshold (b c : ℕ) : ℕ :=
  b ^ thresholdE b c

theorem thresholdE_ge_four (b c : ℕ) : 4 ≤ thresholdE b c :=
  le_max_left _ _

theorem thresholdE_ge_A (b c : ℕ) : thresholdA b c + 1 ≤ thresholdE b c :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem thresholdE_ge_F (b c : ℕ) : 32 * b * thresholdF b ≤ thresholdE b c :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem thresholdE_ge_K (b c : ℕ) : 8 * b * (thresholdK b + 1) ≤ thresholdE b c :=
  (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem thresholdE_ge_suffix (b c : ℕ) :
    (b + 1) * (2 * thresholdF b + c * thresholdC b) + 1 ≤ thresholdE b c :=
  (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem explicitThreshold_pos {b c : ℕ} (hb : 2 ≤ b) : 0 < explicitThreshold b c :=
  pow_pos (by omega) _

/-- A parameter at least the explicit threshold is at least `b ^ 4`. -/
theorem explicitThreshold_ge_pow_four {b c M : ℕ} (hb : 2 ≤ b)
    (hM : explicitThreshold b c ≤ M) : b ^ 4 ≤ M := by
  have : b ^ 4 ≤ b ^ thresholdE b c :=
    Nat.pow_le_pow_right (by omega) (thresholdE_ge_four b c)
  exact this.trans hM

/-- The logarithm bound used by Proposition 5: if `M ≥ b ^ E`, then
`⌊log_b M⌋ ≥ E` once `M` is positive. -/
theorem log_ge_thresholdE {b c M : ℕ} (hb : 2 ≤ b)
    (hM : explicitThreshold b c ≤ M) : thresholdE b c ≤ Nat.log b M := by
  have hMpos : M ≠ 0 := by
    have : 0 < explicitThreshold b c := explicitThreshold_pos hb
    omega
  exact (Nat.le_log_iff_pow_le (by omega : 1 < b) hMpos).mpr hM

/-- The suffix width `4d` is controlled by the logarithm once `d ≤ e + 3`. -/
theorem suffix_width_le {d e : ℕ} (hd : d ≤ e + 3) : 4 * d ≤ 4 * (e + 3) :=
  Nat.mul_le_mul_left _ hd

/-- The reservoir width `2K` is bounded by the threshold constants. -/
theorem reservoir_width_bound (b : ℕ) : 2 * thresholdK b ≤ 2 * Nat.factorial (b ^ 3 - 1) :=
  le_rfl

/-- Proposition 5 applies from the explicit threshold onward. -/
theorem proposition5_threshold {b c M : ℕ} (hb : 2 ≤ b)
    (hM : explicitThreshold b c ≤ M) :
    b ^ 4 ≤ M ∧ thresholdE b c ≤ Nat.log b M :=
  ⟨explicitThreshold_ge_pow_four hb hM, log_ge_thresholdE hb hM⟩

/-- The constructed positive-base threshold is the explicit maximum used by the
positive-radix construction. -/
theorem positive_threshold_explicit (b c : ℕ) :
    positiveConstructionThreshold b c =
      max (2 * b ^ (2 * positiveWidthFactor b c + 2))
        (max (c + 1)
          (max (b ^ (2 * (4 * b * b * (pairGapBound b + 2)) + 2))
            (max ((4 * b * b * (pairGapBound b + 2)) *
                (2 * (4 * b * b * (pairGapBound b + 2)) + 2))
              (max (b ^ (2 * (pairCostBound b + c + 3) + 2))
                (max ((pairCostBound b + c + 3) *
                    (2 * (pairCostBound b + c + 3) + 2))
                  (max (pairGapBound b + 1) (b + 2))))))) :=
  rfl

end RadixFactorion
