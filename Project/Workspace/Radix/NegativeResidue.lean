import Project.Workspace.Radix.NegativeConstruct
import Project.Workspace.Radix.PositiveConstruction
import Mathlib.Tactic.Ring

/-!
# Negative-radix residue classes

For every base `b ≥ 2`, the radix `-b` has infinitely many factorial solutions
in every residue class. The constructed solution ends in the parameter `M`,
and the other blocks have length at most three.

Digits are stored least significant first. The final block is the negative-radix
expansion of `M`, padded to an even width. The correction parameter is written
in the following even block, then a reservoir of zeros, then the negative-radix
digits of the cofactor of `M!`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace RadixFactorion

/-- Evaluation of the negative-radix layout used by the residue construction. -/
theorem signedOfDigits_neg_layout {b M a x tM ta k : ℕ}
    (hb : 2 ≤ b) (htM : Even tM) (hta : Even ta)
    (hMlen : (negRadixDigits b M).length ≤ tM)
    (halen : (negRadixDigits b a).length ≤ ta) :
    signedOfDigits (-(b : ℤ))
        (padNeg b M tM ++ padNeg b a ta ++ List.replicate (2 * k) 0 ++
          negRadixDigits b x) =
      (M : ℤ) + ((b ^ tM : ℕ) : ℤ) * a +
        ((b ^ (tM + ta + 2 * k) : ℕ) : ℤ) * x := by
  have hM := padNeg_eval (b := b) (n := M) (t := tM) hb
  have ha := padNeg_eval (b := b) (n := a) (t := ta) hb
  have hx := signedOfDigits_negRadixDigits hb x
  have hlenM := padNeg_length (b := b) (n := M) (t := tM) hMlen
  have hlenA := padNeg_length (b := b) (n := a) (t := ta) halen
  have hzero : signedOfDigits (-(b : ℤ)) (List.replicate (2 * k) 0) = 0 := by
    have := signedOfDigits_append_replicate_zero (-(b : ℤ)) [] (2 * k)
    simpa [signedOfDigits] using this
  rw [signedOfDigits_append, signedOfDigits_append, signedOfDigits_append]
  rw [hM, ha, hzero, hx, hlenM]
  simp [List.length_append, hlenM, hlenA, List.length_replicate]
  have hpowM : (-(b : ℤ)) ^ tM = ((b ^ tM : ℕ) : ℤ) := neg_pow_even htM
  have hpowA : (-(b : ℤ)) ^ (tM + ta) = ((b ^ (tM + ta) : ℕ) : ℤ) :=
    neg_pow_even (htM.add hta)
  have hpowZ : (-(b : ℤ)) ^ (tM + ta + 2 * k) =
      ((b ^ (tM + ta + 2 * k) : ℕ) : ℤ) :=
    neg_pow_even ((htM.add hta).add ⟨k, by ring⟩)
  rw [hpowM]
  have hassoc : tM + (ta + 2 * k) = tM + ta + 2 * k := by omega
  rw [hassoc, hpowZ]
  push_cast
  ring

/-- Digit length grows by at most one when the argument increases by one. -/
theorem digits_length_succ_le {b n : ℕ} (hb : 2 ≤ b) :
    (Nat.digits b (n + 1)).length ≤ (Nat.digits b n).length + 1 := by
  by_cases hn : n = 0
  · subst hn
    have h1 : (Nat.digits b 1).length = 1 := by
      rw [Nat.length_digits (b := b) (n := 1) (by omega) (by decide)]
      simp
    simp [h1, Nat.digits_zero]
  · have hlen1 : (Nat.digits b (n + 1)).length = Nat.log b (n + 1) + 1 :=
      Nat.length_digits (b := b) (n := n + 1) (by omega) (by omega)
    have hlen0 : (Nat.digits b n).length = Nat.log b n + 1 :=
      Nat.length_digits (b := b) (n := n) (by omega) hn
    have hle : n + 1 ≤ b * n := by
      have : n + 1 ≤ 2 * n := by omega
      exact this.trans (Nat.mul_le_mul_right n hb)
    have hlog : Nat.log b (n + 1) ≤ Nat.log b (b * n) := Nat.log_mono_right hle
    have hbase : Nat.log b (b * n) = Nat.log b n + 1 := by
      rw [Nat.mul_comm]
      exact Nat.log_mul_base (by omega) hn
    omega

/-- Negative-radix length of a value at most `M!` is controlled by the digit length of `M!`. -/
theorem neg_length_le_factorial_digits {b M x : ℕ} (hb : 2 ≤ b)
    (hx : x ≤ Nat.factorial M) :
    (negRadixDigits b x).length ≤
      2 * ((Nat.digits b (Nat.factorial M)).length + 1) + 10 * b + 8 := by
  have hlen := neg_length_le_two_digits (n := x) hb
  have hmono : (Nat.digits b (x + 1)).length ≤ (Nat.digits b (Nat.factorial M + 1)).length :=
    digits_length_mono_le (Nat.add_le_add_right hx 1)
  have hsucc := digits_length_succ_le (b := b) (n := Nat.factorial M) hb
  omega

/-- A positive natural is smaller than the place value of its padded negative expansion. -/
theorem lt_neg_place {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) :
    M < b ^ negEvenWidth b M := by
  have hdig : ∀ d ∈ negRadixDigits b M, d < b :=
    fun d hd => negRadixDigitsFuel_lt (by omega) _ _ d hd
  have habs := signedOfDigits_neg_natAbs_le (b := b) (by omega) (negRadixDigits b M) hdig
  have heval := signedOfDigits_negRadixDigits hb M
  have hxabs : (signedOfDigits (-(b : ℤ)) (negRadixDigits b M)).natAbs = M := by
    rw [heval]
    exact Int.natAbs_natCast M
  have hxle : M ≤ b ^ (negRadixDigits b M).length - 1 := by
    simpa [hxabs] using habs
  have hlenpos : 0 < (negRadixDigits b M).length :=
    negRadixDigits_length_pos (by omega)
  have hpowpos : 1 ≤ b ^ (negRadixDigits b M).length :=
    Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hlt : M < b ^ (negRadixDigits b M).length := by omega
  have hle : b ^ (negRadixDigits b M).length ≤ b ^ negEvenWidth b M :=
    Nat.pow_le_pow_right (by omega) (negEvenWidth_ge b M)
  exact hlt.trans_le hle

/-- Padding width written through the logarithm. -/
theorem negativePadWidth_eq_log {b S : ℕ} (hb : 2 ≤ b) :
    negativePadWidth b S = 4 * (Nat.log b (S + 1) + 1) + 20 * b + 20 := by
  have hlen : (Nat.digits b (S + 1)).length = Nat.log b (S + 1) + 1 :=
    Nat.length_digits (b := b) (n := S + 1) (by omega) (by omega)
  unfold negativePadWidth
  rw [hlen]
  ring

/-- Threshold above which a padding width times a fixed factor is smaller than its argument. -/
def padWidthThreshold (b F : ℕ) : ℕ :=
  let K := 8 * (F + 1) * (b + 2) + 40
  let C := 2 * (K + 1) + 2
  K * (2 * C + 4) + K + 16

theorem padWidthThreshold_pos (b F : ℕ) : 1 ≤ padWidthThreshold b F := by
  change 1 ≤
    (8 * (F + 1) * (b + 2) + 40) *
        (2 * (2 * (8 * (F + 1) * (b + 2) + 40 + 1) + 2) + 4) +
      (8 * (F + 1) * (b + 2) + 40) + 16
  omega

/-- For large arguments, the logarithm is at most the argument divided by a fixed factor. -/
theorem log_le_div_of_large {b F V : ℕ} (hb : 2 ≤ b)
    (hV : padWidthThreshold b F ≤ V) :
    Nat.log b (V + 1) ≤ V / (8 * (F + 1) * (b + 2) + 40) := by
  let K := 8 * (F + 1) * (b + 2) + 40
  let C := 2 * (K + 1) + 2
  have hK : 1 ≤ K := by
    change 1 ≤ 8 * (F + 1) * (b + 2) + 40
    omega
  have hVbig : K * (2 * C + 4) + K + 16 ≤ V := by
    change padWidthThreshold b F ≤ V at hV
    simpa [padWidthThreshold, K, C] using hV
  have hdiv : 2 * C + 4 ≤ V / K := by
    have hmul : K * (2 * C + 4) ≤ V :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hVbig)
    exact (Nat.le_div_iff_mul_le (Nat.succ_le_iff.mp hK)).mpr (by
      simpa [Nat.mul_comm] using hmul)
  have hdivpos : 2 ≤ V / K :=
    (by omega : 2 ≤ 2 * C + 4).trans hdiv
  have hCbound : V + 1 ≤ C * (V / K) := by
    have hmod : V % K < K := Nat.mod_lt V (Nat.succ_le_iff.mp hK)
    have hsplit : K * (V / K) + V % K = V := Nat.div_add_mod V K
    have hle : V + 1 ≤ K * (V / K) + K := by
      have hmod1 : V % K + 1 ≤ K := Nat.succ_le_of_lt hmod
      have : V + 1 = K * (V / K) + (V % K + 1) := by omega
      exact this.trans_le (Nat.add_le_add_left hmod1 _)
    have hstep : K * (V / K) + K ≤ (K + 1) * (V / K + 1) := by
      have : K * (V / K) + K = K * (V / K + 1) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have htwo : V / K + 1 ≤ 2 * (V / K) := by
      have hpos : 1 ≤ V / K := (by decide : 1 ≤ 2).trans hdivpos
      have : V / K + 1 ≤ V / K + V / K := Nat.add_le_add_left hpos _
      have : V / K + V / K = 2 * (V / K) := by ring
      omega
    have hmul2 : (K + 1) * (V / K + 1) ≤ (K + 1) * (2 * (V / K)) :=
      Nat.mul_le_mul_left _ htwo
    have heq : (K + 1) * (2 * (V / K)) = 2 * (K + 1) * (V / K) := by ring
    have hC : 2 * (K + 1) ≤ C := by
      change 2 * (K + 1) ≤ 2 * (K + 1) + 2
      exact Nat.le_add_right _ _
    have hmulC : 2 * (K + 1) * (V / K) ≤ C * (V / K) := Nat.mul_le_mul_right _ hC
    exact hle.trans (hstep.trans (hmul2.trans (heq.trans_le hmulC)))
  have hlin : C * (V / K) ≤ 2 ^ ((V / K) - 1) :=
    linear_le_two_pow ((Nat.le_succ _).trans hdiv)
  have hpow : 2 ^ ((V / K) - 1) ≤ b ^ (V / K) := by
    have hbase : 2 ^ ((V / K) - 1) ≤ b ^ ((V / K) - 1) := Nat.pow_le_pow_left hb _
    have hexp : (V / K) - 1 ≤ V / K := Nat.sub_le _ _
    exact hbase.trans (Nat.pow_le_pow_right (by omega) hexp)
  have hlepow : V + 1 ≤ b ^ (V / K) := hCbound.trans (hlin.trans hpow)
  have hlog : Nat.log b (V + 1) ≤ V / K := by
    by_contra h
    have hlt : V / K < Nat.log b (V + 1) := Nat.lt_of_not_ge h
    have hpowle : b ^ (V / K + 1) ≤ b ^ Nat.log b (V + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hself : b ^ Nat.log b (V + 1) ≤ V + 1 :=
      Nat.pow_log_le_self b (by omega)
    have hstrict : V + 1 < b ^ (V / K + 1) := by
      have : b ^ (V / K) < b ^ (V / K + 1) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      exact lt_of_le_of_lt hlepow this
    have : b ^ (V / K + 1) ≤ V + 1 := hpowle.trans hself
    omega
  simpa [K] using hlog

/-- A large padding width, multiplied by a fixed factor, stays below its argument. -/
theorem negativePadWidth_mul_le {b F V : ℕ} (hb : 2 ≤ b)
    (hV : padWidthThreshold b F ≤ V) :
    negativePadWidth b V * (F + 1) ≤ V / 2 + (F + 1) * (20 * b + 28) := by
  let K := 8 * (F + 1) * (b + 2) + 40
  have hlog := log_le_div_of_large (b := b) (F := F) (V := V) hb hV
  have hwidth : negativePadWidth b V ≤ 4 * (V / K + 1) + 20 * b + 20 := by
    rw [negativePadWidth_eq_log hb]
    have : Nat.log b (V + 1) ≤ V / K := by simpa [K] using hlog
    omega
  have hmul : negativePadWidth b V * (F + 1) ≤
      (4 * (V / K + 1) + 20 * b + 20) * (F + 1) :=
    Nat.mul_le_mul_right _ hwidth
  have hexpand : (4 * (V / K + 1) + 20 * b + 20) * (F + 1) =
      4 * (F + 1) * (V / K) + (F + 1) * (20 * b + 24) := by
    ring
  have hhalf : 4 * (F + 1) * (V / K) ≤ V / 2 + 4 * (F + 1) := by
    have hK : 8 * (F + 1) ≤ K := by
      change 8 * (F + 1) ≤ 8 * (F + 1) * (b + 2) + 40
      have : 8 * (F + 1) ≤ 8 * (F + 1) * (b + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact this.trans (Nat.le_add_right _ _)
    have hprod : 8 * (F + 1) * (V / K) ≤ K * (V / K) :=
      Nat.mul_le_mul_right _ hK
    have hKV : K * (V / K) ≤ V := Nat.mul_div_le V K
    have hle : 8 * (F + 1) * (V / K) ≤ V := hprod.trans hKV
    have htwice : 4 * (F + 1) * (V / K) * 2 ≤ V := by
      have : 4 * (F + 1) * (V / K) * 2 = 8 * (F + 1) * (V / K) := by ring
      exact this.trans_le hle
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr htwice |>.trans
      (Nat.le_add_right _ _)
  have hsum : negativePadWidth b V * (F + 1) ≤
      4 * (F + 1) * (V / K) + (F + 1) * (20 * b + 24) :=
    hmul.trans_eq hexpand
  have hadd := Nat.add_le_add_right hhalf ((F + 1) * (20 * b + 24))
  have hconst : 4 * (F + 1) + (F + 1) * (20 * b + 24) ≤ (F + 1) * (20 * b + 28) := by
    have : 4 * (F + 1) + (F + 1) * (20 * b + 24) = (F + 1) * (20 * b + 28) := by ring
    exact le_of_eq this
  have := hsum.trans hadd
  have hreassoc :
      V / 2 + 4 * (F + 1) + (F + 1) * (20 * b + 24) =
        V / 2 + (4 * (F + 1) + (F + 1) * (20 * b + 24)) := by
    omega
  exact this.trans (hreassoc.trans_le (Nat.add_le_add_left hconst _))

/-- Logarithm of a product is controlled by the logarithms of the factors. -/
theorem log_mul_le {b x y : ℕ} (hb : 2 ≤ b) (hx : x ≠ 0) (hy : y ≠ 0) :
    Nat.log b (x * y) ≤ Nat.log b x + Nat.log b y + 1 := by
  have hxle : x < b ^ (Nat.log b x + 1) := Nat.lt_pow_succ_log_self (by omega) x
  have hyle : y < b ^ (Nat.log b y + 1) := Nat.lt_pow_succ_log_self (by omega) y
  have hmul : x * y < b ^ (Nat.log b x + 1) * b ^ (Nat.log b y + 1) :=
    Nat.mul_lt_mul'' hxle hyle
  have hpow : b ^ (Nat.log b x + 1) * b ^ (Nat.log b y + 1) =
      b ^ (Nat.log b x + Nat.log b y + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hlt : x * y < b ^ (Nat.log b x + Nat.log b y + 2) := by
    simpa [hpow] using hmul
  by_contra h
  have hge : Nat.log b x + Nat.log b y + 2 ≤ Nat.log b (x * y) := by omega
  have hpowle : b ^ (Nat.log b x + Nat.log b y + 2) ≤ b ^ Nat.log b (x * y) :=
    Nat.pow_le_pow_right (by omega) hge
  have hself : b ^ Nat.log b (x * y) ≤ x * y :=
    Nat.pow_log_le_self b (Nat.mul_ne_zero hx hy)
  omega

/-- Constant controlling the logarithm of the reserved correction width. -/
def negativeLogConst (b c : ℕ) : ℕ :=
  let F := Nat.factorial (b - 1)
  let CL := (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b)
  padWidthThreshold b F + 2 * (CL + c + (F + 1) * (20 * b + 28) + 8) + CL + 8

theorem negativeLogConst_pos (b c : ℕ) : 1 ≤ negativeLogConst b c := by
  have := padWidthThreshold_pos b (Nat.factorial (b - 1))
  change 1 ≤
    padWidthThreshold b (Nat.factorial (b - 1)) +
      2 * ((2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + c +
        (Nat.factorial (b - 1) + 1) * (20 * b + 28) + 8) +
      (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + 8
  omega

/-- Width multiplier for the negative-radix residue construction. -/
def negativeResidueWidthFactor (b c : ℕ) : ℕ :=
  32 * ((c + 2) * b * negPlaceConst b +
    (Nat.factorial (b - 1) + 1) * (8 * negativeLogConst b c + 20 * b + 80) +
    negLenAdd b + negGapBound b + negativeLogConst b c +
    c + b + 80)

theorem negativeResidueWidthFactor_pos (b c : ℕ) : 1 ≤ negativeResidueWidthFactor b c := by
  unfold negativeResidueWidthFactor
  omega

/-- Threshold above which the negative-radix residue construction applies. -/
def negativeResidueThreshold (b c : ℕ) : ℕ :=
  let A := negativeResidueWidthFactor b c
  let Cdiv := b * b * (A + 8)
  max (2 * b ^ (2 * A + 2))
    (max (c + 1)
      (max (b ^ (2 * Cdiv + 2))
        (max (Cdiv * (2 * Cdiv + 2))
          (max (b ^ (2 * A + 2))
            (max (A * (2 * A + 2))
              (max (padWidthThreshold b (Nat.factorial (b - 1)) + 2)
                (max (negGapBound b + 2) (b + 4))))))))

/-- The reserved correction block costs at most the available width factor. -/
theorem negative_pad_cost_le_width {b c d : ℕ} (hd : 1 ≤ d) :
    (8 * d + 4 * negativeLogConst b c + 20 * b + 56) * Nat.factorial (b - 1) ≤
      negativeResidueWidthFactor b c * d := by
  let F := Nat.factorial (b - 1)
  let Q := negativeLogConst b c
  have hcoeff :
      (8 + 4 * Q + 20 * b + 56) * F ≤ negativeResidueWidthFactor b c := by
    have hinner :
        (8 + 4 * Q + 20 * b + 56) * F ≤
          (F + 1) * (8 * Q + 20 * b + 80) := by
      have hleft : (8 + 4 * Q + 20 * b + 56) * F ≤ (8 * Q + 20 * b + 80) * F :=
        Nat.mul_le_mul_right _ (by omega)
      have hright : (8 * Q + 20 * b + 80) * F ≤ (8 * Q + 20 * b + 80) * (F + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      have := hleft.trans hright
      simpa [Nat.mul_comm] using this
    have hpart :
        (F + 1) * (8 * Q + 20 * b + 80) ≤
          (c + 2) * b * negPlaceConst b +
            (F + 1) * (8 * Q + 20 * b + 80) +
            negLenAdd b + negGapBound b + Q + c + b + 80 := by
      omega
    have hmul := hinner.trans hpart
    have hA : negativeResidueWidthFactor b c =
        32 * ((c + 2) * b * negPlaceConst b +
          (F + 1) * (8 * Q + 20 * b + 80) +
          negLenAdd b + negGapBound b + Q + c + b + 80) := by
      simp [negativeResidueWidthFactor, F, Q]
    rw [hA]
    exact hmul.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hleft :
      (8 * d + 4 * Q + 20 * b + 56) * F ≤
        ((8 + 4 * Q + 20 * b + 56) * F) * d := by
    have hconst : 4 * Q + 20 * b + 56 ≤ (4 * Q + 20 * b + 56) * d :=
      Nat.le_mul_of_pos_right _ hd
    have hsum : 8 * d + 4 * Q + 20 * b + 56 ≤ (8 + 4 * Q + 20 * b + 56) * d := by
      have hexpand : (8 + 4 * Q + 20 * b + 56) * d =
          8 * d + (4 * Q + 20 * b + 56) * d := by ring
      rw [hexpand]
      omega
    have := Nat.mul_le_mul_right F hsum
    have heq : ((8 + 4 * Q + 20 * b + 56) * d) * F =
        ((8 + 4 * Q + 20 * b + 56) * F) * d := by ring
    exact this.trans_eq heq
  exact hleft.trans (Nat.mul_le_mul_right _ hcoeff)

/-- The correction and place bounds fit inside one quarter of the width factor. -/
theorem negative_width_quarter_bound (b c M : ℕ) :
    M + (c + 1) * b * negPlaceConst b * M + M + 8 ≤
      (negativeResidueWidthFactor b c / 4) * M ∨ M = 0 := by
  by_cases hM : M = 0
  · exact Or.inr hM
  · refine Or.inl ?_
    have hMpos : 1 ≤ M := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hM)
    let P := negPlaceConst b
    let inner :=
      (c + 2) * b * P +
        (Nat.factorial (b - 1) + 1) * (8 * negativeLogConst b c + 20 * b + 80) +
        negLenAdd b + negGapBound b + negativeLogConst b c + c + b + 80
    have hA4 : negativeResidueWidthFactor b c / 4 = 8 * inner := by
      have hA : negativeResidueWidthFactor b c = 32 * inner := by
        simp [negativeResidueWidthFactor, inner, P]
      rw [hA]
      have : 32 * inner = 4 * (8 * inner) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hplace : (c + 1) * b * P ≤ (c + 2) * b * P :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hinner : (c + 2) * b * P ≤ inner := by
      dsimp [inner]
      omega
    have hsum : 2 + (c + 1) * b * P + 8 ≤ 8 * inner := by
      have : 2 + (c + 1) * b * P + 8 ≤ 10 + (c + 2) * b * P := by omega
      have h10 : 10 ≤ 7 * inner := by
        have : 2 ≤ inner := by
          have : 80 ≤ inner := by
            dsimp [inner]
            omega
          omega
        omega
      have : 10 + (c + 2) * b * P ≤ 7 * inner + inner :=
        Nat.add_le_add h10 hinner
      have : 7 * inner + inner = 8 * inner := by ring
      omega
    have hleft : M + (c + 1) * b * P * M + M + 8 ≤
        (2 + (c + 1) * b * P + 8) * M := by
      have h8 : 8 ≤ 8 * M := Nat.le_mul_of_pos_right _ hMpos
      have hexpand : (2 + (c + 1) * b * P + 8) * M =
          2 * M + (c + 1) * b * P * M + 8 * M := by ring
      rw [hexpand]
      omega
    have := hleft.trans (Nat.mul_le_mul_right _ hsum)
    rw [hA4]
    simpa [P, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this

/-- Negative-radix construction whose correction is congruent to `M` modulo `c`. -/
theorem constructNegative {b M c : ℕ} (hb : 2 ≤ b) (hc : 0 < c)
    (hM : negativeResidueThreshold b c ≤ M) :
    ∃ r : ℕ, ∃ ds : List ℕ,
      IsRadixFactorion (-(b : ℤ)) (Nat.factorial M + r) ds ∧
      r % c = M % c ∧
      (Nat.factorial M + r) % c = M % c := by
  let A := negativeResidueWidthFactor b c
  let Cdiv := b * b * (A + 8)
  have hMA : 2 * b ^ (2 * A + 2) ≤ M := (le_max_left _ _).trans hM
  have hMc : c + 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMdivPow : b ^ (2 * Cdiv + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMdivLin : Cdiv * (2 * Cdiv + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
  have hMdigPow : b ^ (2 * A + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM))))
  have hMdigLin : A * (2 * A + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))))
  have hMpos : 0 < M := by omega
  let k := negGapBound b
  let tM := negEvenWidth b M
  let B := b ^ tM
  let F := Nat.factorial (b - 1)
  let D := (Nat.digits b (Nat.factorial M)).length
  let Lmax := (2 * k + 2 * (D + 1) + 10 * b + 8) * (4 * negCostBound b)
  let V := padWidthThreshold b F +
    2 * (Lmax + c + (F + 1) * (20 * b + 28) + 8)
  let ta := negativePadWidth b V
  let z := tM + ta + 2 * k
  have htMeven : Even tM := negEvenWidth_even b M
  have htaeven : Even ta := negativePadWidth_even b V
  have hBpos : 0 < B := pow_pos (by omega) _
  have htMlen : (negRadixDigits b M).length ≤ tM := negEvenWidth_ge b M
  have hMB : M < B := lt_neg_place hb hMpos
  have hdle : Cdiv * (Nat.digits b M).length ≤ M :=
    digit_length_mul_le hb (max_le hMdivPow hMdivLin)
  have hdig : A * (Nat.digits b M).length ≤ M :=
    digit_length_mul_le hb (max_le hMdigPow hMdigLin)
  have hdpos : 1 ≤ (Nat.digits b M).length := by
    have : M ≠ 0 := by omega
    exact Nat.succ_le_of_lt (List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr this))
  have hVge : padWidthThreshold b F ≤ V := by
    unfold V
    exact Nat.le_add_right _ _
  have htaBound : ta * (F + 1) ≤ V / 2 + (F + 1) * (20 * b + 28) :=
    negativePadWidth_mul_le hb hVge
  have hDle : D ≤ (Nat.digits b M).length * M :=
    factorial_length_upper_base hb (by omega)
  have hDsq : D ≤ (M + 1) * M := by
    have hlen : (Nat.digits b M).length ≤ M + 1 := by
      have hlenEq : (Nat.digits b M).length = Nat.log b M + 1 :=
        Nat.length_digits (b := b) (n := M) (by omega) (by omega)
      have : Nat.log b M ≤ M := Nat.log_le_self b M
      omega
    exact hDle.trans (Nat.mul_le_mul_right _ hlen)
  have hLmax : Lmax ≤ (2 * k + 2 * ((M + 1) * M + 1) + 10 * b + 8) * (4 * negCostBound b) := by
    unfold Lmax
    gcongr
  have hVbound : V ≤
      padWidthThreshold b F +
        2 * ((2 * k + 2 * ((M + 1) * M + 1) + 10 * b + 8) * (4 * negCostBound b) +
          c + (F + 1) * (20 * b + 28) + 8) := by
    unfold V
    gcongr
  have htaLog : ta ≤ 4 * (Nat.log b (V + 1) + 1) + 20 * b + 20 := by
    change negativePadWidth b V ≤ _
    rw [negativePadWidth_eq_log hb]
  have hlogM : Nat.log b (M + 2) ≤ (Nat.digits b M).length + 2 := by
    have hlenM : (Nat.digits b M).length = Nat.log b M + 1 :=
      Nat.length_digits (b := b) (n := M) (by omega) (by omega)
    have hle : M + 2 ≤ b * b * M := by
      have h4 : M + 2 ≤ 4 * M := by omega
      have hbb : 4 ≤ b * b := by
        have : 2 * 2 ≤ b * b := Nat.mul_le_mul hb hb
        omega
      have : 4 * M ≤ b * b * M := Nat.mul_le_mul_right _ hbb
      exact h4.trans this
    have hmono' : Nat.log b (M + 2) ≤ Nat.log b (b * b * M) := Nat.log_mono_right hle
    have h1 : Nat.log b (b * M) = Nat.log b M + 1 := by
      rw [Nat.mul_comm]
      exact Nat.log_mul_base (by omega) (by omega)
    have h2 : Nat.log b (b * (b * M)) = Nat.log b (b * M) + 1 := by
      rw [Nat.mul_comm b (b * M)]
      exact Nat.log_mul_base (by omega) (Nat.mul_ne_zero (by omega) (by omega))
    have hassoc : b * b * M = b * (b * M) := by ring
    rw [hassoc, h2, h1] at hmono'
    omega
  have hV1 : V + 1 ≤ negativeLogConst b c * (M + 2) * (M + 2) := by
    have hCL : Lmax ≤
        (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) * (D + 1) := by
      unfold Lmax k
      have hcoeff : 2 * negGapBound b + 2 * (D + 1) + 10 * b + 8 ≤
          (2 * negGapBound b + 10 * b + 12) * (D + 1) := by
        have hD1 : 1 ≤ D + 1 := by omega
        have : 2 * (D + 1) ≤ (2 * negGapBound b + 10 * b + 12) * (D + 1) := by
          have : 2 ≤ 2 * negGapBound b + 10 * b + 12 := by omega
          exact Nat.mul_le_mul_right _ this
        have : 2 * negGapBound b + 10 * b + 8 ≤
            (2 * negGapBound b + 10 * b + 8) * (D + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        nlinarith
      have := Nat.mul_le_mul_right (4 * negCostBound b) hcoeff
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
    have hD1 : D + 1 ≤ (M + 2) * (M + 2) := by
      have : D + 1 ≤ (M + 1) * M + 1 := Nat.add_le_add_right hDsq 1
      have : (M + 1) * M + 1 ≤ (M + 2) * (M + 2) := by
        nlinarith
      omega
    have hVle : V ≤ negativeLogConst b c * (D + 1) := by
      let CL := (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b)
      have hL : Lmax ≤ CL * (D + 1) := by
        simpa [CL] using hCL
      have hsum : Lmax + c + (F + 1) * (20 * b + 28) + 8 ≤
          (CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1) := by
        have h1 : Lmax ≤ CL * (D + 1) := hL
        have h2 : c ≤ c * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have h3 : (F + 1) * (20 * b + 28) ≤
            (F + 1) * (20 * b + 28) * (D + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have h4 : 8 ≤ 8 * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have hexpand :
            (CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1) =
              CL * (D + 1) + c * (D + 1) +
                (F + 1) * (20 * b + 28) * (D + 1) + 8 * (D + 1) := by
          ring
        rw [hexpand]
        omega
      have hVexp : V ≤ padWidthThreshold b F +
          2 * ((CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1)) := by
        unfold V
        exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsum) _
      have hpad : padWidthThreshold b F ≤ padWidthThreshold b F * (D + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have : V ≤ (padWidthThreshold b F +
          2 * (CL + c + (F + 1) * (20 * b + 28) + 8)) * (D + 1) := by
        have hexpand :
            (padWidthThreshold b F +
              2 * (CL + c + (F + 1) * (20 * b + 28) + 8)) * (D + 1) =
              padWidthThreshold b F * (D + 1) +
                2 * ((CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1)) := by
          ring
        rw [hexpand]
        exact hVexp.trans (Nat.add_le_add_right hpad _)
      have hconst : padWidthThreshold b F +
          2 * (CL + c + (F + 1) * (20 * b + 28) + 8) ≤ negativeLogConst b c := by
        unfold negativeLogConst
        simp [CL, F]
        omega
      exact this.trans (Nat.mul_le_mul_right _ hconst)
    have : V + 1 ≤ negativeLogConst b c * (D + 1) + 1 := Nat.add_le_add_right hVle 1
    have hQ : 1 ≤ negativeLogConst b c := by
      have := padWidthThreshold_pos b (Nat.factorial (b - 1))
      change 1 ≤
        padWidthThreshold b (Nat.factorial (b - 1)) +
          2 * ((2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + c +
            (Nat.factorial (b - 1) + 1) * (20 * b + 28) + 8) +
          (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + 8
      omega
    have hstep1 : negativeLogConst b c * (D + 1) + 1 ≤
        negativeLogConst b c * (D + 1) + negativeLogConst b c :=
      Nat.add_le_add_left hQ _
    have hstep2 : negativeLogConst b c * (D + 1) + negativeLogConst b c =
        negativeLogConst b c * (D + 2) := by ring
    have hD2 : D + 2 ≤ (M + 2) * (M + 2) := by
      have hD1 : D + 1 ≤ (M + 1) * M + 1 := Nat.add_le_add_right hDsq 1
      have hsq : (M + 1) * M + 2 ≤ (M + 2) * (M + 2) := by
        have : (M + 2) * (M + 2) = (M + 1) * M + (3 * M + 4) := by ring
        omega
      omega
    have hmulD := Nat.mul_le_mul_left (negativeLogConst b c) hD2
    have hmul : negativeLogConst b c * ((M + 2) * (M + 2)) =
        negativeLogConst b c * (M + 2) * (M + 2) := by ring
    have hchain : V + 1 ≤ negativeLogConst b c * (D + 2) :=
      (Nat.add_le_add_right hVle 1).trans (hstep1.trans_eq hstep2)
    exact hchain.trans (hmulD.trans_eq hmul)
  have hlogV : Nat.log b (V + 1) ≤
      negativeLogConst b c + 2 * (Nat.digits b M).length + 8 := by
    let Q := negativeLogConst b c
    have hmono : Nat.log b (V + 1) ≤ Nat.log b (Q * (M + 2) * (M + 2)) :=
      Nat.log_mono_right hV1
    have hQpos : Q ≠ 0 := by
      have : 1 ≤ Q := by
        have := padWidthThreshold_pos b (Nat.factorial (b - 1))
        change 1 ≤
          padWidthThreshold b (Nat.factorial (b - 1)) +
            2 * ((2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + c +
              (Nat.factorial (b - 1) + 1) * (20 * b + 28) + 8) +
            (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + 8
        omega
      omega
    have hmul1 := log_mul_le (b := b) (x := Q * (M + 2)) (y := M + 2) hb
      (Nat.mul_ne_zero hQpos (by omega)) (by omega)
    have hmul2 := log_mul_le (b := b) (x := Q) (y := M + 2) hb hQpos (by omega)
    have hlogQ : Nat.log b Q ≤ Q := Nat.log_le_self b Q
    have hlogprod : Nat.log b (Q * (M + 2) * (M + 2)) ≤
        Nat.log b Q + Nat.log b (M + 2) + Nat.log b (M + 2) + 2 := by
      have := hmul1.trans (Nat.add_le_add_right (Nat.add_le_add_right hmul2 _) _)
      omega
    have hlogbound : Nat.log b (V + 1) ≤
        Q + (Nat.digits b M).length + 2 + (Nat.digits b M).length + 2 + 2 := by
      have := hmono.trans hlogprod
      omega
    have heq : Q + (Nat.digits b M).length + 2 + (Nat.digits b M).length + 2 + 2 ≤
        negativeLogConst b c + 2 * (Nat.digits b M).length + 8 := by
      simp [Q]
      omega
    exact hlogbound.trans heq
  have htaSmallOuter : ta ≤ 8 * (Nat.digits b M).length + 4 * negativeLogConst b c + 20 * b + 56 := by
    have hmulLog : 4 * (Nat.log b (V + 1) + 1) ≤
        4 * (negativeLogConst b c + 2 * (Nat.digits b M).length + 9) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hlogV _)
    have := htaLog.trans (Nat.add_le_add_right hmulLog (20 * b + 20))
    omega
  -- The reserved exponent is logarithmic, hence small enough to divide `M!`.
  have hzdiv : b * b * z ≤ M := by
    have htMle : tM ≤ (Nat.digits b M).length + negLenAdd b + 6 := by
      have hlen := neg_length_le_log_add hb M
      have hlog : Nat.log b (M + 1) ≤ (Nat.digits b M).length + 1 := by
        have hlenM : (Nat.digits b M).length = Nat.log b M + 1 :=
          Nat.length_digits (b := b) (n := M) (by omega) (by omega)
        have hle : M + 1 ≤ b * M := by
          have : M + 1 ≤ 2 * M := by omega
          exact this.trans (Nat.mul_le_mul_right _ hb)
        have hmono : Nat.log b (M + 1) ≤ Nat.log b (b * M) := Nat.log_mono_right hle
        have hbase : Nat.log b (b * M) = Nat.log b M + 1 := by
          rw [Nat.mul_comm]
          exact Nat.log_mul_base (by omega) (by omega)
        omega
      have := negEvenWidth_le b M
      omega
    have htaLog : ta ≤ 4 * (Nat.log b (V + 1) + 1) + 20 * b + 20 := by
      change negativePadWidth b V ≤ _
      rw [negativePadWidth_eq_log hb]
    have hlogM : Nat.log b (M + 2) ≤ (Nat.digits b M).length + 2 := by
      have hlenM : (Nat.digits b M).length = Nat.log b M + 1 :=
        Nat.length_digits (b := b) (n := M) (by omega) (by omega)
      have hle : M + 2 ≤ b * b * M := by
        have h4 : M + 2 ≤ 4 * M := by omega
        have hbb : 4 ≤ b * b := by
          have : 2 * 2 ≤ b * b := Nat.mul_le_mul hb hb
          omega
        have : 4 * M ≤ b * b * M := Nat.mul_le_mul_right _ hbb
        exact h4.trans this
      have hmono' : Nat.log b (M + 2) ≤ Nat.log b (b * b * M) := Nat.log_mono_right hle
      have h1 : Nat.log b (b * M) = Nat.log b M + 1 := by
        rw [Nat.mul_comm]
        exact Nat.log_mul_base (by omega) (by omega)
      have h2 : Nat.log b (b * (b * M)) = Nat.log b (b * M) + 1 := by
        rw [Nat.mul_comm b (b * M)]
        exact Nat.log_mul_base (by omega) (Nat.mul_ne_zero (by omega) (by omega))
      have hassoc : b * b * M = b * (b * M) := by ring
      rw [hassoc, h2, h1] at hmono'
      omega
    have hV1 : V + 1 ≤ negativeLogConst b c * (M + 2) * (M + 2) := by
      have hCL : Lmax ≤
          (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) * (D + 1) := by
        unfold Lmax k
        have hcoeff : 2 * negGapBound b + 2 * (D + 1) + 10 * b + 8 ≤
            (2 * negGapBound b + 10 * b + 12) * (D + 1) := by
          have hD1 : 1 ≤ D + 1 := by omega
          have : 2 * (D + 1) ≤ (2 * negGapBound b + 10 * b + 12) * (D + 1) := by
            have : 2 ≤ 2 * negGapBound b + 10 * b + 12 := by omega
            exact Nat.mul_le_mul_right _ this
          have : 2 * negGapBound b + 10 * b + 8 ≤
              (2 * negGapBound b + 10 * b + 8) * (D + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          nlinarith
        have := Nat.mul_le_mul_right (4 * negCostBound b) hcoeff
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have hD1 : D + 1 ≤ (M + 2) * (M + 2) := by
        have : D + 1 ≤ (M + 1) * M + 1 := Nat.add_le_add_right hDsq 1
        have : (M + 1) * M + 1 ≤ (M + 2) * (M + 2) := by
          nlinarith
        omega
      have hVle : V ≤ negativeLogConst b c * (D + 1) := by
        let CL := (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b)
        have hL : Lmax ≤ CL * (D + 1) := by
          simpa [CL] using hCL
        have hsum : Lmax + c + (F + 1) * (20 * b + 28) + 8 ≤
            (CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1) := by
          have h1 : Lmax ≤ CL * (D + 1) := hL
          have h2 : c ≤ c * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
          have h3 : (F + 1) * (20 * b + 28) ≤
              (F + 1) * (20 * b + 28) * (D + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          have h4 : 8 ≤ 8 * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
          have hexpand :
              (CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1) =
                CL * (D + 1) + c * (D + 1) +
                  (F + 1) * (20 * b + 28) * (D + 1) + 8 * (D + 1) := by
            ring
          rw [hexpand]
          omega
        have hVexp : V ≤ padWidthThreshold b F +
            2 * ((CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1)) := by
          unfold V
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsum) _
        have hpad : padWidthThreshold b F ≤ padWidthThreshold b F * (D + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        have : V ≤ (padWidthThreshold b F +
            2 * (CL + c + (F + 1) * (20 * b + 28) + 8)) * (D + 1) := by
          have hexpand :
              (padWidthThreshold b F +
                2 * (CL + c + (F + 1) * (20 * b + 28) + 8)) * (D + 1) =
                padWidthThreshold b F * (D + 1) +
                  2 * ((CL + c + (F + 1) * (20 * b + 28) + 8) * (D + 1)) := by
            ring
          rw [hexpand]
          exact hVexp.trans (Nat.add_le_add_right hpad _)
        have hconst : padWidthThreshold b F +
            2 * (CL + c + (F + 1) * (20 * b + 28) + 8) ≤ negativeLogConst b c := by
          unfold negativeLogConst
          simp [CL, F]
          omega
        exact this.trans (Nat.mul_le_mul_right _ hconst)
      have : V + 1 ≤ negativeLogConst b c * (D + 1) + 1 := Nat.add_le_add_right hVle 1
      have hQ : 1 ≤ negativeLogConst b c := by
        have := padWidthThreshold_pos b (Nat.factorial (b - 1))
        change 1 ≤
          padWidthThreshold b (Nat.factorial (b - 1)) +
            2 * ((2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + c +
              (Nat.factorial (b - 1) + 1) * (20 * b + 28) + 8) +
            (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + 8
        omega
      have hstep1 : negativeLogConst b c * (D + 1) + 1 ≤
          negativeLogConst b c * (D + 1) + negativeLogConst b c :=
        Nat.add_le_add_left hQ _
      have hstep2 : negativeLogConst b c * (D + 1) + negativeLogConst b c =
          negativeLogConst b c * (D + 2) := by ring
      have hD2 : D + 2 ≤ (M + 2) * (M + 2) := by
        have hD1 : D + 1 ≤ (M + 1) * M + 1 := Nat.add_le_add_right hDsq 1
        have hsq : (M + 1) * M + 2 ≤ (M + 2) * (M + 2) := by
          have : (M + 2) * (M + 2) = (M + 1) * M + (3 * M + 4) := by ring
          omega
        omega
      have hmulD := Nat.mul_le_mul_left (negativeLogConst b c) hD2
      have hmul : negativeLogConst b c * ((M + 2) * (M + 2)) =
          negativeLogConst b c * (M + 2) * (M + 2) := by ring
      have hchain : V + 1 ≤ negativeLogConst b c * (D + 2) :=
        (Nat.add_le_add_right hVle 1).trans (hstep1.trans_eq hstep2)
      exact hchain.trans (hmulD.trans_eq hmul)
    have hlogV : Nat.log b (V + 1) ≤
        negativeLogConst b c + 2 * (Nat.digits b M).length + 8 := by
      let Q := negativeLogConst b c
      have hmono : Nat.log b (V + 1) ≤ Nat.log b (Q * (M + 2) * (M + 2)) :=
        Nat.log_mono_right hV1
      have hQpos : Q ≠ 0 := by
        have : 1 ≤ Q := by
          have := padWidthThreshold_pos b (Nat.factorial (b - 1))
          change 1 ≤
            padWidthThreshold b (Nat.factorial (b - 1)) +
              2 * ((2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + c +
                (Nat.factorial (b - 1) + 1) * (20 * b + 28) + 8) +
              (2 * negGapBound b + 10 * b + 12) * (4 * negCostBound b) + 8
          omega
        omega
      have hmul1 := log_mul_le (b := b) (x := Q * (M + 2)) (y := M + 2) hb
        (Nat.mul_ne_zero hQpos (by omega)) (by omega)
      have hmul2 := log_mul_le (b := b) (x := Q) (y := M + 2) hb hQpos (by omega)
      have hlogQ : Nat.log b Q ≤ Q := Nat.log_le_self b Q
      have hlogprod : Nat.log b (Q * (M + 2) * (M + 2)) ≤
          Nat.log b Q + Nat.log b (M + 2) + Nat.log b (M + 2) + 2 := by
        have := hmul1.trans (Nat.add_le_add_right (Nat.add_le_add_right hmul2 _) _)
        omega
      have hlogbound : Nat.log b (V + 1) ≤
          Q + (Nat.digits b M).length + 2 + (Nat.digits b M).length + 2 + 2 := by
        have := hmono.trans hlogprod
        omega
      have heq : Q + (Nat.digits b M).length + 2 + (Nat.digits b M).length + 2 + 2 ≤
          negativeLogConst b c + 2 * (Nat.digits b M).length + 8 := by
        simp [Q]
        omega
      exact hlogbound.trans heq
    have htaSmall : ta ≤ 8 * (Nat.digits b M).length + 4 * negativeLogConst b c + 20 * b + 56 := by
      have hmulLog : 4 * (Nat.log b (V + 1) + 1) ≤
          4 * (negativeLogConst b c + 2 * (Nat.digits b M).length + 9) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hlogV _)
      have := htaLog.trans (Nat.add_le_add_right hmulLog (20 * b + 20))
      omega
    have hzSmall : z ≤
        9 * (Nat.digits b M).length + 4 * negativeLogConst b c + negLenAdd b + 2 * k +
          20 * b + 62 := by
      have hsum : tM + ta + 2 * k ≤
          ((Nat.digits b M).length + negLenAdd b + 6) +
            (8 * (Nat.digits b M).length + 4 * negativeLogConst b c + 20 * b + 56) +
            2 * k :=
        Nat.add_le_add (Nat.add_le_add htMle htaSmall) le_rfl
      have heq :
          ((Nat.digits b M).length + negLenAdd b + 6) +
            (8 * (Nat.digits b M).length + 4 * negativeLogConst b c + 20 * b + 56) +
            2 * k =
          9 * (Nat.digits b M).length + 4 * negativeLogConst b c + negLenAdd b + 2 * k +
            20 * b + 62 := by
        ring
      change tM + ta + 2 * k ≤ _
      exact hsum.trans_eq heq
    have hzC : b * b * z ≤ Cdiv * (Nat.digits b M).length := by
      have hcoeff :
          9 * (Nat.digits b M).length + 4 * negativeLogConst b c + negLenAdd b + 2 * k +
              20 * b + 62 ≤
            (A + 8) * (Nat.digits b M).length := by
        have hA : 9 + 4 * negativeLogConst b c + negLenAdd b + 2 * k + 20 * b + 62 ≤ A + 8 := by
          unfold A negativeResidueWidthFactor k
          have hplace : 1 ≤ (c + 2) * b * negPlaceConst b := by
            have hc2 : 1 ≤ c + 2 := by omega
            have hb1 : 1 ≤ b := by omega
            have hp : 1 ≤ negPlaceConst b := negPlaceConst_pos b
            exact Nat.mul_le_mul (Nat.mul_le_mul hc2 hb1) hp |>.trans' (by decide)
          have hbig : 9 + 4 * negativeLogConst b c + negLenAdd b + 2 * negGapBound b + 20 * b + 62 ≤
              32 * (negativeLogConst b c + negLenAdd b + negGapBound b + b + 80) := by
            have hexpand : 32 * (negativeLogConst b c + negLenAdd b + negGapBound b + b + 80) =
                32 * negativeLogConst b c + 32 * negLenAdd b + 32 * negGapBound b + 32 * b + 2560 := by
              ring
            rw [hexpand]
            have h1 : 4 * negativeLogConst b c ≤ 32 * negativeLogConst b c :=
              Nat.mul_le_mul_right _ (by decide)
            have h2 : negLenAdd b ≤ 32 * negLenAdd b := Nat.le_mul_of_pos_left _ (by decide)
            have h3 : 2 * negGapBound b ≤ 32 * negGapBound b :=
              Nat.mul_le_mul_right _ (by decide)
            have h4 : 20 * b ≤ 32 * b := Nat.mul_le_mul_right _ (by decide)
            omega
          have hinner : negativeLogConst b c + negLenAdd b + negGapBound b + b + 80 ≤
              (c + 2) * b * negPlaceConst b +
                (Nat.factorial (b - 1) + 1) * (8 * negativeLogConst b c + 20 * b + 80) +
                negLenAdd b + negGapBound b + negativeLogConst b c + c + b + 80 := by
            have hQ : negativeLogConst b c ≤
                (Nat.factorial (b - 1) + 1) * (8 * negativeLogConst b c + 20 * b + 80) := by
              have : negativeLogConst b c ≤ 8 * negativeLogConst b c + 20 * b + 80 := by omega
              exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
            omega
          have hmul := Nat.mul_le_mul_left 32 hinner
          exact hbig.trans (hmul.trans (Nat.le_add_right _ _))
        have hleft :
            9 * (Nat.digits b M).length + 4 * negativeLogConst b c + negLenAdd b + 2 * k +
                20 * b + 62 ≤
              (9 + 4 * negativeLogConst b c + negLenAdd b + 2 * k + 20 * b + 62) *
                (Nat.digits b M).length := by
          have hd1 : 1 ≤ (Nat.digits b M).length := hdpos
          have hconst : 4 * negativeLogConst b c + negLenAdd b + 2 * k + 20 * b + 62 ≤
              (4 * negativeLogConst b c + negLenAdd b + 2 * k + 20 * b + 62) *
                (Nat.digits b M).length :=
            Nat.le_mul_of_pos_right _ hd1
          have hexpand :
              (9 + 4 * negativeLogConst b c + negLenAdd b + 2 * k + 20 * b + 62) *
                  (Nat.digits b M).length =
                9 * (Nat.digits b M).length +
                  (4 * negativeLogConst b c + negLenAdd b + 2 * k + 20 * b + 62) *
                    (Nat.digits b M).length := by
            ring
          rw [hexpand]
          have hassoc :
              9 * (Nat.digits b M).length + 4 * negativeLogConst b c + negLenAdd b + 2 * k +
                  20 * b + 62 =
                9 * (Nat.digits b M).length +
                  (4 * negativeLogConst b c + negLenAdd b + 2 * k + 20 * b + 62) := by
            ring
          rw [hassoc]
          exact Nat.add_le_add_left hconst _
        exact hleft.trans (Nat.mul_le_mul_right _ hA)
      have := Nat.mul_le_mul_left (b * b) (hzSmall.trans hcoeff)
      have heq : b * b * ((A + 8) * (Nat.digits b M).length) =
          Cdiv * (Nat.digits b M).length := by
        unfold Cdiv
        ring
      exact this.trans_eq heq
    exact hzC.trans hdle
  obtain ⟨x, hx⟩ := pow_dvd_factorial_of_sq_mul_le hb hzdiv
  have hxpos : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this, Nat.factorial_ne_zero] at hx
  have hxle : x ≤ Nat.factorial M := by
    have : x ≤ b ^ z * x := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    have : b ^ z * x = Nat.factorial M := hx.symm
    omega
  let xs := negRadixDigits b x
  have hxsle : (Nat.digits b x).length ≤ xs.length + 1 :=
    neg_length_ge_digits hb hxpos
  have hD : D = z + (Nat.digits b x).length := by
    change (Nat.digits b (Nat.factorial M)).length = z + (Nat.digits b x).length
    rw [hx, Nat.digits_base_pow_mul (by omega : 1 < b) hxpos]
    simp
  have hxslen : xs.length ≤ 2 * (D + 1) + 10 * b + 8 :=
    neg_length_le_factorial_digits hb hxle
  have hlo0 : k ≤ (List.replicate (2 * k) 0).length * (4 * negCostBound b) := by
    simp [List.length_replicate]
    have : 1 ≤ negCostBound b := negCostBound_pos b
    nlinarith
  obtain ⟨L, hcover, hL⟩ := neg_cover_groups hb xs
    (fun d hd => negRadixDigitsFuel_lt (by omega) _ _ d hd)
    (List.replicate (2 * k) 0) k k (neg_zeros_cover b k) le_rfl hlo0
  rw [List.length_replicate] at hL
  have hLmaxBound : L ≤ Lmax := by
    have hL' : L ≤ (2 * k + xs.length) * (4 * negCostBound b) := hL
    have hlen : 2 * k + xs.length ≤ 2 * k + 2 * (D + 1) + 10 * b + 8 := by omega
    have := hL'.trans (Nat.mul_le_mul_right _ hlen)
    simpa [Lmax] using this
  let cutoff := L + ta * F
  let a0 := cutoff / B + 1
  let a := c * ((a0 + c - 1) / c)
  let r := M + B * a
  have ha0 : a0 ≤ a := by
    let n := a0 + c - 1
    have hdiv : n % c + c * (n / c) = n := Nat.mod_add_div n c
    have hmod : n % c < c := Nat.mod_lt n hc
    have hge : a0 ≤ c * (n / c) := by
      have hrem : n % c ≤ c - 1 := Nat.le_pred_of_lt hmod
      have hn : n = a0 + (c - 1) := Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
      have hsum : a0 + (c - 1) = n % c + c * (n / c) := by
        rw [← hn, hdiv]
      have hle : a0 + (c - 1) ≤ c * (n / c) + (c - 1) := by
        rw [hsum, Nat.add_comm (n % c)]
        exact Nat.add_le_add_left hrem _
      exact Nat.le_of_add_le_add_right hle
    simpa [a, n] using hge
  have ha_le : a ≤ a0 + c - 1 := by
    have h := Nat.div_mul_le_self (a0 + c - 1) c
    have : c * ((a0 + c - 1) / c) ≤ a0 + c - 1 := by
      simpa [Nat.mul_comm] using h
    simpa [a] using this
  have ha_mul : c ∣ a := ⟨(a0 + c - 1) / c, by simp [a]⟩
  have hr₁ : cutoff ≤ r := by
    have hbase : cutoff ≤ M + B * a0 := by
      have hmodB : cutoff % B < B := Nat.mod_lt cutoff hBpos
      have hlt : cutoff < B * a0 := by
        change cutoff < B * (cutoff / B + 1)
        have heq : cutoff % B + B * (cutoff / B) = cutoff := Nat.mod_add_div cutoff B
        have : cutoff < cutoff % B + B * (cutoff / B) + (B - cutoff % B) := by omega
        have : cutoff % B + B * (cutoff / B) + (B - cutoff % B) =
            B * (cutoff / B) + B := by omega
        have : B * (cutoff / B) + B = B * (cutoff / B + 1) := by ring
        omega
      exact Nat.le_of_lt (hlt.trans_le (Nat.le_add_left _ _))
    have : M + B * a0 ≤ M + B * a := by
      have := Nat.mul_le_mul_left B ha0
      omega
    exact hbase.trans this
  have hr₂ : r ≤ cutoff + B * (c + 1) := by
    have h1 : r ≤ M + B * (a0 + c - 1) := by
      have := Nat.mul_le_mul_left B ha_le
      omega
    have h2 : B * a0 ≤ cutoff + B := by
      have : B * (cutoff / B) ≤ cutoff := Nat.mul_div_le cutoff B
      change B * (cutoff / B + 1) ≤ cutoff + B
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h3 : M + B * (a0 + c - 1) ≤ cutoff + B + M + B * (c - 1) := by
      have heq : B * (a0 + c - 1) = B * a0 + B * (c - 1) := by
        have hsplit : a0 + c - 1 = a0 + (c - 1) :=
          Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
        rw [hsplit, Nat.mul_add]
      calc
        M + B * (a0 + c - 1) = M + (B * a0 + B * (c - 1)) := by rw [heq]
        _ = M + B * a0 + B * (c - 1) := by rw [Nat.add_assoc]
        _ ≤ M + (cutoff + B) + B * (c - 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left h2 M) _
        _ = cutoff + B + M + B * (c - 1) := by ac_rfl
    have h4 : cutoff + B + M + B * (c - 1) ≤ cutoff + B * (c + 1) := by
      have : B * (c + 1) = B * (c - 1) + B + B := by
        have : c + 1 = (c - 1) + 2 := by omega
        rw [this, Nat.mul_add]
        ring
      omega
    exact h1.trans (h3.trans h4)
  have haV : a ≤ V := by
    have haCut : a ≤ cutoff + c := by
      have ha1 : a ≤ a0 + c - 1 := ha_le
      have ha2 : a0 + c - 1 = cutoff / B + c := by
        change cutoff / B + 1 + c - 1 = cutoff / B + c
        rw [Nat.add_right_comm, Nat.add_sub_cancel]
      have ha3 : cutoff / B ≤ cutoff := Nat.div_le_self _ _
      have : a ≤ cutoff / B + c := ha2 ▸ ha1
      exact this.trans (Nat.add_le_add_right ha3 _)
    have htaF : ta * F ≤ V / 2 + (F + 1) * (20 * b + 28) := by
      have : ta * F ≤ ta * (F + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact this.trans htaBound
    have hcut : cutoff + c ≤ V := by
      have hcutLe : cutoff + c ≤ Lmax + (V / 2 + (F + 1) * (20 * b + 28)) + c := by
        change L + ta * F + c ≤ _
        have := hLmaxBound
        omega
      have hV2 : 2 * (Lmax + c + (F + 1) * (20 * b + 28) + 8) ≤ V := by
        change 2 * (Lmax + c + (F + 1) * (20 * b + 28) + 8) ≤
          padWidthThreshold b F + 2 * (Lmax + c + (F + 1) * (20 * b + 28) + 8)
        exact Nat.le_add_left _ _
      have hhalf : Lmax + c + (F + 1) * (20 * b + 28) + 8 ≤ V / 2 := by
        have hdiv := Nat.div_le_div_right (c := 2) hV2
        have heq : 2 * (Lmax + c + (F + 1) * (20 * b + 28) + 8) / 2 =
            Lmax + c + (F + 1) * (20 * b + 28) + 8 :=
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)
        exact heq ▸ hdiv
      have hsum : Lmax + (V / 2 + (F + 1) * (20 * b + 28)) + c ≤ V / 2 + V / 2 := by
        have : Lmax + (F + 1) * (20 * b + 28) + c ≤ V / 2 := by omega
        omega
      have hdouble : V / 2 + V / 2 ≤ V := by
        have := Nat.div_add_mod V 2
        omega
      exact hcutLe.trans (hsum.trans hdouble)
    exact haCut.trans hcut
  have haLen : (negRadixDigits b a).length ≤ ta :=
    negativePadWidth_ge_small hb haV
  obtain ⟨Suf, hSuf, hSufBound⟩ := neg_singletons_bound hb (padNeg b a ta)
    (fun d hd => padNeg_digits_lt hb d hd)
  have hSufLe : Suf ≤ ta * F := by
    have hlen : (padNeg b a ta).length = ta := padNeg_length haLen
    have : Suf ≤ (padNeg b a ta).length * Nat.factorial (b - 1) := hSufBound
    simpa [hlen, F] using this
  have hSr : Suf ≤ r := hSufLe.trans (le_trans (Nat.le_add_left _ _) hr₁)
  have hlow : L ≤ r - Suf := by
    have : L + Suf ≤ cutoff := by
      change L + Suf ≤ L + ta * F
      omega
    omega
  have hDgt : A * M < D :=
    factorial_length_lower_base hb (negativeResidueWidthFactor_pos b c) hMA
  have hBmul : B ≤ b * negPlaceConst b * M := by
    have hlen := neg_pow_length_le hb (by omega : 1 ≤ M)
    have hpow : b ^ tM ≤ b * b ^ (negRadixDigits b M).length := by
      have : tM ≤ (negRadixDigits b M).length + 1 := negEvenWidth_le b M
      have : b ^ tM ≤ b ^ ((negRadixDigits b M).length + 1) :=
        Nat.pow_le_pow_right (by omega) this
      have heq : b ^ ((negRadixDigits b M).length + 1) =
          b * b ^ (negRadixDigits b M).length := by
        rw [pow_succ, Nat.mul_comm]
      exact this.trans_eq heq
    have : b * b ^ (negRadixDigits b M).length ≤ b * (negPlaceConst b * M) :=
      Nat.mul_le_mul_left _ hlen
    have : B ≤ b * (negPlaceConst b * M) := hpow.trans this
    simpa [B, Nat.mul_assoc] using this
  have htaFsmall : ta * F ≤ M := by
    have htaSmall : ta ≤
        8 * (Nat.digits b M).length + 4 * negativeLogConst b c + 20 * b + 56 :=
      htaSmallOuter
    have : ta * F ≤
        (8 * (Nat.digits b M).length + 4 * negativeLogConst b c + 20 * b + 56) * F :=
      Nat.mul_le_mul_right _ htaSmall
    have hAle :
        (8 * (Nat.digits b M).length + 4 * negativeLogConst b c + 20 * b + 56) * F ≤
          A * (Nat.digits b M).length := by
      have := negative_pad_cost_le_width (b := b) (c := c)
        (d := (Nat.digits b M).length) hdpos
      simpa [A, F] using this
    exact this.trans (hAle.trans hdig)
  have hwide : ta * F + (c + 1) * B ≤ k + xs.length / 4 := by
    have hleft : ta * F + (c + 1) * B + z + 8 ≤ A * M / 4 := by
      have hsum : ta * F + (c + 1) * B + z + 8 ≤
          M + (c + 1) * b * negPlaceConst b * M + M + 8 := by
        have hzM : z ≤ M := by
          have hzle : z ≤ b * b * z :=
            Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega) (by omega))
          exact hzle.trans hzdiv
        have hBM : (c + 1) * B ≤ (c + 1) * b * negPlaceConst b * M := by
          have := Nat.mul_le_mul_left (c + 1) hBmul
          simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
        omega
      have hcoeff : M + (c + 1) * b * negPlaceConst b * M + M + 8 ≤
          (A / 4) * M := by
        have hbound := negative_width_quarter_bound b c M
        rcases hbound with hle | hzero
        · simpa [A] using hle
        · omega
      have hdiv : (A / 4) * M ≤ A * M / 4 := by
        have hA : A = 32 * ((c + 2) * b * negPlaceConst b +
            (Nat.factorial (b - 1) + 1) * (8 * negativeLogConst b c + 20 * b + 80) +
            negLenAdd b + negGapBound b + negativeLogConst b c +
            c + b + 80) := by
          simp [A, negativeResidueWidthFactor]
        have hfour : 4 * (A / 4) = A := by
          apply Nat.mul_div_cancel'
          refine ⟨8 * ((c + 2) * b * negPlaceConst b +
            (Nat.factorial (b - 1) + 1) * (8 * negativeLogConst b c + 20 * b + 80) +
            negLenAdd b + negGapBound b + negativeLogConst b c +
            c + b + 80), ?_⟩
          rw [hA]
          ring
        have hmul : 4 * ((A / 4) * M) = A * M := by
          rw [← Nat.mul_assoc, hfour]
        have hcancel : 4 * ((A / 4) * M) / 4 = (A / 4) * M :=
          Nat.mul_div_cancel_left _ (by decide : 0 < 4)
        exact le_of_eq (by rw [← hcancel, hmul])
      exact hsum.trans (hcoeff.trans hdiv)
    have hDquarter : A * M / 4 ≤ D / 4 :=
      Nat.div_le_div_right (Nat.le_of_lt hDgt)
    have hxsQuarter : D / 4 - z - 2 ≤ xs.length / 4 := by
      have hdig : D - z = (Nat.digits b x).length := by omega
      have hge : D - z ≤ xs.length + 1 := by
        have := hxsle
        omega
      omega
    have : ta * F + (c + 1) * B ≤ D / 4 - z - 2 := by
      have : ta * F + (c + 1) * B + z + 2 ≤ D / 4 := by
        have := hleft.trans hDquarter
        omega
      omega
    exact this.trans (hxsQuarter.trans (Nat.le_add_left _ _))
  have hhigh : r - Suf ≤ L + (k + xs.length / 4) := by
    have : r ≤ cutoff + B * (c + 1) := hr₂
    have : cutoff + B * (c + 1) ≤ L + ta * F + (c + 1) * B := by
      change L + ta * F + B * (c + 1) ≤ L + ta * F + (c + 1) * B
      rw [Nat.mul_comm B]
    have : ta * F + (c + 1) * B ≤ k + xs.length / 4 := hwide
    omega
  have hprefix := hcover (r - Suf) hlow hhigh
  obtain ⟨prefBlocks, hprefFlat, hprefBlocks, hprefCost⟩ := hprefix
  obtain ⟨sufBlocks, hsufFlat, hsufBlocks, hsufCost⟩ := hSuf
  let tailBlocks := sufBlocks ++ prefBlocks
  let ds := padNeg b M tM ++ padNeg b a ta ++ (List.replicate (2 * k) 0 ++ xs)
  have hflat : (padNeg b M tM :: tailBlocks).flatten = ds := by
    simp [tailBlocks, ds, List.flatten_append, hsufFlat, hprefFlat, List.append_assoc]
  have heval : signedOfDigits (-(b : ℤ)) ds = Nat.factorial M + r := by
    have hlay := signedOfDigits_neg_layout (b := b) (M := M) (a := a) (x := x)
      (tM := tM) (ta := ta) (k := k) hb htMeven htaeven htMlen haLen
    have hval : (M : ℤ) + ((b ^ tM : ℕ) : ℤ) * a +
        ((b ^ (tM + ta + 2 * k) : ℕ) : ℤ) * x =
        ((Nat.factorial M + r : ℕ) : ℤ) := by
      have hnat : M + b ^ tM * a + b ^ (tM + ta + 2 * k) * x =
          Nat.factorial M + r := by
        have hz : tM + ta + 2 * k = z := rfl
        rw [hz, ← hx]
        change M + b ^ tM * a + Nat.factorial M =
          Nat.factorial M + (M + b ^ tM * a)
        ring
      exact_mod_cast hnat
    have hds : ds =
        padNeg b M tM ++ padNeg b a ta ++ List.replicate (2 * k) 0 ++ xs := by
      simp [ds, List.append_assoc]
    rw [hds, hlay, hval]
    exact Nat.cast_add _ _
  have hcost : negCost b (padNeg b M tM :: tailBlocks) = Nat.factorial M + r := by
    have hfinal : Nat.factorial (negBlockNat b (padNeg b M tM)) = Nat.factorial M := by
      simp [negBlockNat, negativeBlockValue_pad hb]
    have hsum : negCost b (padNeg b M tM :: tailBlocks) =
        Nat.factorial M + Suf + (r - Suf) := by
      simp [negCost, tailBlocks, List.map_append, List.sum_append, hfinal]
      have hs : (sufBlocks.map fun blk => Nat.factorial (negBlockNat b blk)).sum = Suf := by
        simpa [negCost] using hsufCost
      have hp : (prefBlocks.map fun blk => Nat.factorial (negBlockNat b blk)).sum = r - Suf := by
        simpa [negCost] using hprefCost
      omega
    omega
  have hn : 0 < Nat.factorial M + r := Nat.add_pos_left (Nat.factorial_pos _) _
  have hmem : IsRadixFactorion (-(b : ℤ)) (Nat.factorial M + r) ds := by
    have hmem' := isRadixFactorion_of_negPartition (b := b) (n := Nat.factorial M + r)
      (M := M) (tail := tailBlocks) (t := tM) hb hn ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [hflat] using hmem'
    · intro blk hblk
      have hmemBlk : blk ∈ sufBlocks ∨ blk ∈ prefBlocks := List.mem_append.mp hblk
      rcases hmemBlk with hs | hp
      · exact hsufBlocks blk hs
      · exact hprefBlocks blk hp
    · simpa [hflat] using hcost
    · simpa [hflat] using heval
    · simp [negativeBlockValue_pad hb]
    · exact List.ne_nil_of_length_pos (by
        have : (padNeg b M tM).length = tM := padNeg_length htMlen
        have : 0 < tM := by
          have := negRadixDigits_length_pos (b := b) (n := M) (by omega)
          have := htMlen
          omega
        omega)
    · intro blk hblk d hd
      have hmemBlk : blk ∈ sufBlocks ∨ blk ∈ prefBlocks := List.mem_append.mp hblk
      rcases hmemBlk with hs | hp
      · have : d ∈ sufBlocks.flatten := List.mem_flatten.mpr ⟨blk, hs, hd⟩
        have : d ∈ padNeg b a ta := by simpa [hsufFlat] using this
        exact padNeg_digits_lt hb d this
      · have : d ∈ prefBlocks.flatten := List.mem_flatten.mpr ⟨blk, hp, hd⟩
        have : d ∈ List.replicate (2 * k) 0 ++ xs := by simpa [hprefFlat] using this
        rcases List.mem_append.mp this with hz | hxmem
        · have : d = 0 := (List.mem_replicate.mp hz).2
          omega
        · exact negRadixDigitsFuel_lt (by omega) _ _ d hxmem
  have hr_mod : r % c = M % c := by
    have hBa : c ∣ B * a := dvd_mul_of_dvd_right ha_mul _
    have : (M + B * a) % c = M % c := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hBa, Nat.add_zero, Nat.mod_mod]
    simpa [r] using this
  have hc_le : c ≤ M := by omega
  have hdiv : c ∣ Nat.factorial M := Nat.dvd_factorial (by omega) hc_le
  have hNmod : (Nat.factorial M + r) % c = M % c := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod, hr_mod]
  exact ⟨r, ds, hmem, hr_mod, hNmod⟩

/-- Negative-radix factorial solutions in a residue class are unbounded. -/
theorem exists_negative_residue_above {b c ρ bound : ℕ} (hb : 2 ≤ b) (hc : 0 < c) :
    ∃ n > bound, ∃ ds, IsRadixFactorion (-(b : ℤ)) n ds ∧ n % c = ρ % c := by
  let t := negativeResidueThreshold b c + bound + 1
  let M := c * t + ρ % c
  have hM : negativeResidueThreshold b c ≤ M := by
    have : t ≤ M := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    omega
  obtain ⟨r, ds, hsol, _, hmod⟩ := constructNegative hb hc hM
  have hbound : bound < Nat.factorial M + r := by
    have htM : t ≤ M := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    have : bound < M := by omega
    have : M ≤ Nat.factorial M := Nat.self_le_factorial M
    omega
  refine ⟨Nat.factorial M + r, hbound, ds, hsol, ?_⟩
  have hMρ : M % c = ρ % c := by
    change (c * t + ρ % c) % c = ρ % c
    rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt ρ hc)]
  rw [hmod, hMρ]

/-- Every residue class contains infinitely many negative-radix factorial solutions. -/
theorem negative_residue_classes_infinite {b c ρ : ℕ} (hb : 2 ≤ b) (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion (-(b : ℤ)) n ds) ∧ n % c = ρ % c}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨bound, hbound⟩
  obtain ⟨n, hn, ds, hsol, hmod⟩ :=
    exists_negative_residue_above (ρ := ρ) (bound := bound) hb hc
  exact (not_le_of_gt hn) (hbound ⟨⟨ds, hsol⟩, hmod⟩)

/-- Every residue class contains infinitely many factorial solutions in a signed radix. -/
theorem signed_residue_classes_infinite {s : ℤ} {c ρ : ℕ}
    (hs : 2 ≤ s.natAbs) (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion s n ds) ∧ n % c = ρ % c}.Infinite := by
  by_cases hpos : 0 ≤ s
  · have hsEq : s = (s.natAbs : ℤ) := (Int.natAbs_of_nonneg hpos).symm
    by_cases htwo : s.natAbs = 2
    · have hs2 : s = 2 := by
        rw [hsEq, htwo]
        rfl
      rw [hs2]
      exact binary_residue_classes_infinite (ρ := ρ) hc
    · have hb : 3 ≤ s.natAbs := by omega
      have hinf := positive_residue_classes_infinite (b := s.natAbs) (c := c) (ρ := ρ) hb hc
      rw [hsEq]
      exact hinf
  · have hsEq : s = -(s.natAbs : ℤ) :=
      calc s
        _ = - -s := (neg_neg s).symm
        _ = -|s| := congrArg (fun t : ℤ => -t) (abs_of_nonpos (le_of_not_ge hpos)).symm
        _ = -(s.natAbs : ℤ) := congrArg (fun t : ℤ => -t) (Int.natCast_natAbs s).symm
    have hinf := negative_residue_classes_infinite (b := s.natAbs) (c := c) (ρ := ρ) hs hc
    rw [hsEq]
    exact hinf

end RadixFactorion

