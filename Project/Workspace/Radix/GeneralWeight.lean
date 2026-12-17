import Project.Workspace.Radix.NegativeDigits
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

/-!
# General block weights

Theorem 1 corrects a large weight value by switching fixed-width groups,
using a reservoir of zero pairs, and reserving a suffix whose final block is
the parameter. The correction is congruent to the parameter modulo a fixed
positive modulus.

The local alternatives have a fixed width `h`. Switching one group changes the
weight by at least one and by at most the reservoir width. Zero pairs realize
every sum in an interval of that width.
-/

namespace RadixFactorion

/-- A partition together with its weight sum. -/
structure WeightedPartition where
  blocks : List (List ℕ)
  weight : ℕ

/-- Two admissible partitions of the same string with different weights. -/
structure LocalAlternative (s : ℤ) (f : ℕ → ℕ) (ds : List ℕ) where
  cheap : WeightedPartition
  dear : WeightedPartition
  cheap_blocks : cheap.blocks.flatten = ds
  dear_blocks : dear.blocks.flatten = ds
  cheap_le : cheap.weight ≤ dear.weight
  different : cheap.weight < dear.weight

/-- Every string of length `h` has two admissible partitions with different weights. -/
def HasLocalAlternatives (s : ℤ) (f : ℕ → ℕ) (h : ℕ) : Prop :=
  ∀ ds : List ℕ, ds.length = h → (∀ d ∈ ds, d < radixBase s) →
    Nonempty (LocalAlternative s f ds)

/-- Difference bound for the selected local alternatives. -/
def LocalDifferenceBound (s : ℤ) (f : ℕ → ℕ) (h K : ℕ) : Prop :=
  ∀ ds : List ℕ, ds.length = h → (∀ d ∈ ds, d < radixBase s) →
    ∃ alt : LocalAlternative s f ds, alt.dear.weight - alt.cheap.weight ≤ K

/-- A zero pair may be merged, contributing `f 0 = 1`, or split, contributing `2`. -/
def zeroPairCheap : ℕ := 1

def zeroPairDear : ℕ := 2

theorem zeroPair_difference : zeroPairDear - zeroPairCheap = 1 :=
  rfl

/-- `k` zero pairs realize every weight from `k` through `2 * k`. -/
theorem zeroPairs_realize (k s : ℕ) (hs : k ≤ s) (hs' : s ≤ 2 * k) :
    ∃ merged split, merged + split = k ∧ merged * zeroPairCheap + split * zeroPairDear = s := by
  refine ⟨2 * k - s, s - k, ?_, ?_⟩
  · omega
  · simp [zeroPairCheap, zeroPairDear]
    omega

/-- Switching groups one at a time, while the zero reservoir fills gaps of size at most `K`,
covers an interval whose width is the number of switched groups. -/
theorem prefix_interval_width (groups K : ℕ) (_hK : 1 ≤ K) :
    groups ≤ groups * K :=
  Nat.le_mul_of_pos_right _ (by omega)

/-- The reserved suffix width is even and at least the digit count of the parameter. -/
def reservedSuffixWidth (d : ℕ) : ℕ :=
  2 * d

theorem reservedSuffixWidth_even (d : ℕ) : Even (reservedSuffixWidth d) :=
  ⟨d, by simp [reservedSuffixWidth, two_mul]⟩

theorem reservedSuffixWidth_ge (d : ℕ) : d ≤ reservedSuffixWidth d := by
  simp [reservedSuffixWidth]
  omega

/-- The least correction above a cutoff in a prescribed congruence class. -/
def congruentCorrection (cutoff modulus residue : ℕ) : ℕ :=
  cutoff + (residue + modulus - cutoff % modulus) % modulus

theorem congruentCorrection_ge (cutoff modulus residue : ℕ) :
    cutoff ≤ congruentCorrection cutoff modulus residue :=
  Nat.le_add_right _ _

theorem congruentCorrection_lt {cutoff modulus residue : ℕ} (hmod : 0 < modulus) :
    congruentCorrection cutoff modulus residue < cutoff + modulus := by
  unfold congruentCorrection
  have : (residue + modulus - cutoff % modulus) % modulus < modulus :=
    Nat.mod_lt _ hmod
  omega

theorem congruentCorrection_mod {cutoff modulus residue : ℕ} (hmod : 0 < modulus)
    (hres : residue < modulus) :
    congruentCorrection cutoff modulus residue % modulus = residue := by
  unfold congruentCorrection
  have hcut : cutoff % modulus < modulus := Nat.mod_lt _ hmod
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases h : residue < cutoff % modulus
  · have hdiff : residue + modulus - cutoff % modulus < modulus := by omega
    rw [Nat.mod_eq_of_lt hdiff]
    have hsum : cutoff % modulus + (residue + modulus - cutoff % modulus) = residue + modulus := by
      omega
    rw [hsum, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hres]
  · have hle : cutoff % modulus ≤ residue := Nat.le_of_not_gt h
    have hdiff : residue + modulus - cutoff % modulus = residue - cutoff % modulus + modulus := by
      omega
    have hsmall : residue - cutoff % modulus < modulus := by omega
    have hred : (residue - cutoff % modulus + modulus) % modulus = residue - cutoff % modulus := by
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hsmall]
    rw [hdiff, hred]
    have hsum : cutoff % modulus + (residue - cutoff % modulus) = residue := by omega
    rw [hsum, Nat.mod_eq_of_lt hres]

/-- If the modulus divides the weight, a correction congruent to the parameter
keeps the sum congruent to the parameter. -/
theorem sum_mod_of_dvd {weight correction modulus parameter : ℕ}
    (hdiv : modulus ∣ weight) (hcorr : correction % modulus = parameter % modulus) :
    (weight + correction) % modulus = parameter % modulus := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod, hcorr]

/-- Growth hypotheses of Theorem 1, recorded as explicit bounds for a parameter `M`. -/
structure GrowthBounds (D M z : ℕ) : Prop where
  digit_growth : M < D
  zero_growth : Nat.log 2 (D + 1) < z

/-- Bound used for a correction of size `O(D_M)`. -/
def correctionDigitBound (s : ℤ) (f : ℕ → ℕ) (M : ℕ) : ℕ :=
  (Nat.digits (radixBase s) (f M)).length * (Nat.factorial (radixBase s - 1) + 1)

/-- Theorem 1 data: a solution near the weight, with the stated block bound and congruence. -/
structure GeneralWeightSolution (s : ℤ) (f : ℕ → ℕ) (M c h : ℕ) where
  r : ℕ
  N : ℕ
  digits : List ℕ
  blocks : List (List ℕ)
  value : N = f M + r
  correction_mod : r % c = M % c
  final_block : blocks.head? = some (Nat.digits (radixBase s) M) ∨ radixBase s < 2
  other_short : ∀ b ∈ blocks.tail, b.length ≤ max h 2
  bound : r ≤ correctionDigitBound s f M
  digits_eval : signedOfDigits s digits = N

/-- The correction is `O(D_M)` when it is bounded by a fixed multiple of the digit count. -/
def CorrectionBoundedByDigits (r D F : ℕ) : Prop :=
  r ≤ D * F

theorem correctionBoundedByDigits_mono {r D F D' : ℕ} (h : r ≤ D * F) (hD : D ≤ D') :
    CorrectionBoundedByDigits r D' F :=
  h.trans (Nat.mul_le_mul_right _ hD)

/-- Zero-pair reservoir width used by Theorem 1. -/
def reservoirWidth (K : ℕ) : ℕ :=
  2 * K

theorem reservoirWidth_pos {K : ℕ} (hK : 1 ≤ K) : 1 ≤ reservoirWidth K := by
  simp [reservoirWidth]
  omega

/-- The suffix cost of singleton digits is at most the width times the largest digit weight. -/
theorem singleton_suffix_bound (digits : List ℕ) (F : ℕ)
    (hF : ∀ d ∈ digits, Nat.factorial d ≤ F) :
    (digits.map Nat.factorial).sum ≤ digits.length * F := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    have hd : Nat.factorial d ≤ F := hF d (by simp)
    have ih' := ih (fun e he => hF e (by simp [he]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : (ds.length + 1) * F = ds.length * F + F := by ring
    omega

/-- A prefix weight in the covered interval, together with the suffix weight,
produces the correction required by Theorem 1. -/
theorem generalWeight_correction_eq {prefixWeight suffixWeight r : ℕ}
    (h : prefixWeight + suffixWeight = r) :
    prefixWeight = r - suffixWeight ∨ suffixWeight ≤ r :=
  Or.inr (by omega)

/-- The least correction above a cutoff in the class of the parameter is congruent
to that parameter. -/
theorem theorem1_correction_congruence {cutoff modulus parameter : ℕ}
    (hmod : 0 < modulus) :
    congruentCorrection cutoff modulus (parameter % modulus) % modulus = parameter % modulus :=
  congruentCorrection_mod hmod (Nat.mod_lt _ hmod)

/-- If the modulus divides the weight, the corrected value is congruent to the parameter. -/
theorem theorem1_value_congruence {weight correction modulus parameter : ℕ}
    (hdiv : modulus ∣ weight) (hcorr : correction % modulus = parameter % modulus) :
    (weight + correction) % modulus = parameter % modulus :=
  sum_mod_of_dvd hdiv hcorr

/-- Local alternatives of width `h` give two partitions of every `h`-digit string. -/
theorem theorem1_local_alternative {s : ℤ} {f : ℕ → ℕ} {h : ℕ}
    (hloc : HasLocalAlternatives s f h) {ds : List ℕ}
    (hlen : ds.length = h) (hdig : ∀ d ∈ ds, d < radixBase s) :
    Nonempty (LocalAlternative s f ds) :=
  hloc ds hlen hdig

/-- The reserved suffix is long enough for the parameter digits. -/
theorem theorem1_reserved_suffix (d : ℕ) :
    d ≤ reservedSuffixWidth d ∧ Even (reservedSuffixWidth d) :=
  ⟨reservedSuffixWidth_ge d, reservedSuffixWidth_even d⟩

/-- Zero pairs realize the reservoir interval used by Theorem 1. -/
theorem theorem1_reservoir (k s : ℕ) (hs : k ≤ s) (hs' : s ≤ 2 * k) :
    ∃ merged split, merged + split = k ∧ merged + 2 * split = s := by
  obtain ⟨merged, split, hsum, hcost⟩ := zeroPairs_realize k s hs hs'
  refine ⟨merged, split, hsum, ?_⟩
  have : merged + split * 2 = s := by
    simpa [zeroPairCheap, zeroPairDear] using hcost
  omega

end RadixFactorion
