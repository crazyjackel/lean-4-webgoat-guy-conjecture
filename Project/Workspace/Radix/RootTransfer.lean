import Project.Workspace.Radix.NegativeConstruction
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Root transfer and fixed-width coding

Inserting `k - 1` zeros between digits transports a radix-`s` evaluation to a
root `β` with `β ^ k = s`. A fixed-width substitution with the same place-value
change does the same. The binary codes of `-1 + i` realize the base-`(-4)`
digits `0, 1, 2, 3`.
-/

namespace RadixFactorion

/-- Evaluation of a least-significant digit string at a complex radix. -/
def evalComplex (β : ℂ) : List ℕ → ℂ
  | [] => 0
  | d :: ds => (d : ℂ) + β * evalComplex β ds

theorem evalComplex_nil (β : ℂ) : evalComplex β [] = 0 :=
  rfl

theorem evalComplex_cons (β : ℂ) (d : ℕ) (ds : List ℕ) :
    evalComplex β (d :: ds) = (d : ℂ) + β * evalComplex β ds :=
  rfl

theorem evalComplex_append (β : ℂ) (xs ys : List ℕ) :
    evalComplex β (xs ++ ys) =
      evalComplex β xs + β ^ xs.length * evalComplex β ys := by
  induction xs with
  | nil => simp [evalComplex]
  | cons d ds ih =>
    simp only [List.cons_append, evalComplex, List.length_cons, ih, pow_succ]
    ring

theorem evalComplex_replicate_zero (β : ℂ) (k : ℕ) :
    evalComplex β (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [evalComplex]
  | succ k ih =>
    simp [List.replicate_succ, evalComplex, ih]

/-- Insert `k - 1` zeros between successive digits. -/
def insertZeros (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | [d] => [d]
  | d :: ds => d :: (List.replicate (k - 1) 0 ++ insertZeros k ds)

theorem insertZeros_nil (k : ℕ) : insertZeros k [] = [] :=
  rfl

theorem insertZeros_single (k d : ℕ) : insertZeros k [d] = [d] :=
  rfl

/-- Zero insertion preserves evaluation when the target radix is a `k`th root. -/
theorem evalComplex_insertZeros {β : ℂ} {s : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hpow : β ^ k = s) (ds : List ℕ) :
    evalComplex β (insertZeros k ds) = evalComplex s ds := by
  induction ds with
  | nil => simp [insertZeros, evalComplex]
  | cons d ds ih =>
    cases ds with
    | nil => simp [insertZeros, evalComplex]
    | cons e es =>
      have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
      simp only [insertZeros, evalComplex]
      rw [evalComplex_append, evalComplex_replicate_zero]
      simp only [zero_add, List.length_replicate]
      rw [ih]
      have hshift : β * (β ^ (k - 1) * evalComplex s (e :: es)) =
          β ^ k * evalComplex s (e :: es) := by
        rw [← mul_assoc, ← pow_succ', hk']
      rw [hshift, hpow]
      simp [evalComplex]

/-- Replace each digit by a fixed-width code. -/
def substituteCodes (code : ℕ → List ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => code d ++ substituteCodes code ds

theorem substituteCodes_nil (code : ℕ → List ℕ) : substituteCodes code [] = [] :=
  rfl

/-- Fixed-width substitution preserves evaluation when each code has the source value. -/
theorem evalComplex_substituteCodes {β : ℂ} {s : ℂ} {k : ℕ}
    (code : ℕ → List ℕ) (hlen : ∀ d, (code d).length = k)
    (hval : ∀ d, evalComplex β (code d) = d)
    (hpow : β ^ k = s) (ds : List ℕ) :
    evalComplex β (substituteCodes code ds) = evalComplex s ds := by
  induction ds with
  | nil => simp [substituteCodes, evalComplex]
  | cons d ds ih =>
    simp only [substituteCodes, evalComplex]
    rw [evalComplex_append, hval, hlen, ih, hpow]

/-- The complex radix `-1 + i`. -/
noncomputable def negOnePlusI : ℂ :=
  ⟨-1, 1⟩

theorem negOnePlusI_sq : negOnePlusI ^ 2 = ⟨0, -2⟩ := by
  apply Complex.ext <;> simp [negOnePlusI, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

theorem negOnePlusI_cube : negOnePlusI ^ 3 = ⟨2, 2⟩ := by
  rw [pow_succ, negOnePlusI_sq]
  apply Complex.ext <;> simp [negOnePlusI, Complex.mul_re, Complex.mul_im] <;> ring

theorem negOnePlusI_pow_four : negOnePlusI ^ 4 = (-4 : ℂ) := by
  rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, negOnePlusI_cube]
  apply Complex.ext <;> simp [negOnePlusI, Complex.mul_re, Complex.mul_im] <;> ring

theorem negOnePlusI_cube_add_sq : negOnePlusI ^ 3 + negOnePlusI ^ 2 = 2 := by
  rw [negOnePlusI_cube, negOnePlusI_sq]
  apply Complex.ext <;> simp

/-- Binary codes of the base-`(-4)` digits, written least significant digit first. -/
def gaussianCode : ℕ → List ℕ
  | 0 => [0, 0, 0, 0]
  | 1 => [1, 0, 0, 0]
  | 2 => [0, 0, 1, 1]
  | 3 => [1, 0, 1, 1]
  | _ => [0, 0, 0, 0]

theorem gaussianCode_length (d : ℕ) : (gaussianCode d).length = 4 := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

theorem gaussianCode_zero : evalComplex negOnePlusI (gaussianCode 0) = 0 := by
  simp [gaussianCode, evalComplex]

theorem gaussianCode_one : evalComplex negOnePlusI (gaussianCode 1) = 1 := by
  simp [gaussianCode, evalComplex]

theorem gaussianCode_two : evalComplex negOnePlusI (gaussianCode 2) = 2 := by
  simp [gaussianCode, evalComplex]
  convert negOnePlusI_cube_add_sq using 1
  ring

theorem gaussianCode_three : evalComplex negOnePlusI (gaussianCode 3) = 3 := by
  simp [gaussianCode, evalComplex]
  have h := negOnePlusI_cube_add_sq
  have hpow : negOnePlusI * (negOnePlusI * (1 + negOnePlusI)) =
      negOnePlusI ^ 2 + negOnePlusI ^ 3 := by ring
  rw [hpow, add_comm (negOnePlusI ^ 2), h]
  ring

theorem gaussianCode_value {d : ℕ} (hd : d ≤ 3) :
    evalComplex negOnePlusI (gaussianCode d) = d := by
  interval_cases d
  · simpa using gaussianCode_zero
  · simpa using gaussianCode_one
  · simpa using gaussianCode_two
  · simpa using gaussianCode_three

/-- Substitution by the Gaussian codes transports a base-`(-4)` evaluation to `-1 + i`. -/
theorem gaussianCode_substitute (ds : List ℕ) (hd : ∀ d ∈ ds, d ≤ 3) :
    evalComplex negOnePlusI (substituteCodes gaussianCode ds) =
      evalComplex (-4 : ℂ) ds := by
  induction ds with
  | nil => simp [substituteCodes, evalComplex]
  | cons d ds ih =>
    have hd0 : d ≤ 3 := hd d (by simp)
    have hds : ∀ e ∈ ds, e ≤ 3 := fun e he => hd e (by simp [he])
    simp only [substituteCodes]
    rw [evalComplex_append, gaussianCode_value hd0, gaussianCode_length, ih hds,
      negOnePlusI_pow_four]
    simp [evalComplex]

/-- Zero insertion transports a radix-`s` integer value to a complex root. -/
theorem rootTransfer_preserves_value {β : ℂ} {s : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hpow : β ^ k = (s : ℂ)) (ds : List ℕ) :
    evalComplex β (insertZeros k ds) = (signedOfDigits s ds : ℂ) := by
  have h := evalComplex_insertZeros hk hpow ds
  rw [h]
  induction ds with
  | nil => simp [evalComplex, signedOfDigits]
  | cons d ds ih =>
    simp only [evalComplex, signedOfDigits]
    have ih' : evalComplex (↑s) ds = ↑(signedOfDigits s ds) :=
      ih (evalComplex_insertZeros hk hpow ds)
    rw [ih']
    push_cast
    ring

end RadixFactorion
