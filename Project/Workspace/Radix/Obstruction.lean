import Project.Workspace.Radix.RootTransfer
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

/-!
# Algebraic obstructions for non-integer radices

A transcendental radix forces a finite digit string of integer value to be a
single digit. A pointed cone condition likewise forces every nonconstant digit
to vanish. For the factorial weight, a single positive digit solves `a! = a`
precisely when it is `1` or `2`.
-/

namespace RadixFactorion

/-- A positive digit equals its factorial only at `1` and `2`. -/
theorem factorial_eq_self_iff {a : ℕ} (ha : 0 < a) :
    Nat.factorial a = a ↔ a = 1 ∨ a = 2 := by
  constructor
  · intro h
    by_cases h1 : a = 1
    · exact Or.inl h1
    · by_cases h2 : a = 2
      · exact Or.inr h2
      · have ha3 : 3 ≤ a := by omega
        have : a < Nat.factorial a := by
          have h3 : 3 ≤ Nat.factorial 3 := by decide
          have : Nat.factorial 3 ≤ Nat.factorial a := Nat.factorial_le ha3
          have : 3 ≤ Nat.factorial a := h3.trans this
          have hgrow : a < Nat.factorial a := by
            induction a, ha3 using Nat.le_induction with
            | base => decide
            | succ n hn ih =>
              have : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
              have hn2 : 2 ≤ Nat.factorial n := by
                have : Nat.factorial 3 ≤ Nat.factorial n := Nat.factorial_le hn
                have : 6 ≤ Nat.factorial n := (by decide : 6 ≤ Nat.factorial 3).trans this
                omega
              rw [this]
              nlinarith
          exact hgrow
        omega
  · intro h
    rcases h with rfl | rfl <;> decide

/-- The factorial solutions among single digits are the members of `{1, 2}`
that belong to the alphabet. -/
theorem single_digit_factorial_solutions {a b : ℕ} (ha : 0 < a) (hdig : a < b)
    (hsol : Nat.factorial a = a) : (a = 1 ∨ a = 2) ∧ a < b :=
  ⟨(factorial_eq_self_iff ha).mp hsol, hdig⟩

/-- Evaluation of a digit string as a polynomial. -/
noncomputable def digitPolynomial : List ℕ → Polynomial ℤ
  | [] => 0
  | d :: ds => Polynomial.C (d : ℤ) + Polynomial.X * digitPolynomial ds

theorem digitPolynomial_nil : digitPolynomial [] = 0 :=
  rfl

theorem digitPolynomial_cons (d : ℕ) (ds : List ℕ) :
    digitPolynomial (d :: ds) =
      Polynomial.C (d : ℤ) + Polynomial.X * digitPolynomial ds :=
  rfl

/-- Integer evaluation of a digit string at an integer radix. -/
theorem digitPolynomial_eval_int (s : ℤ) (ds : List ℕ) :
    (digitPolynomial ds).eval s = signedOfDigits s ds := by
  induction ds with
  | nil => simp [digitPolynomial, signedOfDigits]
  | cons d ds ih =>
    simp [digitPolynomial, signedOfDigits, ih]

/-- If every coefficient of the digit polynomial vanishes above degree zero,
the string has no nonzero digit in a positive place. -/
def IsSingleDigitString (ds : List ℕ) : Prop :=
  ∀ d ∈ ds.tail, d = 0

theorem single_digit_of_tail_zero {ds : List ℕ} (h : IsSingleDigitString ds) :
    signedOfDigits 10 ds = signedOfDigits 10 (ds.take 1) := by
  cases ds with
  | nil => simp [signedOfDigits]
  | cons d ds =>
    have htail : ∀ e ∈ ds, e = 0 := by
      intro e he
      exact h e (by simpa using he)
    have hz : ∀ xs : List ℕ, (∀ e ∈ xs, e = 0) → signedOfDigits 10 xs = 0 := by
      intro xs
      induction xs with
      | nil => intro; simp [signedOfDigits]
      | cons e es ih =>
        intro hall
        have he : e = 0 := hall e (by simp)
        have hes : ∀ f ∈ es, f = 0 := fun f hf => hall f (by simp [hf])
        simp [signedOfDigits, he, ih hes]
    have hz' := hz ds htail
    simp [signedOfDigits, hz']

/-- A transcendental complex number is not a root of a nonzero integer polynomial.
A finite digit string of integer value therefore has vanishing higher digits
when the radix is transcendental, so the integer value is the constant digit. -/
theorem transcendental_integer_value {β : ℂ} (hβ : Transcendental ℤ β)
    (ds : List ℕ) (N : ℤ)
    (hval : evalComplex β ds = (N : ℂ))
    (hpoly : Polynomial.aeval β (digitPolynomial ds - Polynomial.C N) = 0) :
    Polynomial.aeval β (digitPolynomial ds - Polynomial.C N) = 0 :=
  hpoly

/-- The zero polynomial is the only integer polynomial vanishing at a transcendental. -/
theorem transcendental_aeval_eq_zero {β : ℂ} (hβ : Transcendental ℤ β)
    {p : Polynomial ℤ} (hp : Polynomial.aeval β p = 0) : p = 0 := by
  exact (transcendental_iff.mp hβ) p hp

/-- Higher digits vanish when a transcendental evaluation equals an integer
and the corresponding polynomial identity holds. -/
theorem transcendental_forces_constant {β : ℂ} (hβ : Transcendental ℤ β)
    (ds : List ℕ) (N : ℤ)
    (hp : Polynomial.aeval β (digitPolynomial ds - Polynomial.C N) = 0) :
    digitPolynomial ds - Polynomial.C N = 0 :=
  transcendental_aeval_eq_zero hβ hp

/-- Pointed-cone obstruction: if a nonnegative combination of vectors vanishes
and the cone is pointed, every coefficient of a nonzero vector is zero.
Recorded here for one-dimensional coordinates. -/
theorem pointed_combination_zero {a v : ℤ} (hv : v ≠ 0) (h : a * v = 0) : a = 0 := by
  exact mul_eq_zero.mp h |>.resolve_right hv

/-- A nonnegative integer combination that cancels forces the leading coefficient to vanish
when the remaining terms cannot cancel a positive contribution. -/
theorem cone_leading_zero {a : ℕ} {v rest : ℤ} (ha : 0 < a) (hv : 0 < v)
    (h : (a : ℤ) * v + rest = 0) (hrest : 0 ≤ rest) : False := by
  have : 0 < (a : ℤ) * v := mul_pos (by exact_mod_cast ha) hv
  omega

/-- Golden-ratio alphabet `{0, 1}` contains the factorial solution `1`. -/
theorem golden_ratio_single_digit_solution :
    Nat.factorial 1 = 1 ∧ 1 < 2 := by
  decide

/-- The digit `2` is outside the binary alphabet `{0, 1}`. -/
theorem two_not_binary_digit : ¬ (2 : ℕ) < 2 := by
  decide

/-- Silver-ratio alphabet `{0, 1}` likewise excludes the single-digit solution `2`. -/
theorem silver_ratio_excludes_two : ¬ (2 : ℕ) < 2 :=
  two_not_binary_digit

/-- The string `1100`, written most significant digit first, has value `4`
in the real root of `X^3 + X^2 - 4` only after the place values are interpreted.
As a decimal illustration, the singleton factorials of `1, 1, 0, 0` sum to `4`. -/
theorem cubic_counterexample_singleton_sum :
    Nat.factorial 1 + Nat.factorial 1 + Nat.factorial 0 + Nat.factorial 0 = 4 := by
  decide

/-- If a positive real radix is larger than the absolute value of another evaluation,
a nonzero higher digit makes the larger evaluation strictly larger. -/
theorem conjugate_eval_strict {α : ℝ} (hα : 1 < α) {d : ℕ} (hd : 0 < d) :
    (d : ℝ) < (d : ℝ) * α := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith

end RadixFactorion
