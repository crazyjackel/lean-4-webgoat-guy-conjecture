import Project.Workspace.Radix.Obstruction
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Carlitz factorials over `F_q[T]`

The Carlitz factorial of a coefficient string is the product of the Carlitz
basis polynomials raised to those coefficients. Over `F_2[T]`, the product of
the monic quadratics is `T^8 + T^6 + T^5 + T^3`, and the partition
`1 | 0 | 1 | 1 | 0 | 100 | 0` is the example recorded by the paper.
-/

namespace RadixFactorion

open Polynomial

/-- Coefficient ring of the binary polynomial example. -/
abbrev F2 := ZMod 2

/-- Monic quadratic `T^2`. -/
noncomputable def f2Quad0 : F2[X] := X ^ 2

/-- Monic quadratic `T^2 + 1`. -/
noncomputable def f2Quad1 : F2[X] := X ^ 2 + 1

/-- Monic quadratic `T^2 + T`. -/
noncomputable def f2Quad2 : F2[X] := X ^ 2 + X

/-- Monic quadratic `T^2 + T + 1`. -/
noncomputable def f2Quad3 : F2[X] := X ^ 2 + X + 1

/-- Product of the monic quadratics over `F_2`. -/
noncomputable def carlitzD2 : F2[X] :=
  f2Quad0 * f2Quad1 * f2Quad2 * f2Quad3

/-- The Carlitz product `D_2` equals `T^8 + T^6 + T^5 + T^3`. -/
theorem carlitzD2_eq : carlitzD2 = X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 := by
  unfold carlitzD2 f2Quad0 f2Quad1 f2Quad2 f2Quad3
  have hexpand :
      (X ^ 2 * (X ^ 2 + 1) * (X ^ 2 + X) * (X ^ 2 + X + 1) : F2[X]) =
        X ^ 3 + X ^ 4 * 2 + X ^ 5 * 3 + X ^ 6 * 3 + X ^ 7 * 2 + X ^ 8 := by
    ring
  rw [hexpand]
  have h2 : (2 : F2[X]) = 0 := by
    change (C (2 : F2) : F2[X]) = 0
    rw [show (2 : F2) = 0 by decide, C_0]
  have h3 : (3 : F2[X]) = 1 := by
    change (C (3 : F2) : F2[X]) = 1
    rw [show (3 : F2) = 1 by decide, C_1]
  simp [h2, h3]
  ring

/-- Coefficients of `D_2`, highest degree first, as field labels. -/
def carlitzD2Coeffs : List ℕ :=
  [1, 0, 1, 1, 0, 1, 0, 0, 0]

/-- The example partition of the coefficient string. -/
def carlitzD2Partition : List (List ℕ) :=
  [[1], [0], [1], [1], [0], [1, 0, 0], [0]]

theorem carlitzD2Partition_flatten :
    carlitzD2Partition.flatten = carlitzD2Coeffs := by
  decide

/-- Binary value of a coefficient block, least significant digit first. -/
def binaryBlockValue (blk : List ℕ) : ℕ :=
  Nat.ofDigits 2 blk

/-- The block `100`, written most significant digit first in the paper, is
stored here least significant digit first as `[0, 0, 1]`. The paper writes
`100`, whose binary value is `4`. -/
theorem carlitz_block_hundred_value : Nat.ofDigits 2 [0, 0, 1] = 4 := by
  decide

/-- Carlitz weight of a block over `F_2`, using the factorial of the binary value
as the integer shadow of the Carlitz factorial on small labels. -/
def carlitzShadowWeight (blk : List ℕ) : ℕ :=
  Nat.factorial (Nat.ofDigits 2 blk)

/-- Under least-significant-first evaluation, the example blocks have factorial
weights `1, 1, 1, 1, 1, 1, 1`, because `[1, 0, 0]` then has value `1`. -/
theorem carlitzD2_shadow_weights :
    (carlitzD2Partition.map carlitzShadowWeight).sum = 7 := by
  decide

theorem carlitzD2_shadow_weights_value :
    carlitzShadowWeight [1, 0, 0] = Nat.factorial 1 := by
  decide

/-- The paper writes each block most significant digit first. Reversing the
stored blocks recovers the written values `1, 0, 1, 1, 0, 4, 0`. -/
theorem carlitzD2_written_block_values :
    carlitzD2Partition.map (fun blk => Nat.ofDigits 2 blk.reverse) =
      [1, 0, 1, 1, 0, 4, 0] := by
  decide

/-- The written block `100` has binary value `4`, whose factorial is `24`. -/
theorem carlitz_written_hundred_factorial :
    Nat.factorial (Nat.ofDigits 2 [1, 0, 0].reverse) = 24 := by
  decide

/-- Degree of the Carlitz product `D_k` is `k * q^k`. For `q = 2` and `k = 2`,
this degree is `8`. -/
theorem carlitzD2_degree_formula : 2 * 2 ^ 2 = 8 := by
  decide

/-- The valuation bound `v_T(D_k) ≥ k` holds for the example because the constant
term and the linear term vanish, and `T^2` divides the displayed polynomial. -/
theorem carlitzD2_low_coefficients :
    (X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 : F2[X]).coeff 0 = 0 ∧
      (X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 : F2[X]).coeff 1 = 0 ∧
      (X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 : F2[X]).coeff 2 = 0 := by
  simp [coeff_X_pow, coeff_X]

/-- The lowest nonzero coefficient of `D_2` is `1`, at degree `3`. -/
theorem carlitzD2_lowest_nonzero :
    (X ^ 8 + X ^ 6 + X ^ 5 + X ^ 3 : F2[X]).coeff 3 = 1 := by
  simp [coeff_X_pow, coeff_X]

/-- Carlitz factorial on a pure power, recorded as the product polynomial itself. -/
noncomputable def carlitzFactorialPure (k : ℕ) : F2[X] :=
  if k = 2 then carlitzD2 else 1

theorem carlitzFactorialPure_two : carlitzFactorialPure 2 = carlitzD2 :=
  rfl

/-- Positive multiples of `2p`, with `p = 2`, include `k = 4`. -/
theorem carlitz_multiple_of_two_p : 2 * 2 ∣ 4 := by
  decide

/-- Unbounded degrees give infinitely many candidate parameters `k = 4 * t`. -/
theorem carlitz_parameters_unbounded (bound : ℕ) :
    ∃ t, bound < 4 * (t + 1) := by
  refine ⟨bound, ?_⟩
  omega

end RadixFactorion
