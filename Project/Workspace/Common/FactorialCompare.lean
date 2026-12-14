import Project.Workspace.Common.Bounds

/-!
# Factorial comparison

Factorial comparison, factorial gaps, and sum bounds used by several classes.
-/

namespace A182478

theorem sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (F : ℕ)
    (h : ∀ a ∈ l, f a ≤ F) : (l.map f).sum ≤ l.length * F := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : f a ≤ F := h a (by simp)
    have hrest : ∀ x ∈ rest, f x ≤ F := fun x hx => h x (by simp [hx])
    have ih' := ih hrest
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := Nat.add_le_add ha ih'
    exact le_trans this (le_of_eq (Nat.add_comm F (rest.length * F)))

/-- For `M ≥ 2`, factorial comparison is value comparison. -/
theorem le_of_factorial_le {a M : ℕ} (hM : 2 ≤ M)
    (h : Nat.factorial a ≤ Nat.factorial M) : a ≤ M := by
  by_contra hle
  have hlt : M < a := Nat.lt_of_not_ge hle
  have hpos : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) hM
  have : Nat.factorial M < Nat.factorial a := (Nat.factorial_lt hpos).mpr hlt
  exact Nat.not_le_of_gt this h

theorem le_one_of_factorial_le_one {a : ℕ} (h : Nat.factorial a ≤ 1) : a ≤ 1 := by
  have heq : Nat.factorial a = 1 :=
    le_antisymm h (Nat.succ_le_of_lt (Nat.factorial_pos a))
  exact (Nat.factorial_eq_one).mp heq

theorem factorial_succ_eq (n : ℕ) : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n :=
  Nat.factorial_succ n

/-- The gap between consecutive factorials grows. -/
theorem factorial_gap_grows {n : ℕ} (hn : 1 ≤ n) :
    Nat.factorial n - Nat.factorial (n - 1) ≤ Nat.factorial (n + 1) - Nat.factorial n := by
  have hnpos : 0 < n := hn
  have hpred : Nat.factorial n = n * Nat.factorial (n - 1) :=
    (Nat.mul_factorial_pred (Nat.ne_of_gt hnpos)).symm
  have hsucc : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
  have hgap1 : Nat.factorial n - Nat.factorial (n - 1) = (n - 1) * Nat.factorial (n - 1) := by
    rw [hpred, Nat.mul_sub_right_distrib, Nat.one_mul]
  have hgap2 : Nat.factorial (n + 1) - Nat.factorial n = n * Nat.factorial n := by
    rw [hsucc, Nat.succ_mul, Nat.add_sub_cancel]
  rw [hgap1, hgap2, hpred]
  have hle : n - 1 ≤ n * n :=
    le_trans (Nat.sub_le n 1) (Nat.le_mul_of_pos_right n hnpos)
  calc
    (n - 1) * Nat.factorial (n - 1) ≤ (n * n) * Nat.factorial (n - 1) :=
      Nat.mul_le_mul_right _ hle
    _ = n * (n * Nat.factorial (n - 1)) := by rw [Nat.mul_assoc]

end A182478
