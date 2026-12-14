import Project.Workspace.Common.Membership

/-!
# Ordinary factorions

One-digit blocks and the ordinary factorion predicate.
-/

namespace A182478

/-- One-digit blocks of `n`, used for ordinary factorions. -/
def digitBlocks (n : ℕ) : List (List ℕ) :=
  (decimalDigits n).map fun d => [d]

/-- `n` equals the sum of the factorials of its decimal digits. -/
def IsFactorion (n : ℕ) : Prop :=
  decimalDigits n ≠ [] ∧ truncationSum (digitBlocks n) = n

theorem flatten_map_singleton (l : List ℕ) : (l.map fun d => [d]).flatten = l := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    simp [ih]

theorem flatten_digitBlocks (n : ℕ) : (digitBlocks n).flatten = decimalDigits n :=
  flatten_map_singleton (decimalDigits n)

theorem factorion_mem {n : ℕ} (h : IsFactorion n) : IsMember n := by
  refine ⟨digitBlocks n, ?_, h.2⟩
  refine ⟨?_, ?_, flatten_digitBlocks n⟩
  · intro hnil
    apply h.1
    have hflat : decimalDigits n = (digitBlocks n).flatten := (flatten_digitBlocks n).symm
    simpa [hnil] using hflat
  · intro b hb
    simp [digitBlocks] at hb
    obtain ⟨digit, hdigit, hbdigit⟩ := hb
    subst hbdigit
    refine ⟨by simp, ?_⟩
    intro x hx
    have hxeq : x = digit := by simpa using hx
    rw [hxeq]
    have hmem : digit ∈ Nat.digits 10 n := by
      simpa [decimalDigits] using hdigit
    exact Nat.digits_lt_base (by decide : 1 < 10) hmem

end A182478
