import Project.Generalization.BlockFactorion.Bushuev
import Project.Workspace.Palindromic.Basic

/-!
# Palindromic Bushuev witnesses

A Bushuev witness ends with the digits of its parameter `m`. A palindrome does
not end in `0`, so a palindromic Bushuev witness has `m % 10 ≠ 0`.
-/

namespace BlockFactorion

open A182478

/-- The last digit of a Bushuev witness equals the last digit of its parameter. -/
theorem bushuevWitness_mod10_eq_parameter {m n : ℕ} {tail : List (List ℕ)}
    (h : IsBushuevWitness m n tail) : n % 10 = m % 10 := by
  obtain ⟨hm, hflat, _hblocks, _hcost, r, hn⟩ := h
  have hmpos : 0 < m := lt_of_lt_of_le threshold_pos hm
  have hnpos : 0 < n := by
    rw [hn]
    exact Nat.add_pos_left (Nat.factorial_pos m) r
  have hflat' : Nat.digits 10 m ++ tail.flatten = Nat.digits 10 n := by
    simpa [List.flatten_cons] using hflat
  have hmDigits : Nat.digits 10 m = m % 10 :: Nat.digits 10 (m / 10) := by
    simpa using Nat.digits_def' (b := 10) (n := m) (by decide : 1 < 10) hmpos
  have hnDigits : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) := by
    simpa using Nat.digits_def' (b := 10) (n := n) (by decide : 1 < 10) hnpos
  have hcons :
      Nat.digits 10 n = m % 10 :: (Nat.digits 10 (m / 10) ++ tail.flatten) := by
    rw [← hflat', hmDigits]
    rfl
  rw [hnDigits] at hcons
  exact (List.cons.inj hcons).1

/-- A palindromic Bushuev witness has parameter not divisible by `10`. -/
theorem palindromic_bushuevWitness_parameter_mod_ne_zero {m n : ℕ}
    {tail : List (List ℕ)} (h : IsBushuevWitness m n tail)
    (hpal : digitReversal n = n) : m % 10 ≠ 0 := by
  have heq : n % 10 = m % 10 := bushuevWitness_mod10_eq_parameter h
  obtain ⟨_hm, _hflat, _hblocks, _hcost, r, hn⟩ := h
  have hnpos : 0 < n := by
    rw [hn]
    exact Nat.add_pos_left (Nat.factorial_pos m) r
  have hn0 : n ≠ 0 := Nat.ne_of_gt hnpos
  have hmod : n % 10 ≠ 0 := mod_ne_zero_of_digitReversal_eq hn0 hpal
  simpa [heq] using hmod

/-- Every Bushuev witness of a palindromic member has parameter not ending in `0`. -/
theorem palindromic_bushuevMember_parameter_mod_ne_zero {n : ℕ}
    (_hn : n ∈ BushuevMembers) (hpal : digitReversal n = n) :
    ∀ m tail, IsBushuevWitness m n tail → m % 10 ≠ 0 := by
  intro m tail hw
  exact palindromic_bushuevWitness_parameter_mod_ne_zero hw hpal

end BlockFactorion
