import Project.Workspace.Common.LeastSignificant
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Factorial intervals from short blocks

A decimal pair can be split or merged, and the two factorial sums differ by at
most `99!`. A run of zero pairs realizes every sum from half the run length
through the run length. Appending further pairs covers an interval whose width
grows by one for each pair.
-/

namespace A182478

open Nat

/-- A partition of a least-significant digit string into blocks of length at most two. -/
def SmallPartition (digits : List ℕ) (s : ℕ) : Prop :=
  ∃ blocks : List (List ℕ), blocks.flatten = digits ∧
    (∀ b ∈ blocks, 0 < b.length ∧ b.length ≤ 2) ∧ leastSignificantCost blocks = s

theorem SmallPartition.append {x y : List ℕ} {a b : ℕ}
    (hx : SmallPartition x a) (hy : SmallPartition y b) :
    SmallPartition (x ++ y) (a + b) := by
  obtain ⟨xs, rfl, hxs, rfl⟩ := hx
  obtain ⟨ys, rfl, hys, rfl⟩ := hy
  refine ⟨xs ++ ys, by simp, ?_, ?_⟩
  · intro block hb
    rcases List.mem_append.mp hb with h | h
    · exact hxs _ h
    · exact hys _ h
  · simp [leastSignificantCost, List.map_append, List.sum_append]

theorem small_empty : SmallPartition [] 0 := ⟨[], rfl, by simp, rfl⟩

theorem small_single (a : ℕ) : SmallPartition [a] (a !) :=
  ⟨[[a]], rfl, by simp, by simp [leastSignificantCost, Nat.ofDigits]⟩

theorem small_pair (a b : ℕ) : SmallPartition [a, b] ((a + 10 * b)!) :=
  ⟨[[a, b]], rfl, by simp, by simp [leastSignificantCost, Nat.ofDigits]⟩

/-- Every sum from `lo` through `lo + width` has a short-block partition. -/
def Covers (ds : List ℕ) (lo width : ℕ) : Prop :=
  ∀ s, lo ≤ s → s ≤ lo + width → SmallPartition ds s

theorem Covers.append_fixed {ds tail : List ℕ} {lo w c : ℕ}
    (h : Covers ds lo w) (ht : SmallPartition tail c) :
    Covers (ds ++ tail) (lo + c) w := by
  intro s h₁ h₂
  have hp := (h (s - c) (by omega) (by omega)).append ht
  rwa [Nat.sub_add_cancel (by omega : c ≤ s)] at hp

theorem Covers.append_choice {ds tail : List ℕ} {lo w a b : ℕ}
    (h : Covers ds lo w) (ha : SmallPartition tail a) (hb : SmallPartition tail b)
    (hle : a ≤ b) (hgap : b - a ≤ w + 1) :
    Covers (ds ++ tail) (lo + a) (w + (b - a)) := by
  intro s h₁ h₂
  by_cases hs : s ≤ lo + a + w
  · exact h.append_fixed ha s h₁ hs
  · exact h.append_fixed hb s (by omega) (by omega)

theorem zeros_cover (k : ℕ) : Covers (List.replicate (2 * k) 0) k k := by
  induction k with
  | zero =>
    intro s h₁ h₂
    have : s = 0 := by omega
    subst s
    exact small_empty
  | succ k ih =>
    have h₁ : SmallPartition [0, 0] 1 := small_pair 0 0
    have h₂ : SmallPartition [0, 0] 2 := ⟨[[0], [0]], rfl, by simp, rfl⟩
    have h := ih.append_choice h₁ h₂ (by omega) (by omega)
    simpa [Nat.mul_succ, List.replicate_add] using h

theorem factorial_le_nine {a : ℕ} (ha : a < 10) : a ! ≤ 362880 := by
  exact (Nat.factorial_le (show a ≤ 9 by omega)).trans (by decide : Nat.factorial 9 ≤ 362880)

theorem pair_values {a b : ℕ} (ha : a < 10) (hb : b < 10) :
    ∃ u v, SmallPartition [a, b] u ∧ SmallPartition [a, b] v ∧
      u ≤ 2 * 362880 ∧ u < v ∧ v - u ≤ Nat.factorial 99 := by
  have hsplit : SmallPartition [a, b] (a ! + b !) :=
    (small_single a).append (small_single b)
  by_cases hz : b = 0
  · subst b
    refine ⟨a !, a ! + 1, ?_, hsplit, ?_, by omega, ?_⟩
    · simpa using small_pair a 0
    · have := factorial_le_nine ha
      omega
    · simpa using Nat.succ_le_of_lt (Nat.factorial_pos 99)
  · let v := a + 10 * b
    have hv : 10 ≤ v ∧ v ≤ 99 ∧ a < v ∧ b < v := by dsimp [v]; omega
    have hfa := Nat.factorial_le (show a ≤ v - 1 by omega)
    have hfb := Nat.factorial_le (show b ≤ v - 1 by omega)
    have heq : v ! = v * (v - 1)! := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, Nat.factorial_succ]
      rw [show v - 1 + 1 = v by omega]
    refine ⟨a ! + b !, v !, hsplit, small_pair a b, ?_, ?_, ?_⟩
    · have := factorial_le_nine ha
      have := factorial_le_nine hb
      omega
    · have hpos := Nat.factorial_pos (v - 1)
      rw [heq]
      have hmul := Nat.mul_le_mul_right ((v - 1)!) hv.1
      omega
    · exact (Nat.sub_le ..).trans (Nat.factorial_le hv.2.1)

/-- Appending decimal pairs extends a sufficiently wide interval by at
least one for each pair. The low endpoint costs at most `9!` per digit. -/
theorem cover_pairs (xs : List ℕ) (hd : ∀ a ∈ xs, a < 10)
    (p : List ℕ) (lo w : ℕ) (h : Covers p lo w) (hw : Nat.factorial 99 ≤ w)
    (hlo : lo ≤ p.length * 362880) :
    ∃ l, Covers (p ++ xs) l (w + xs.length / 2) ∧
      l ≤ (p.length + xs.length) * 362880 := by
  match xs with
  | [] => exact ⟨lo, by simpa using h, by simpa using hlo⟩
  | [a] =>
    refine ⟨lo + a !, by simpa using h.append_fixed (small_single a), ?_⟩
    have := factorial_le_nine (hd a (by simp))
    simp only [List.length_singleton]
    omega
  | a :: b :: tail =>
    obtain ⟨u, v, hu, hv, huBound, huv, hvBound⟩ :=
      pair_values (hd a (by simp)) (hd b (by simp))
    have h' := h.append_choice hu hv (Nat.le_of_lt huv) (by omega)
    have hlo' : lo + u ≤ (p ++ [a, b]).length * 362880 := by simp; omega
    obtain ⟨l, hl, hlBound⟩ := cover_pairs tail (fun i hi => hd i (by simp [hi]))
      (p ++ [a, b]) (lo + u) (w + (v - u)) h' (by omega) hlo'
    refine ⟨l, ?_, ?_⟩
    · intro s hs hs'
      have hs'' : s ≤ l + (w + (v - u) + tail.length / 2) := by simp at hs'; omega
      simpa [List.append_assoc] using hl s hs hs''
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlBound

theorem singleton_partition (ds : List ℕ) (hd : ∀ i ∈ ds, i < 10) :
    ∃ s, SmallPartition ds s ∧ s ≤ ds.length * 362880 := by
  induction ds with
  | nil => exact ⟨0, small_empty, by simp⟩
  | cons a ds ih =>
    obtain ⟨s, hs, hsBound⟩ := ih (fun i hi => hd i (by simp [hi]))
    have ha := factorial_le_nine (hd a (by simp))
    exact ⟨a ! + s, (small_single a).append hs, by simp; omega⟩

end A182478
