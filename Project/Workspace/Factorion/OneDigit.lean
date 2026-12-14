import Project.Workspace.Palindromic.Basic
import Project.Workspace.Common.Bounds
import Project.Workspace.Common.FactorialCompare
import Project.Workspace.LeadingLargest.Basic

/-!
# One-digit block members
-/

namespace A182478

/-- Every block has length `1`. -/
def OneDigitBlocks (bs : List (List ℕ)) : Prop :=
  ∀ b ∈ bs, b.length = 1

theorem oneDigitBlock_reverse {b : List ℕ} (hlen : b.length = 1) :
    b.reverse = b := by
  match b with
  | [d] => simp
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

theorem oneDigitBlocks_palindrome {bs : List (List ℕ)}
    (h : OneDigitBlocks bs) : ∀ b ∈ bs, b.reverse = b :=
  fun b hb => oneDigitBlock_reverse (h b hb)

theorem blockValue_length_one {b : List ℕ} (hlen : b.length = 1) :
    ∃ d, b = [d] ∧ blockValue b = d := by
  match b with
  | [d] =>
    refine ⟨d, rfl, ?_⟩
    simp [blockValue]
  | [] => simp at hlen
  | _ :: _ :: _ => simp at hlen

theorem blockFactorial_le_nine_factorial {b : List ℕ}
    (hb : IsBlock b) (hlen : b.length = 1) :
    blockFactorial b ≤ Nat.factorial 9 := by
  obtain ⟨d, hb', hval⟩ := blockValue_length_one hlen
  have hd : d < 10 := hb.2 d (by simp [hb'])
  have : d ≤ 9 := Nat.le_pred_of_lt hd
  simpa [blockFactorial, hval] using Nat.factorial_le this

theorem oneDigit_sum_le {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (h1 : OneDigitBlocks bs) :
    n ≤ digitLength n * Nat.factorial 9 := by
  have hle : ∀ c ∈ bs, blockFactorial c ≤ Nat.factorial 9 := by
    intro c hc
    exact blockFactorial_le_nine_factorial (hT.2.1 c hc) (h1 c hc)
  have hsum : truncationSum bs ≤ bs.length * Nat.factorial 9 :=
    sum_map_le_length_mul bs blockFactorial (Nat.factorial 9) hle
  have hk : bs.length ≤ digitLength n := blocks_length_le_digits hT
  have hnle : n ≤ bs.length * Nat.factorial 9 := by
    simpa [hS] using hsum
  exact le_trans hnle (Nat.mul_le_mul_right _ hk)

theorem digitLength_lt_of_oneDigit {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (h1 : OneDigitBlocks bs) (hn : n ≠ 0) :
    digitLength n < digitBound (Nat.factorial 9) := by
  have hle := oneDigit_sum_le hT hS h1
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn
  by_contra hge
  have hge' : digitBound (Nat.factorial 9) ≤ digitLength n := Nat.le_of_not_gt hge
  have hlt : digitLength n * Nat.factorial 9 < 10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge (Nat.factorial 9) _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

/-- Members that have a witnessing truncation into one-digit blocks. -/
def OneDigitBlockMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ OneDigitBlocks bs }

theorem oneDigitBlockMembers_finite : OneDigitBlockMembers.Finite := by
  refine Set.Finite.subset
    (Set.finite_le_nat (10 ^ digitBound (Nat.factorial 9))) ?_
  intro n hn
  obtain ⟨bs, hT, hS, h1⟩ := hn
  have hn0 : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  have hDlt : digitLength n < digitBound (Nat.factorial 9) :=
    digitLength_lt_of_oneDigit hT hS h1 hn0
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤ 10 ^ digitBound (Nat.factorial 9) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hDlt)
  exact Nat.le_of_lt (lt_of_lt_of_le hnlt hmono)


end A182478
