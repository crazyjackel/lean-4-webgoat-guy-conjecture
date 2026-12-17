import Project.Workspace.Palindromic.Leading
import Project.Workspace.Factorion.OneDigit
import Project.Workspace.Modular.LastDigit

/-!
# Members with small block values

A witnessing truncation whose block values are all at most `9` satisfies
`n ≤ digitLength n * 9!`, even when the blocks carry padding zeros. The digit
length is then bounded, so those members are finite. A member outside this
class has, in every witnessing truncation, a block of value at least `10`.
-/

namespace A182478

/-- Every block value is at most `B`. -/
def AllBlockValuesAtMost (bs : List (List ℕ)) (B : ℕ) : Prop :=
  ∀ b ∈ bs, blockValue b ≤ B

/-- Members that have a witnessing truncation whose block values are all at most `B`. -/
def SmallValueMembers (B : ℕ) : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧
      AllBlockValuesAtMost bs B }

theorem blockFactorial_le_nine_factorial_of_value_le {b : List ℕ}
    (h : blockValue b ≤ 9) :
    blockFactorial b ≤ Nat.factorial 9 := by
  simpa [blockFactorial] using Nat.factorial_le h

theorem smallValue_sum_le_nine {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hB : AllBlockValuesAtMost bs 9) :
    n ≤ digitLength n * Nat.factorial 9 := by
  have hle : ∀ c ∈ bs, blockFactorial c ≤ Nat.factorial 9 := by
    intro c hc
    exact blockFactorial_le_nine_factorial_of_value_le (hB c hc)
  have hsum : truncationSum bs ≤ bs.length * Nat.factorial 9 :=
    sum_map_le_length_mul bs blockFactorial (Nat.factorial 9) hle
  have hk : bs.length ≤ digitLength n := blocks_length_le_digits hT
  have hnle : n ≤ bs.length * Nat.factorial 9 := by
    simpa [hS] using hsum
  exact le_trans hnle (Nat.mul_le_mul_right _ hk)

theorem digitLength_lt_of_smallValue_nine {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hB : AllBlockValuesAtMost bs 9) (hn : n ≠ 0) :
    digitLength n < digitBound (Nat.factorial 9) := by
  have hle := smallValue_sum_le_nine hT hS hB
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn
  by_contra hge
  have hge' : digitBound (Nat.factorial 9) ≤ digitLength n := Nat.le_of_not_gt hge
  have hlt : digitLength n * Nat.factorial 9 < 10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge (Nat.factorial 9) _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

theorem smallValueMembers_nine_finite : (SmallValueMembers 9).Finite := by
  refine Set.Finite.subset
    (Set.finite_le_nat (10 ^ digitBound (Nat.factorial 9))) ?_
  intro n hn
  obtain ⟨bs, hT, hS, hB⟩ := hn
  have hn0 : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  have hDlt : digitLength n < digitBound (Nat.factorial 9) :=
    digitLength_lt_of_smallValue_nine hT hS hB hn0
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤ 10 ^ digitBound (Nat.factorial 9) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hDlt)
  exact Nat.le_of_lt (lt_of_lt_of_le hnlt hmono)

theorem oneDigitBlocks_values_le_nine {bs : List (List ℕ)}
    (hTblocks : ∀ b ∈ bs, IsBlock b) (h1 : OneDigitBlocks bs) :
    AllBlockValuesAtMost bs 9 := by
  intro b hb
  obtain ⟨d, hb', hval⟩ := blockValue_length_one (h1 b hb)
  have hd : d < 10 := (hTblocks b hb).2 d (by simp [hb'])
  have : d ≤ 9 := Nat.le_pred_of_lt hd
  simpa [hval] using this

theorem oneDigitBlockMembers_subset_smallValue :
    OneDigitBlockMembers ⊆ SmallValueMembers 9 := by
  intro n hn
  obtain ⟨bs, hT, hS, h1⟩ := hn
  exact ⟨bs, hT, hS, oneDigitBlocks_values_le_nine (fun b hb => hT.2.1 b hb) h1⟩

theorem blockFactorial_le_twentyfour_of_value_le_four {b : List ℕ}
    (h : blockValue b ≤ 4) :
    blockFactorial b ≤ 24 := by
  have hfac : blockFactorial b ≤ Nat.factorial 4 := by
    simpa [blockFactorial] using Nat.factorial_le h
  have h4 : Nat.factorial 4 = 24 := by decide
  simpa [h4] using hfac

theorem smallValue_sum_le_four {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hB : AllBlockValuesAtMost bs 4) :
    n ≤ digitLength n * 24 := by
  have hle : ∀ c ∈ bs, blockFactorial c ≤ 24 := by
    intro c hc
    exact blockFactorial_le_twentyfour_of_value_le_four (hB c hc)
  have hsum : truncationSum bs ≤ bs.length * 24 :=
    sum_map_le_length_mul bs blockFactorial 24 hle
  have hk : bs.length ≤ digitLength n := blocks_length_le_digits hT
  have hnle : n ≤ bs.length * 24 := by
    simpa [hS] using hsum
  exact le_trans hnle (Nat.mul_le_mul_right _ hk)

theorem digitLength_lt_of_smallValue_four {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hB : AllBlockValuesAtMost bs 4) (hn : n ≠ 0) :
    digitLength n < digitBound 24 := by
  have hle := smallValue_sum_le_four hT hS hB
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn
  by_contra hge
  have hge' : digitBound 24 ≤ digitLength n := Nat.le_of_not_gt hge
  have hlt : digitLength n * 24 < 10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge 24 _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

theorem smallValueMembers_four_finite : (SmallValueMembers 4).Finite := by
  refine Set.Finite.subset
    (Set.finite_le_nat (10 ^ digitBound 24)) ?_
  intro n hn
  obtain ⟨bs, hT, hS, hB⟩ := hn
  have hn0 : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  have hDlt : digitLength n < digitBound 24 :=
    digitLength_lt_of_smallValue_four hT hS hB hn0
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤ 10 ^ digitBound 24 :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hDlt)
  exact Nat.le_of_lt (lt_of_lt_of_le hnlt hmono)

theorem smallValueMembers_four_subset_nine :
    SmallValueMembers 4 ⊆ SmallValueMembers 9 := by
  intro n hn
  obtain ⟨bs, hT, hS, hB⟩ := hn
  refine ⟨bs, hT, hS, ?_⟩
  intro b hb
  exact le_trans (hB b hb) (by decide : 4 ≤ 9)

/-- A member outside `SmallValueMembers 9` has a block of value at least `10`
in every witnessing truncation. -/
theorem exists_blockValue_ge_ten_of_not_smallValue {n : ℕ}
    (_hmem : n ∈ seq) (hout : n ∉ SmallValueMembers 9)
    {bs : List (List ℕ)} (hT : IsTruncation n bs)
    (hS : truncationSum bs = n) :
    ∃ b ∈ bs, 10 ≤ blockValue b := by
  by_contra hnone
  push Not at hnone
  have hB : AllBlockValuesAtMost bs 9 := by
    intro b hb
    have : blockValue b < 10 := hnone b hb
    omega
  exact hout ⟨bs, hT, hS, hB⟩

theorem smallValue_inter_finite (s : Set ℕ) :
    (s ∩ SmallValueMembers 9).Finite :=
  smallValueMembers_nine_finite.subset fun _ hn => hn.2

theorem palindromic_smallValue_finite :
    (PalindromicMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem leadingLargest_smallValue_finite :
    (LeadingLargestMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem trailingLargest_smallValue_finite :
    (TrailingLargestMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem middlePivot_smallValue_finite :
    (MiddlePivotMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem leadingSmallest_smallValue_finite :
    (LeadingSmallestMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem trailingSmallest_smallValue_finite :
    (TrailingSmallestMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem mixed_smallValue_finite :
    (LeadingLargestTrailingSmallestMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem nonPalindromicLeading_smallValue_finite :
    (NonPalindromicLeadingLargestMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem nonPalindromicTrailing_smallValue_finite :
    (NonPalindromicTrailingLargestMembers ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem lastDigitClass_smallValue_finite (L : ℕ) :
    (lastDigitClass seq L ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

theorem lastDigitClass_smallValue_finite_of_subset {s : Set ℕ} (L : ℕ) :
    (lastDigitClass s L ∩ SmallValueMembers 9).Finite :=
  smallValue_inter_finite _

end A182478
