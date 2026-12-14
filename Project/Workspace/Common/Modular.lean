import Project.Workspace.TrailingLargest.Basic
import Project.Workspace.Common.Membership

/-!
# Modular constraints and shared last-digit identities
-/

namespace A182478

/-- The last digits of a truncation sum match the last digits of the number. -/
def ModularConstraint (n modulus : ℕ) (bs : List (List ℕ)) : Prop :=
  truncationSum bs % modulus = n % modulus

theorem modularConstraint_of_sum {n modulus : ℕ} {bs : List (List ℕ)}
    (h : truncationSum bs = n) : ModularConstraint n modulus bs := by
  simp [ModularConstraint, h]

/-- The last digit of a leading-largest member is the small-factorial sum modulo `10`. -/
theorem leading_last_digit_eq_smallFactorialSum {n : ℕ} {bs : List (List ℕ)}
    (_hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (_hL : LeadingIsLargest bs) :
    n % 10 = smallFactorialSum bs % 10 :=
  member_mod10_eq_smallFactorialSum hS

/-- The last digit of a trailing-largest member is the small-factorial sum modulo `10`. -/
theorem trailing_last_digit_eq_smallFactorialSum_member {n : ℕ} {bs : List (List ℕ)}
    (_hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (_hL : TrailingIsLargest bs) :
    n % 10 = smallFactorialSum bs % 10 :=
  member_mod10_eq_smallFactorialSum hS

/-- The last digit of a trailing-largest member is the last digit of the trailing value. -/
theorem trailing_member_last_digit_eq_trailing_value {n : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (_hL : TrailingIsLargest (init ++ [b])) :
    blockValue b % 10 = smallFactorialSum (init ++ [b]) % 10 := by
  have hlast := trailing_last_digit_eq hT
  have hsmall := member_mod10_eq_smallFactorialSum hS
  exact hlast.trans hsmall

/-- Sum of the factorials of blocks whose value is less than `10`. -/
def lowFactorialSum (bs : List (List ℕ)) : ℕ :=
  ((bs.filter fun b => decide (blockValue b < 10)).map blockFactorial).sum

theorem sum_mod100_eq_low (bs : List (List ℕ)) :
    (bs.map blockFactorial).sum % 100 = lowFactorialSum bs % 100 := by
  induction bs with
  | nil => simp [lowFactorialSum]
  | cons b rest ih =>
    by_cases hsmall : blockValue b < 10
    · simp [lowFactorialSum, hsmall]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      simp [lowFactorialSum]
    · have hge : 10 ≤ blockValue b := Nat.le_of_not_gt hsmall
      have hdvd : 100 ∣ blockFactorial b := by
        simpa [blockFactorial] using hundred_dvd_factorial_of_ten_le hge
      have hzero : blockFactorial b % 100 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [lowFactorialSum, hsmall]
      rw [Nat.add_mod, hzero, ih]
      simp [lowFactorialSum]

/-- The last two digits of a member are determined by blocks of value less than `10`. -/
theorem member_mod100_eq_lowFactorialSum {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 100 = lowFactorialSum bs % 100 := by
  have hsum := sum_mod100_eq_low bs
  have : truncationSum bs % 100 = lowFactorialSum bs % 100 := by
    simpa [truncationSum] using hsum
  simpa [hS] using this

theorem leading_mod100_eq_lowFactorialSum {n : ℕ} {bs : List (List ℕ)}
    (_hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (_hL : LeadingIsLargest bs) :
    n % 100 = lowFactorialSum bs % 100 :=
  member_mod100_eq_lowFactorialSum hS

theorem trailing_mod100_eq_lowFactorialSum {n : ℕ} {bs : List (List ℕ)}
    (_hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (_hL : TrailingIsLargest bs) :
    n % 100 = lowFactorialSum bs % 100 :=
  member_mod100_eq_lowFactorialSum hS

/-- Both edge classes share the last-digit residue determined by blocks of value less than `5`. -/
theorem edge_classes_share_mod10 {n m : ℕ} {bs cs : List (List ℕ)}
    (hS : truncationSum bs = n) (hR : truncationSum cs = m)
    (hsmall : smallFactorialSum bs % 10 = smallFactorialSum cs % 10) :
    n % 10 = m % 10 := by
  have hn := member_mod10_eq_smallFactorialSum hS
  have hm := member_mod10_eq_smallFactorialSum hR
  exact hn.trans (hsmall.trans hm.symm)

/-- Both edge classes share the last-two-digit residue determined by blocks of value less than `10`. -/
theorem edge_classes_share_mod100 {n m : ℕ} {bs cs : List (List ℕ)}
    (hS : truncationSum bs = n) (hR : truncationSum cs = m)
    (hlow : lowFactorialSum bs % 100 = lowFactorialSum cs % 100) :
    n % 100 = m % 100 := by
  have hn := member_mod100_eq_lowFactorialSum hS
  have hm := member_mod100_eq_lowFactorialSum hR
  exact hn.trans (hlow.trans hm.symm)

/-- The shared last-digit residue constrains both edge classes. It does not by
itself bound the leading value or the trailing value. -/
def SharedResidueConstrainsEdges : Prop :=
  (∀ n bs, IsTruncation n bs → truncationSum bs = n → LeadingIsLargest bs →
      n % 10 = smallFactorialSum bs % 10) ∧
    (∀ n bs, IsTruncation n bs → truncationSum bs = n → TrailingIsLargest bs →
      n % 10 = smallFactorialSum bs % 10) ∧
    (∀ n bs, IsTruncation n bs → truncationSum bs = n →
      n % 100 = lowFactorialSum bs % 100)

theorem sharedResidueConstrainsEdges : SharedResidueConstrainsEdges := by
  refine ⟨?_, ?_, ?_⟩
  · intro n bs hT hS hL
    exact leading_last_digit_eq_smallFactorialSum hT hS hL
  · intro n bs hT hS hL
    exact trailing_last_digit_eq_smallFactorialSum_member hT hS hL
  · intro n bs _ hS
    exact member_mod100_eq_lowFactorialSum hS

end A182478
