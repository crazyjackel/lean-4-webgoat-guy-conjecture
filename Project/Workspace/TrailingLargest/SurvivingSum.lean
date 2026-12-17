import Project.Workspace.TrailingLargest.NonPalindromic
import Project.Workspace.Edge.Link
import Project.Workspace.SingleBlock.Basic
import Project.Workspace.Common.Reversal
import Project.Workspace.Common.Modular
import Project.Workspace.Common.Examples

/-!
# Trailing surviving-sum cases

For a trailing-largest witness with trailing value at least `5`, the surviving
factorial sum determines the trailing value. The claim that every such sum stays
below the modulus is false: the witness `145` has surviving sum `25` at modulus
`10`. Trailing values at most `9` are already bounded, so the remaining bounds
are the below-modulus sums for trailing values at least `10`, and the large-sum
case for those same values.
-/

namespace A182478

theorem digitLength_five : digitLength 5 = 1 := by
  decide

theorem isTruncation_145 : IsTruncation 145 [[1], [4], [5]] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro b hb
    simp at hb
    rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · decide

theorem truncationSum_145 : truncationSum [[1], [4], [5]] = 145 := by
  decide

theorem blockValue_digit_five : blockValue [5] = 5 := by
  decide

theorem survivingFactorialSum_145 :
    survivingFactorialSum [[1], [4], [5]] 1 = 25 := by
  decide

theorem mem_trailingLargestWithValue_145 :
    145 ∈ TrailingLargestWithValue 5 :=
  ⟨[[1], [4]], [5], isTruncation_145, truncationSum_145, trailing_largest_145,
    blockValue_digit_five⟩

theorem trailingSurvivingSum_large_145 :
    10 ^ digitLength 5 ≤
      survivingFactorialSum ([[1], [4]] ++ [[5]]) (digitLength 5) := by
  rw [digitLength_five]
  decide

theorem not_trailingSurvivingSumBelowModulus :
    ¬ TrailingSurvivingSumBelowModulus := by
  intro h
  have hlt :=
    h 145 5 [[1], [4]] [5] (by decide) isTruncation_145 truncationSum_145
      trailing_largest_145 blockValue_digit_five
  have hlarge := trailingSurvivingSum_large_145
  exact (Nat.not_lt_of_ge hlarge) hlt

theorem digitReversal_145 : digitReversal 145 = 541 := by
  decide

theorem digitReversal_145_ne : digitReversal 145 ≠ 145 := by
  rw [digitReversal_145]
  decide

theorem not_nonPalindromicTrailingSurvivingSumBelowModulus :
    ¬ NonPalindromicTrailingSurvivingSumBelowModulus := by
  intro h
  have hlt :=
    h 145 5 [[1], [4]] [5] digitReversal_145_ne (by decide) isTruncation_145
      truncationSum_145 trailing_largest_145 blockValue_digit_five
  have hlarge := trailingSurvivingSum_large_145
  exact (Nat.not_lt_of_ge hlarge) hlt

/-- Below-modulus surviving sums are bounded on trailing-largest witnesses with
trailing value at least `10`. -/
def TrailingSurvivingSumBelowModulusBoundedFromTen : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    10 ≤ T →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    survivingFactorialSum (init ++ [b]) (digitLength T) <
      10 ^ digitLength T →
      survivingFactorialSum (init ++ [b]) (digitLength T) ≤ B

/-- Trailing values are bounded when the trailing value is at least `10` and the
surviving sum is at least the modulus. -/
def TrailingSurvivingSumLargeFromTen : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    10 ≤ T →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    10 ^ digitLength T ≤
      survivingFactorialSum (init ++ [b]) (digitLength T) →
      T ≤ B

/-- Below-modulus surviving sums are bounded on non-palindromic trailing-largest
witnesses with trailing value at least `10`. -/
def NonPalindromicTrailingSurvivingSumBelowModulusBoundedFromTen : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    digitReversal n ≠ n →
    10 ≤ T →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    survivingFactorialSum (init ++ [b]) (digitLength T) <
      10 ^ digitLength T →
      survivingFactorialSum (init ++ [b]) (digitLength T) ≤ B

/-- Non-palindromic trailing values are bounded when the trailing value is at
least `10` and the surviving sum is at least the modulus. -/
def NonPalindromicTrailingSurvivingSumLargeFromTen : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    digitReversal n ≠ n →
    10 ≤ T →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    10 ^ digitLength T ≤
      survivingFactorialSum (init ++ [b]) (digitLength T) →
      T ≤ B

theorem trailing_value_le_nine_of_le_nine {T : ℕ} (hT : T ≤ 9) : T ≤ 9 :=
  hT

theorem trailingValueBounded_of_belowModulus_and_large_from_ten
    (hBound : TrailingSurvivingSumBelowModulusBoundedFromTen)
    (hLarge : TrailingSurvivingSumLargeFromTen) :
    TrailingValueBounded := by
  obtain ⟨B1, hB1⟩ := hBound
  obtain ⟨B2, hB2⟩ := hLarge
  refine ⟨max 9 (max B1 B2), ?_⟩
  intro T hne
  obtain ⟨n, hn⟩ := hne
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn
  by_cases hsmall : T ≤ 9
  · exact le_trans (trailing_value_le_nine_of_le_nine hsmall) (le_max_left _ _)
  · have hge10 : 10 ≤ T := by omega
    have hge5 : 5 ≤ T := by omega
    by_cases hlt :
        survivingFactorialSum (init ++ [b]) (digitLength T) <
          10 ^ digitLength T
    · have hle := hB1 n T init b hge10 hT hS hL hval hlt
      have := trailing_value_le_of_surviving_bounded hT hS hval hge5 hlt hle
      exact le_trans this (le_trans (le_max_left B1 B2) (le_max_right 9 _))
    · have hgeSum :
          10 ^ digitLength T ≤
            survivingFactorialSum (init ++ [b]) (digitLength T) :=
        Nat.le_of_not_gt hlt
      have := hB2 n T init b hge10 hT hS hL hval hgeSum
      exact le_trans this (le_trans (le_max_right B1 B2) (le_max_right 9 _))

theorem trailingLargestFinite_of_belowModulus_and_large_from_ten
    (hBound : TrailingSurvivingSumBelowModulusBoundedFromTen)
    (hLarge : TrailingSurvivingSumLargeFromTen) :
    TrailingLargestFinite :=
  trailingLargestFinite_of_trailingValueBounded
    (trailingValueBounded_of_belowModulus_and_large_from_ten hBound hLarge)

theorem trailingModularBound_of_belowModulus_and_large_from_ten
    (hBound : TrailingSurvivingSumBelowModulusBoundedFromTen)
    (hLarge : TrailingSurvivingSumLargeFromTen) :
    TrailingModularBound := by
  obtain ⟨B, hB⟩ :=
    trailingValueBounded_of_belowModulus_and_large_from_ten hBound hLarge
  refine ⟨B, ?_⟩
  intro n T init b hT hS hL hval _ _ _
  exact hB T ⟨n, init, b, hT, hS, hL, hval⟩

theorem nonPalindromicTrailingValueBounded_of_belowModulus_and_large_from_ten
    (hBound : NonPalindromicTrailingSurvivingSumBelowModulusBoundedFromTen)
    (hLarge : NonPalindromicTrailingSurvivingSumLargeFromTen) :
    NonPalindromicTrailingValueBounded := by
  obtain ⟨B1, hB1⟩ := hBound
  obtain ⟨B2, hB2⟩ := hLarge
  refine ⟨max 9 (max B1 B2), ?_⟩
  intro T hne
  obtain ⟨n, hn⟩ := hne
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn.1
  by_cases hsmall : T ≤ 9
  · exact le_trans (trailing_value_le_nine_of_le_nine hsmall) (le_max_left _ _)
  · have hge10 : 10 ≤ T := by omega
    have hge5 : 5 ≤ T := by omega
    by_cases hlt :
        survivingFactorialSum (init ++ [b]) (digitLength T) <
          10 ^ digitLength T
    · have hle := hB1 n T init b hn.2 hge10 hT hS hL hval hlt
      have := trailing_value_le_of_surviving_bounded hT hS hval hge5 hlt hle
      exact le_trans this (le_trans (le_max_left B1 B2) (le_max_right 9 _))
    · have hgeSum :
          10 ^ digitLength T ≤
            survivingFactorialSum (init ++ [b]) (digitLength T) :=
        Nat.le_of_not_gt hlt
      have := hB2 n T init b hn.2 hge10 hT hS hL hval hgeSum
      exact le_trans this (le_trans (le_max_right B1 B2) (le_max_right 9 _))

theorem nonPalindromicTrailingLargestFinite_of_belowModulus_and_large_from_ten
    (hBound : NonPalindromicTrailingSurvivingSumBelowModulusBoundedFromTen)
    (hLarge : NonPalindromicTrailingSurvivingSumLargeFromTen) :
    NonPalindromicTrailingLargestFinite :=
  nonPalindromicTrailingLargestFinite_of_trailingValueBounded
    (nonPalindromicTrailingValueBounded_of_belowModulus_and_large_from_ten
      hBound hLarge)

theorem nonPalindromicTrailingModularBound_of_belowModulus_and_large_from_ten
    (hBound : NonPalindromicTrailingSurvivingSumBelowModulusBoundedFromTen)
    (hLarge : NonPalindromicTrailingSurvivingSumLargeFromTen) :
    NonPalindromicTrailingModularBound := by
  obtain ⟨B, hB⟩ :=
    nonPalindromicTrailingValueBounded_of_belowModulus_and_large_from_ten
      hBound hLarge
  refine ⟨B, ?_⟩
  intro n T init b hnp hT hS hL hval _ _ _
  exact hB T ⟨n, ⟨init, b, hT, hS, hL, hval⟩, hnp⟩

theorem trailingSurvivingSumBelowModulusBoundedFromTen_of_bounded
    (hB : TrailingSurvivingSumBounded) :
    TrailingSurvivingSumBelowModulusBoundedFromTen := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro n T init b hge10 hT hS hL hval hlt
  exact hB n T init b (by omega) hT hS hL hval hlt

theorem trailingSurvivingSumLargeFromTen_of_large
    (hB : TrailingSurvivingSumLarge) :
    TrailingSurvivingSumLargeFromTen := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro n T init b hge10 hT hS hL hval hlarge
  exact hB n T init b (by omega) hT hS hL hval hlarge

theorem mem_le_list_sum {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil =>
    simp at h
  | cons x xs ih =>
    simp at h
    rcases h with rfl | h
    · exact Nat.le_add_right _ _
    · exact le_trans (ih h) (Nat.le_add_left _ _)

theorem length_le_sum_of_one_le {l : List ℕ} (h : ∀ a ∈ l, 1 ≤ a) :
    l.length ≤ l.sum := by
  induction l with
  | nil =>
    simp
  | cons x xs ih =>
    have hx : 1 ≤ x := h x (by simp)
    have hxs : ∀ a ∈ xs, 1 ≤ a := fun a ha => h a (by simp [ha])
    have := ih hxs
    simp
    omega

theorem factorial_pos_nat (k : ℕ) : 1 ≤ Nat.factorial k :=
  Nat.succ_le_of_lt (Nat.factorial_pos k)

/-- The trailing block does not contribute to the surviving sum when the
trailing value is at least `5`. -/
theorem trailing_block_not_surviving_of_five_le {T : ℕ} {b : List ℕ}
    (hge : 5 ≤ T) (hval : blockValue b = T) :
    10 ^ digitLength T ∣ blockFactorial b :=
  trailing_block_dvd_of_five_le hge hval

theorem surviving_factorial_le_sum {bs : List (List ℕ)} {m : ℕ} {c : List ℕ}
    (hc : c ∈ bs.filter fun b => decide (¬ 10 ^ m ∣ blockFactorial b)) :
    blockFactorial c ≤ survivingFactorialSum bs m := by
  have hmem : blockFactorial c ∈
      ((bs.filter fun b => decide (¬ 10 ^ m ∣ blockFactorial b)).map
        blockFactorial) :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  simpa [survivingFactorialSum] using mem_le_list_sum hmem

theorem surviving_factorial_lt_modulus_of_below {T : ℕ}
    {init : List (List ℕ)} {b c : List ℕ}
    (_hge : 5 ≤ T)
    (_hlt :
      survivingFactorialSum (init ++ [b]) (digitLength T) <
        10 ^ digitLength T)
    (hc : c ∈ (init ++ [b]).filter fun d =>
      decide (¬ 10 ^ digitLength T ∣ blockFactorial d))
    (hsum :
      survivingFactorialSum (init ++ [b]) (digitLength T) <
        10 ^ digitLength T) :
    blockFactorial c < 10 ^ digitLength T :=
  lt_of_le_of_lt (surviving_factorial_le_sum hc) hsum

theorem surviving_count_le_sum {bs : List (List ℕ)} {m : ℕ} :
    (bs.filter fun b => decide (¬ 10 ^ m ∣ blockFactorial b)).length ≤
      survivingFactorialSum bs m := by
  have hpos :
      ∀ a ∈ ((bs.filter fun b => decide (¬ 10 ^ m ∣ blockFactorial b)).map
        blockFactorial), 1 ≤ a := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    exact factorial_pos_nat (blockValue c)
  have hlen :
      ((bs.filter fun b => decide (¬ 10 ^ m ∣ blockFactorial b)).map
        blockFactorial).length =
        (bs.filter fun b => decide (¬ 10 ^ m ∣ blockFactorial b)).length := by
    simp
  have := length_le_sum_of_one_le hpos
  simpa [survivingFactorialSum, hlen] using this

theorem surviving_count_lt_modulus_of_below {T : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hlt :
      survivingFactorialSum (init ++ [b]) (digitLength T) <
        10 ^ digitLength T) :
    ((init ++ [b]).filter fun c =>
        decide (¬ 10 ^ digitLength T ∣ blockFactorial c)).length <
      10 ^ digitLength T :=
  lt_of_le_of_lt surviving_count_le_sum hlt

theorem surviving_value_le_four_of_digitLength_one {T : ℕ} {c : List ℕ}
    (hlen : digitLength T = 1)
    (hsurv : ¬ 10 ^ digitLength T ∣ blockFactorial c) :
    blockValue c ≤ 4 := by
  have hm : 1 ≤ digitLength T := by omega
  have hlt : blockValue c < 5 * digitLength T :=
    surviving_value_lt_of_not_dvd hm (by simpa [blockFactorial] using hsurv)
  have : blockValue c < 5 := by
    simpa [hlen] using hlt
  omega

theorem surviving_value_ne_four_of_digitLength_one_below {T : ℕ}
    {init : List (List ℕ)} {b c : List ℕ}
    (hlen : digitLength T = 1)
    (hlt :
      survivingFactorialSum (init ++ [b]) (digitLength T) <
        10 ^ digitLength T)
    (hc : c ∈ (init ++ [b]).filter fun d =>
      decide (¬ 10 ^ digitLength T ∣ blockFactorial d)) :
    blockValue c ≠ 4 := by
  intro hval
  have hfac : blockFactorial c = 24 := by
    simp [blockFactorial, hval]
    decide
  have hle := surviving_factorial_le_sum hc
  have hmod : 10 ^ digitLength T = 10 := by
    simp [hlen]
  have : 24 ≤ survivingFactorialSum (init ++ [b]) (digitLength T) := by
    simpa [hfac] using hle
  have : survivingFactorialSum (init ++ [b]) (digitLength T) < 10 := by
    simpa [hmod] using hlt
  omega

theorem survivingFactorialSum_ne_zero_of_below {n T : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hval : blockValue b = T)
    (hge : 5 ≤ T)
    (_hlt :
      survivingFactorialSum (init ++ [b]) (digitLength T) <
        10 ^ digitLength T) :
    survivingFactorialSum (init ++ [b]) (digitLength T) ≠ 0 :=
  survivingFactorialSum_ne_zero_of_five_le hT hS hval hge

end A182478
