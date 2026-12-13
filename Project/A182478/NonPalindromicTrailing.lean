import Project.A182478.Palindromic.Basic
import Project.A182478.TrailingLargest

/-!
# Non-palindromic trailing-largest members of A182478

Trailing-largest members split into the palindromic and non-palindromic classes.
If the palindromic class is finite, trailing-largest finiteness is equivalent to
finiteness of the non-palindromic class. The non-palindromic class is finite
when its trailing block values are bounded.
-/

namespace A182478

/-- Trailing-largest members whose decimal digits are not a palindrome. -/
def NonPalindromicTrailingLargestMembers : Set ℕ :=
  { n | n ∈ TrailingLargestMembers ∧ digitReversal n ≠ n }

/-- Non-palindromic trailing-largest members with a witness of trailing value `T`. -/
def NonPalindromicTrailingLargestWithValue (T : ℕ) : Set ℕ :=
  { n | n ∈ TrailingLargestWithValue T ∧ digitReversal n ≠ n }

/-- The non-palindromic trailing-largest class is finite. -/
def NonPalindromicTrailingLargestFinite : Prop :=
  NonPalindromicTrailingLargestMembers.Finite

/-- Trailing values of non-palindromic trailing-largest witnesses are bounded. -/
def NonPalindromicTrailingValueBounded : Prop :=
  ∃ B : ℕ, ∀ T : ℕ,
    (NonPalindromicTrailingLargestWithValue T).Nonempty → T ≤ B

theorem mem_nonPalindromicTrailingLargestMembers_iff {n : ℕ} :
    n ∈ NonPalindromicTrailingLargestMembers ↔
      (∃ T, n ∈ NonPalindromicTrailingLargestWithValue T) := by
  constructor
  · intro hn
    obtain ⟨T, hT⟩ := mem_trailingLargestMembers_iff.mp hn.1
    exact ⟨T, hT, hn.2⟩
  · rintro ⟨T, hT, hnp⟩
    exact ⟨mem_trailingLargestMembers_iff.mpr ⟨T, hT⟩, hnp⟩

theorem palindromicTrailing_disjoint_nonPalindromic :
    Disjoint PalindromicTrailingLargestMembers
      NonPalindromicTrailingLargestMembers := by
  refine Set.disjoint_left.2 ?_
  intro n hp hn
  exact hn.2 hp.2

theorem trailingLargestMembers_eq_palindromic_union_nonPalindromic :
    TrailingLargestMembers =
      PalindromicTrailingLargestMembers ∪
        NonPalindromicTrailingLargestMembers := by
  ext n
  constructor
  · intro hn
    by_cases hpal : digitReversal n = n
    · exact Or.inl ⟨hn, hpal⟩
    · exact Or.inr ⟨hn, hpal⟩
  · intro hn
    rcases hn with hp | hnp
    · exact hp.1
    · exact hnp.1

theorem palindromicTrailing_finite_of_trailingLargest
    (h : TrailingLargestFinite) :
    PalindromicTrailingLargestMembers.Finite :=
  palindromicTrailing_finite_of_trailing h

theorem nonPalindromicTrailing_finite_of_trailingLargest
    (h : TrailingLargestFinite) :
    NonPalindromicTrailingLargestMembers.Finite :=
  h.subset fun _ hn => hn.1

theorem trailingLargestFinite_of_palindromic_and_nonPalindromic
    (hP : PalindromicTrailingLargestMembers.Finite)
    (hN : NonPalindromicTrailingLargestMembers.Finite) :
    TrailingLargestFinite := by
  have hunion :
      (PalindromicTrailingLargestMembers ∪
        NonPalindromicTrailingLargestMembers).Finite :=
    hP.union hN
  exact hunion.subset fun n hn => by
    have : n ∈ PalindromicTrailingLargestMembers ∪
        NonPalindromicTrailingLargestMembers := by
      simpa [trailingLargestMembers_eq_palindromic_union_nonPalindromic] using hn
    exact this

theorem trailingLargestFinite_iff_palindromic_and_nonPalindromic :
    TrailingLargestFinite ↔
      PalindromicTrailingLargestMembers.Finite ∧
        NonPalindromicTrailingLargestMembers.Finite := by
  constructor
  · intro h
    exact ⟨palindromicTrailing_finite_of_trailingLargest h,
      nonPalindromicTrailing_finite_of_trailingLargest h⟩
  · intro h
    exact trailingLargestFinite_of_palindromic_and_nonPalindromic h.1 h.2

/-- If the palindromic trailing-largest class is finite, the full trailing-largest
class is finite exactly when the non-palindromic class is finite. -/
theorem trailingLargestFinite_iff_nonPalindromic_of_palindromic
    (hP : PalindromicTrailingLargestMembers.Finite) :
    TrailingLargestFinite ↔ NonPalindromicTrailingLargestFinite := by
  constructor
  · intro h
    exact nonPalindromicTrailing_finite_of_trailingLargest h
  · intro hN
    exact trailingLargestFinite_of_palindromic_and_nonPalindromic hP hN

theorem nonPalindromicTrailingLargestWithValue_finite (T : ℕ) :
    (NonPalindromicTrailingLargestWithValue T).Finite :=
  (trailingLargestWithValue_finite T).subset fun _ hn => hn.1

theorem nonPalindromicTrailingLargestFinite_of_trailingValueBounded
    (hB : NonPalindromicTrailingValueBounded) :
    NonPalindromicTrailingLargestFinite := by
  obtain ⟨B, hB⟩ := hB
  let slices : Set ℕ :=
    ⋃ T ∈ (Finset.range (B + 1) : Set ℕ),
      NonPalindromicTrailingLargestWithValue T
  have hsub : NonPalindromicTrailingLargestMembers ⊆ slices := by
    intro n hn
    obtain ⟨T, hT⟩ := mem_nonPalindromicTrailingLargestMembers_iff.mp hn
    have hTB : T ≤ B := hB T ⟨n, hT⟩
    refine Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨?_, hT⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hTB))
  have hfin : slices.Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ =>
      nonPalindromicTrailingLargestWithValue_finite _
  exact hfin.subset hsub

theorem nonPalindromicTrailingValueBounded_of_trailingValueBounded
    (hB : TrailingValueBounded) : NonPalindromicTrailingValueBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro T hne
  obtain ⟨n, hn⟩ := hne
  exact hB T ⟨n, hn.1⟩

theorem nonPalindromicTrailingLargestFinite_of_trailingValueBounded_global
    (hB : TrailingValueBounded) : NonPalindromicTrailingLargestFinite :=
  nonPalindromicTrailingLargestFinite_of_trailingValueBounded
    (nonPalindromicTrailingValueBounded_of_trailingValueBounded hB)

/-- A single-block trailing witness forces the member to be `1` or `2`. -/
theorem eq_one_or_two_of_single_block_trailing {n T : ℕ} {b : List ℕ}
    (hT : IsTruncation n [b])
    (hS : truncationSum [b] = n)
    (hval : blockValue b = T) :
    n = 1 ∨ n = 2 := by
  have hle : T ≤ 2 := trailing_value_le_two_of_single_block hT hS hval
  have hnfac : n = Nat.factorial T := by
    simpa [truncationSum, blockFactorial, hval] using hS.symm
  have hmod : T = n % 10 ^ b.length := by
    simpa [hval] using trailing_value_eq_mod (init := []) hT
  have hlen : b.length = digitLength n := by
    have hflat : b = decimalDigits n := by
      simpa using hT.2.2
    simp [digitLength, hflat]
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hnT : n = T := by
    have : n % 10 ^ digitLength n = n := Nat.mod_eq_of_lt hnlt
    simpa [hlen, this] using hmod.symm
  have hcases : T = 0 ∨ T = 1 ∨ T = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have : n = 1 := by
      simpa [h0] using hnfac
    have : n = 0 := by simpa [h0] using hnT
    omega
  · left
    simpa [h1] using hnT
  · right
    simpa [h2] using hnT

theorem nonPalindromicTrailing_not_singleBlock {n : ℕ}
    (hn : n ∈ NonPalindromicTrailingLargestMembers)
    (hs : n ∈ SingleBlockMembers) : False := by
  have hcases := singleBlock_eq_one_or_two hs
  rcases hcases with h1 | h2
  · exact hn.2 (by simp [h1, digitReversal_one])
  · exact hn.2 (by simp [h2, digitReversal_two])

/-- Non-palindromic trailing-largest members whose witnessing trailing block is
shorter than the whole digit string. -/
def ShorterNonPalindromicTrailingLargestMembers : Set ℕ :=
  { n | digitReversal n ≠ n ∧
      ∃ init b,
        IsTruncation n (init ++ [b]) ∧
        truncationSum (init ++ [b]) = n ∧
        TrailingIsLargest (init ++ [b]) ∧
        b.length < digitLength n }

theorem nonPalindromicTrailing_shorter {n : ℕ}
    (hn : n ∈ NonPalindromicTrailingLargestMembers) :
    n ∈ ShorterNonPalindromicTrailingLargestMembers := by
  obtain ⟨htrail, hnp⟩ := hn
  obtain ⟨T, init, b, hT, hS, hL, hval⟩ :=
    mem_trailingLargestMembers_iff.mp htrail
  by_cases hinit : init = []
  · subst hinit
    have hsingle : IsTruncation n [b] := by simpa using hT
    have hsum : truncationSum [b] = n := by simpa using hS
    have hcases := eq_one_or_two_of_single_block_trailing hsingle hsum hval
    rcases hcases with h1 | h2
    · exact (hnp (by simp [h1, digitReversal_one])).elim
    · exact (hnp (by simp [h2, digitReversal_two])).elim
  · have hflat : init.flatten ++ b = decimalDigits n := by
      simpa using hT.2.2
    have hD : digitLength n = init.flatten.length + b.length := by
      simp [digitLength, ← hflat]
    have hpos : 0 < init.flatten.length := by
      cases init with
      | nil => exact (hinit rfl).elim
      | cons c cs =>
        have hc : c ≠ [] := (hT.2.1 c (by simp)).1
        have : 0 < c.length := List.length_pos_iff.mpr hc
        simp [List.flatten_cons]
        omega
    have hlt : b.length < digitLength n := by omega
    exact ⟨hnp, init, b, hT, hS, hL, hlt⟩

theorem shorterNonPalindromic_subset_trailing :
    ShorterNonPalindromicTrailingLargestMembers ⊆
      NonPalindromicTrailingLargestMembers := by
  intro n hn
  obtain ⟨hnp, init, b, hT, hS, hL, _⟩ := hn
  exact ⟨⟨init ++ [b], hT, hS, hL⟩, hnp⟩

theorem nonPalindromicTrailing_eq_shorter :
    NonPalindromicTrailingLargestMembers =
      ShorterNonPalindromicTrailingLargestMembers := by
  ext n
  constructor
  · exact nonPalindromicTrailing_shorter
  · exact fun hn => shorterNonPalindromic_subset_trailing hn

theorem nonPalindromicTrailingLargestWithValue_le_one_empty {T : ℕ}
    (hTval : T ≤ 1) :
    NonPalindromicTrailingLargestWithValue T = ∅ := by
  ext n
  constructor
  · intro hn
    have hle : n ≤ 1 :=
      trailingLargestWithValue_le_one_subset hTval hn.1
    have hn0 : n ≠ 0 := ne_zero_of_trailingLargestWithValue hn.1
    have hn1 : n = 1 := by omega
    exact hn.2 (by simp [hn1, digitReversal_one])
  · intro h
    exact h.elim

theorem nonPalindromicTrailingLargestWithValue_le_one_finite {T : ℕ}
    (hTval : T ≤ 1) :
    (NonPalindromicTrailingLargestWithValue T).Finite := by
  simp [nonPalindromicTrailingLargestWithValue_le_one_empty hTval]

theorem nonPalindromicTrailing_value_le_one_union_finite :
    (NonPalindromicTrailingLargestWithValue 0 ∪
      NonPalindromicTrailingLargestWithValue 1).Finite :=
  (nonPalindromicTrailingLargestWithValue_le_one_finite (by decide)).union
    (nonPalindromicTrailingLargestWithValue_le_one_finite (by decide))

/-- If the palindromic trailing-largest class is finite, a bound on the
non-palindromic trailing values makes the full trailing-largest class finite. -/
theorem trailingLargestFinite_of_palindromic_and_nonPalindromicBound
    (hP : PalindromicTrailingLargestMembers.Finite)
    (hB : NonPalindromicTrailingValueBounded) :
    TrailingLargestFinite :=
  trailingLargestFinite_of_palindromic_and_nonPalindromic hP
    (nonPalindromicTrailingLargestFinite_of_trailingValueBounded hB)

/-- The modular constraints bound the trailing value of a non-palindromic
trailing-largest witness. -/
def NonPalindromicTrailingModularBound : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    digitReversal n ≠ n →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    blockValue b % 10 = n % 10 →
    (5 ≤ T → T % 10 = smallFactorialSum (init ++ [b]) % 10) →
    (∀ m, m ≤ b.length → 10 ^ m ∣ Nat.factorial T →
      T % 10 ^ m = survivingFactorialSum (init ++ [b]) m % 10 ^ m) →
      T ≤ B

theorem nonPalindromicTrailingModularBound_of_trailingModularBound
    (hB : TrailingModularBound) : NonPalindromicTrailingModularBound := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro n T init b _hnp hT hS hL hval hlast hsmall hsurv
  exact hB n T init b hT hS hL hval hlast hsmall hsurv

theorem nonPalindromicTrailingValueBounded_of_trailingModularBound
    (hB : NonPalindromicTrailingModularBound) :
    NonPalindromicTrailingValueBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro T hne
  obtain ⟨n, hn⟩ := hne
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn.1
  refine hB n T init b hn.2 hT hS hL hval (trailing_last_digit_eq hT) ?_ ?_
  · intro hge
    exact trailing_last_digit_eq_smallFactorialSum hT hS hL hval hge
  · intro m hm hdvd
    exact trailing_mod_eq_surviving hT hS hval hm hdvd

theorem nonPalindromicTrailingLargestFinite_of_trailingModularBound
    (hB : NonPalindromicTrailingModularBound) :
    NonPalindromicTrailingLargestFinite :=
  nonPalindromicTrailingLargestFinite_of_trailingValueBounded
    (nonPalindromicTrailingValueBounded_of_trailingModularBound hB)

/-- For a non-palindromic trailing-largest witness with trailing value at least
`5`, the surviving sum at modulus `10^(digitLength T)` is smaller than that
modulus. -/
def NonPalindromicTrailingSurvivingSumBelowModulus : Prop :=
  ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    digitReversal n ≠ n →
    5 ≤ T →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
      survivingFactorialSum (init ++ [b]) (digitLength T) <
        10 ^ digitLength T

/-- The surviving sum below the modulus is bounded on non-palindromic
trailing-largest witnesses. -/
def NonPalindromicTrailingSurvivingSumBounded : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    digitReversal n ≠ n →
    5 ≤ T →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    survivingFactorialSum (init ++ [b]) (digitLength T) <
      10 ^ digitLength T →
      survivingFactorialSum (init ++ [b]) (digitLength T) ≤ B

/-- Non-palindromic trailing values are bounded when the surviving sum is at
least the modulus. -/
def NonPalindromicTrailingSurvivingSumLarge : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    digitReversal n ≠ n →
    5 ≤ T →
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    10 ^ digitLength T ≤
      survivingFactorialSum (init ++ [b]) (digitLength T) →
      T ≤ B

theorem nonPalindromicTrailingSurvivingSumBelowModulus_of_global
    (h : TrailingSurvivingSumBelowModulus) :
    NonPalindromicTrailingSurvivingSumBelowModulus := by
  intro n T init b _hnp hge hT hS hL hval
  exact h n T init b hge hT hS hL hval

theorem nonPalindromicTrailingSurvivingSumBounded_of_global
    (h : TrailingSurvivingSumBounded) :
    NonPalindromicTrailingSurvivingSumBounded := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, ?_⟩
  intro n T init b _hnp hge hT hS hL hval hlt
  exact hB n T init b hge hT hS hL hval hlt

theorem nonPalindromicTrailingSurvivingSumLarge_of_global
    (h : TrailingSurvivingSumLarge) :
    NonPalindromicTrailingSurvivingSumLarge := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B, ?_⟩
  intro n T init b _hnp hge hT hS hL hval hlarge
  exact hB n T init b hge hT hS hL hval hlarge

theorem nonPalindromicTrailingValueBounded_of_below_and_bounded
    (hBelow : NonPalindromicTrailingSurvivingSumBelowModulus)
    (hBound : NonPalindromicTrailingSurvivingSumBounded) :
    NonPalindromicTrailingValueBounded := by
  obtain ⟨B, hB⟩ := hBound
  refine ⟨max 4 B, ?_⟩
  intro T hne
  obtain ⟨n, hn⟩ := hne
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn.1
  by_cases hsmall : T < 5
  · exact le_trans (by omega : T ≤ 4) (le_max_left _ _)
  · have hge : 5 ≤ T := Nat.le_of_not_gt hsmall
    have hlt := hBelow n T init b hn.2 hge hT hS hL hval
    have hle := hB n T init b hn.2 hge hT hS hL hval hlt
    have := trailing_value_le_of_surviving_bounded hT hS hval hge hlt hle
    exact le_trans this (le_max_right _ _)

theorem nonPalindromicTrailingValueBounded_of_surviving_bounds
    (_hBelow : NonPalindromicTrailingSurvivingSumBelowModulus)
    (hBound : NonPalindromicTrailingSurvivingSumBounded)
    (hLarge : NonPalindromicTrailingSurvivingSumLarge) :
    NonPalindromicTrailingValueBounded := by
  obtain ⟨B1, hB1⟩ := hBound
  obtain ⟨B2, hB2⟩ := hLarge
  refine ⟨max 4 (max B1 B2), ?_⟩
  intro T hne
  obtain ⟨n, hn⟩ := hne
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn.1
  by_cases hsmall : T < 5
  · exact le_trans (by omega : T ≤ 4) (le_max_left _ _)
  · have hge : 5 ≤ T := Nat.le_of_not_gt hsmall
    by_cases hlt :
        survivingFactorialSum (init ++ [b]) (digitLength T) <
          10 ^ digitLength T
    · have hle := hB1 n T init b hn.2 hge hT hS hL hval hlt
      have := trailing_value_le_of_surviving_bounded hT hS hval hge hlt hle
      exact le_trans this (le_trans (le_max_left B1 B2) (le_max_right 4 _))
    · have hgeSum :
          10 ^ digitLength T ≤
            survivingFactorialSum (init ++ [b]) (digitLength T) :=
        Nat.le_of_not_gt hlt
      have := hB2 n T init b hn.2 hge hT hS hL hval hgeSum
      exact le_trans this (le_trans (le_max_right B1 B2) (le_max_right 4 _))

theorem nonPalindromicTrailingLargestFinite_of_below_and_bounded
    (hBelow : NonPalindromicTrailingSurvivingSumBelowModulus)
    (hBound : NonPalindromicTrailingSurvivingSumBounded) :
    NonPalindromicTrailingLargestFinite :=
  nonPalindromicTrailingLargestFinite_of_trailingValueBounded
    (nonPalindromicTrailingValueBounded_of_below_and_bounded hBelow hBound)

theorem nonPalindromicTrailingLargestFinite_of_surviving_bounds
    (hBelow : NonPalindromicTrailingSurvivingSumBelowModulus)
    (hBound : NonPalindromicTrailingSurvivingSumBounded)
    (hLarge : NonPalindromicTrailingSurvivingSumLarge) :
    NonPalindromicTrailingLargestFinite :=
  nonPalindromicTrailingLargestFinite_of_trailingValueBounded
    (nonPalindromicTrailingValueBounded_of_surviving_bounds hBelow hBound hLarge)

theorem nonPalindromicTrailingModularBound_of_below_and_bounded
    (hBelow : NonPalindromicTrailingSurvivingSumBelowModulus)
    (hBound : NonPalindromicTrailingSurvivingSumBounded) :
    NonPalindromicTrailingModularBound := by
  obtain ⟨B, hB⟩ :=
    nonPalindromicTrailingValueBounded_of_below_and_bounded hBelow hBound
  refine ⟨B, ?_⟩
  intro n T init b hnp hT hS hL hval _ _ _
  exact hB T ⟨n, ⟨init, b, hT, hS, hL, hval⟩, hnp⟩

theorem nonPalindromicTrailingModularBound_of_surviving_bounds
    (hBelow : NonPalindromicTrailingSurvivingSumBelowModulus)
    (hBound : NonPalindromicTrailingSurvivingSumBounded)
    (hLarge : NonPalindromicTrailingSurvivingSumLarge) :
    NonPalindromicTrailingModularBound := by
  obtain ⟨B, hB⟩ :=
    nonPalindromicTrailingValueBounded_of_surviving_bounds hBelow hBound hLarge
  refine ⟨B, ?_⟩
  intro n T init b hnp hT hS hL hval _ _ _
  exact hB T ⟨n, ⟨init, b, hT, hS, hL, hval⟩, hnp⟩

end A182478
