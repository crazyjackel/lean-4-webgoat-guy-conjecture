import Project.Workspace.LeadingLargest.NonPalindromic
import Project.Workspace.Palindromic.Trailing

/-!
# Assembly of the leading-value bound

`LeadingValueBounded` follows from `LeadingPartBounded` and
`LargeRemainderMiddleBandTight` through the prefix-window implications.
Those two inputs are not proved here. The theorems below take them as
hypotheses, so the bound and the leading-largest finiteness claims stay
conditional until both inputs are available.
-/

namespace A182478

/-- Input required from the leading-part development.

There must exist `B` such that every leading-largest witness whose remainder
is below the trailing place value has leading value at most `B`. The statement
covers every leading-largest witness, including non-palindromic witnesses.
A bound restricted to palindromic witnesses, or to
`NonPalindromicLeadingPartBounded` alone, does not supply this input.
A bound that assumes the remainder reaches the place value does not supply it
either. -/
def LeadingPartBoundInput : Prop :=
  LeadingPartBounded

/-- Input required from the middle-band development.

For every leading-largest witness with leading value at least `8`, a remainder
at least as large as the trailing place value is impossible once the middle-band
hypotheses hold. Those hypotheses include the tail-length bound, the
multiplicity bounds, the remainder interval, and the packed comparison.
The statement must cover every such witness, not only palindromic or
fixed-block-count witnesses. -/
def LargeRemainderMiddleBandTightInput : Prop :=
  LargeRemainderMiddleBandTight

theorem leadingPartBoundInput_iff : LeadingPartBoundInput ↔ LeadingPartBounded :=
  Iff.rfl

theorem largeRemainderMiddleBandTightInput_iff :
    LargeRemainderMiddleBandTightInput ↔ LargeRemainderMiddleBandTight :=
  Iff.rfl

/-- The leading-part input is the small-remainder bound on every leading-largest
witness. -/
theorem leadingPartBoundInput_spec :
    LeadingPartBoundInput ↔
      ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
        IsTruncation n (b :: rest) →
        truncationSum (b :: rest) = n →
        LeadingIsLargest (b :: rest) →
        blockValue b = M →
        remainderSum (b :: rest) M < leadingPlace n M →
          M ≤ B :=
  Iff.rfl

/-- A middle-band proof, or a proof that large remainders cannot change the
leading digits, is enough for the large-remainder side of the assembly. -/
theorem largeRemainderCannotChangeLeadingDigits_of_middleBandInput
    (h : LargeRemainderMiddleBand) : LargeRemainderCannotChangeLeadingDigits :=
  largeRemainderCannotChangeLeadingDigits_of_middleBand h

theorem prefixWindowLargeRemainderBounded_of_middleBandTightInput
    (h : LargeRemainderMiddleBandTightInput) :
    PrefixWindowLargeRemainderBounded :=
  prefixWindowLargeRemainderBounded_of_largeRemainder
    (largeRemainderCannotChangeLeadingDigits_of_middleBandTight h)

theorem prefixWindowBoundsLeadingValue_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    PrefixWindowBoundsLeadingValue :=
  prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound hB
    (prefixWindowLargeRemainderBounded_of_middleBandTightInput hT)

/-- The leading-value bound follows from the two inputs. The assembled bound is
the maximum of the longer-than-block bound and `2`. This does not claim
`LeadingValueBounded` unconditionally. -/
theorem leadingValueBounded_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    LeadingValueBounded :=
  leadingValueBounded_of_prefixWindow
    (prefixWindowBoundsLeadingValue_of_leadingPart_and_middleBandTight hB hT)

theorem leadingLargestFinite_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    LeadingLargestFinite :=
  leadingLargestFinite_of_leadingValueBounded
    (leadingValueBounded_of_leadingPart_and_middleBandTight hB hT)

theorem nonPalindromicLeadingValueBounded_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    NonPalindromicLeadingValueBounded :=
  nonPalindromicLeadingValueBounded_of_leadingValueBounded
    (leadingValueBounded_of_leadingPart_and_middleBandTight hB hT)

theorem nonPalindromicLeadingLargestFinite_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    NonPalindromicLeadingLargestFinite :=
  nonPalindromicLeadingLargestFinite_of_leadingValueBounded_global
    (leadingValueBounded_of_leadingPart_and_middleBandTight hB hT)

theorem palindromicLeadingLargest_finite_of_leadingValueBounded
    (hB : LeadingValueBounded) :
    PalindromicLeadingLargestMembers.Finite :=
  palindromicLeading_finite_of_leading
    (leadingLargestFinite_of_leadingValueBounded hB)

theorem palindromicLeadingValueBounded_of_leadingValueBounded
    (hB : LeadingValueBounded) : PalindromicLeadingValueBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro M hM
  obtain ⟨n, _hn, hslice⟩ := hM
  exact hB M ⟨n, hslice⟩

theorem palindromicLeadingLargest_finite_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    PalindromicLeadingLargestMembers.Finite :=
  palindromicLeadingLargest_finite_of_leadingValueBounded
    (leadingValueBounded_of_leadingPart_and_middleBandTight hB hT)

theorem palindromicLeadingValueBounded_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    PalindromicLeadingValueBounded :=
  palindromicLeadingValueBounded_of_leadingValueBounded
    (leadingValueBounded_of_leadingPart_and_middleBandTight hB hT)

theorem longerLeadingLargestMembers_subset_leading :
    LongerLeadingLargestMembers ⊆ LeadingLargestMembers := by
  intro n hn
  obtain ⟨b, rest, hT, hS, hL, _⟩ := hn
  exact ⟨b :: rest, hT, hS, hL⟩

theorem longerLeadingLargestMembers_finite_of_leadingLargest
    (h : LeadingLargestFinite) : LongerLeadingLargestMembers.Finite :=
  h.subset longerLeadingLargestMembers_subset_leading

theorem longerLeadingLargestMembers_finite_of_leadingValueBounded
    (hB : LeadingValueBounded) : LongerLeadingLargestMembers.Finite :=
  longerLeadingLargestMembers_finite_of_leadingLargest
    (leadingLargestFinite_of_leadingValueBounded hB)

theorem longerLeadingLargestMembers_finite_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput) :
    LongerLeadingLargestMembers.Finite :=
  longerLeadingLargestMembers_finite_of_leadingValueBounded
    (leadingValueBounded_of_leadingPart_and_middleBandTight hB hT)

/-- If the longer leading-largest class is finite, an infinite remaining class
comes from the trailing-largest members outside the leading-largest class, or
from the middle-pivot members outside both edge classes. -/
theorem remainingInfiniteClass_of_longer_finite
    (hfin : LongerLeadingLargestMembers.Finite)
    (h : RemainingInfiniteClass) :
    (TrailingLargestMembers \ LeadingLargestMembers).Infinite ∨
      (MiddlePivotMembers \
        (LeadingLargestMembers ∪ TrailingLargestMembers)).Infinite := by
  rcases h with hL | hrest
  · exact (hL hfin).elim
  · exact hrest

theorem remainingInfiniteClass_of_leadingValueBounded
    (hB : LeadingValueBounded) (h : RemainingInfiniteClass) :
    (TrailingLargestMembers \ LeadingLargestMembers).Infinite ∨
      (MiddlePivotMembers \
        (LeadingLargestMembers ∪ TrailingLargestMembers)).Infinite :=
  remainingInfiniteClass_of_longer_finite
    (longerLeadingLargestMembers_finite_of_leadingValueBounded hB) h

theorem remainingInfiniteClass_of_leadingPart_and_middleBandTight
    (hB : LeadingPartBoundInput) (hT : LargeRemainderMiddleBandTightInput)
    (h : RemainingInfiniteClass) :
    (TrailingLargestMembers \ LeadingLargestMembers).Infinite ∨
      (MiddlePivotMembers \
        (LeadingLargestMembers ∪ TrailingLargestMembers)).Infinite :=
  remainingInfiniteClass_of_leadingValueBounded
    (leadingValueBounded_of_leadingPart_and_middleBandTight hB hT) h

/-- The global leading-value bound is the maximum of the palindromic bound and
the non-palindromic bound. A palindromic bound alone does not give the global
bound. -/
theorem leadingValueBounded_of_palindromic_and_nonPalindromic
    (hP : PalindromicLeadingValueBounded)
    (hN : NonPalindromicLeadingValueBounded) :
    LeadingValueBounded := by
  obtain ⟨B, hB⟩ := hP
  obtain ⟨C, hC⟩ := hN
  refine ⟨max B C, ?_⟩
  intro M hne
  obtain ⟨n, hn⟩ := hne
  have hlead : n ∈ LeadingLargestMembers :=
    mem_leadingLargestMembers_iff.mpr ⟨M, hn⟩
  by_cases hpal : digitReversal n = n
  · exact le_trans (hB M ⟨n, ⟨hlead, hpal⟩, hn⟩) (le_max_left _ _)
  · exact le_trans (hC M ⟨n, ⟨hn, hpal⟩⟩) (le_max_right _ _)

theorem leadingValueBounded_iff_palindromic_and_nonPalindromic :
    LeadingValueBounded ↔
      PalindromicLeadingValueBounded ∧ NonPalindromicLeadingValueBounded := by
  constructor
  · intro hB
    exact ⟨palindromicLeadingValueBounded_of_leadingValueBounded hB,
      nonPalindromicLeadingValueBounded_of_leadingValueBounded hB⟩
  · intro h
    exact leadingValueBounded_of_palindromic_and_nonPalindromic h.1 h.2

theorem ten_pow_digitLength_le_ten_mul_of_pos {M : ℕ} (hM : 1 ≤ M) :
    10 ^ digitLength M ≤ 10 * M := by
  have hne : M ≠ 0 := by omega
  have hpos : 1 ≤ digitLength M := digitLength_pos_of_ne_zero hne
  have hbase : 10 ^ (digitLength M - 1) ≤ M := pow_digitLength_le hne
  have hpow : 10 ^ digitLength M = 10 * 10 ^ (digitLength M - 1) := by
    have hsplit : digitLength M = digitLength M - 1 + 1 :=
      (Nat.sub_add_cancel hpos).symm
    conv_lhs => rw [hsplit, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact Nat.mul_le_mul_left 10 hbase

theorem ten_mul_succ_le_pred_factorial_of_ge_eight {M : ℕ} (hM : 8 ≤ M) :
    10 * (M + 1) ≤ Nat.factorial (M - 1) := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ M _hM ih =>
    have hpred : M + 1 - 1 = M := by omega
    have hfact : Nat.factorial M = M * Nat.factorial (M - 1) := by
      have : M ≠ 0 := by omega
      simpa [Nat.mul_comm] using (Nat.mul_factorial_pred this).symm
    have hstep : 10 * (M + 2) ≤ M * (10 * (M + 1)) := by
      have hprod : M + 2 ≤ M * (M + 1) := by
        have hM2 : 2 ≤ M := by omega
        have hmul : M * 2 ≤ M * (M + 1) := Nat.mul_le_mul_left M (by omega)
        have hsum : M + 2 ≤ M * 2 := by
          have : M + 2 ≤ M + M := by omega
          simpa [Nat.mul_two, Nat.add_comm] using this
        exact le_trans hsum hmul
      calc
        10 * (M + 2) ≤ 10 * (M * (M + 1)) := Nat.mul_le_mul_left 10 hprod
        _ = M * (10 * (M + 1)) := by ring
    have hmul : M * (10 * (M + 1)) ≤ M * Nat.factorial (M - 1) :=
      Nat.mul_le_mul_left M ih
    rw [hpred]
    exact le_trans hstep (by simpa [hfact] using hmul)

/-- A palindromic leading-largest witness whose tail has the same length as the
leading block has leading value at most `7`. The prefix window and factorial
growth give the bound. The palindromic suffix identifies the trailing digits. -/
theorem palindromic_small_remainder_leading_value_le_seven_of_tail_eq
    {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (htail : digitLength n - digitLength M = digitLength M)
    (_hR : remainderSum (b :: rest) M < leadingPlace n M) :
    M ≤ 7 := by
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hM0 : M ≠ 0 := by
    simpa [hval] using leading_value_ne_zero hT hn
  have hM1 : 1 ≤ M := by omega
  have hseq : n ∈ PalindromicMembers := ⟨⟨b :: rest, hT, hS⟩, hpal⟩
  have _hsuf := suffix_value_eq_digitReversal_of_palindromic_leading hseq hT hval
  by_cases hsmall : M ≤ 7
  · exact hsmall
  · have hM8 : 8 ≤ M := by omega
    have hfac : Nat.factorial M ≤ n := factorial_le_of_leading_value hS hval
    have hwindow := prefix_window hT hn hval
    have hplace : leadingPlace n M = 10 ^ digitLength M := by
      simp [leadingPlace, htail]
    have hnlt : n < (M + 1) * 10 ^ digitLength M := by
      have := hwindow.2.2
      simpa [leadingPlace, htail] using this
    have hpow : 10 ^ digitLength M ≤ 10 * M := ten_pow_digitLength_le_ten_mul_of_pos hM1
    have hpred : 10 * (M + 1) ≤ Nat.factorial (M - 1) :=
      ten_mul_succ_le_pred_factorial_of_ge_eight hM8
    have hfact : Nat.factorial M = M * Nat.factorial (M - 1) := by
      simpa [Nat.mul_comm] using (Nat.mul_factorial_pred hM0).symm
    have hle : (M + 1) * 10 ^ digitLength M ≤ Nat.factorial M := by
      calc
        (M + 1) * 10 ^ digitLength M ≤ (M + 1) * (10 * M) :=
          Nat.mul_le_mul_left _ hpow
        _ = M * (10 * (M + 1)) := by ring
        _ ≤ M * Nat.factorial (M - 1) := Nat.mul_le_mul_left _ hpred
        _ = Nat.factorial M := by rw [hfact]
    have hlt : n < Nat.factorial M := lt_of_lt_of_le hnlt hle
    exact (Nat.not_le_of_gt hlt hfac).elim

/-- When the tail has the same length as the leading block and `M!` is divisible
by that place value, the palindromic suffix forces the remainder to equal
`digitReversal M`. -/
theorem palindromic_small_remainder_eq_digitReversal_of_tail_eq
    {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hval : blockValue b = M)
    (htail : digitLength n - digitLength M = digitLength M)
    (hR : remainderSum (b :: rest) M < leadingPlace n M)
    (hdvd : 10 ^ digitLength M ∣ Nat.factorial M) :
    remainderSum (b :: rest) M = digitReversal M := by
  have hseq : n ∈ PalindromicMembers := ⟨⟨b :: rest, hT, hS⟩, hpal⟩
  have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading hseq hT hval
  let m := maxBlockCount (b :: rest) M
  let P := leadingPlace n M
  have hplace : P = 10 ^ digitLength M := by
    simp [P, leadingPlace, htail]
  have hsplit : n = m * Nat.factorial M + remainderSum (b :: rest) M := by
    simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) M
  have hmodFac : (m * Nat.factorial M) % P = 0 := by
    have hdvd' : P ∣ m * Nat.factorial M := by
      rw [hplace]
      exact Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)
    exact Nat.mod_eq_zero_of_dvd hdvd'
  have hRlt : remainderSum (b :: rest) M < P := by
    simpa [P] using hR
  have hmod : n % P = remainderSum (b :: rest) M := by
    rw [hsplit, Nat.add_mod, hmodFac, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hRlt]
  have hmodSuf : n % P = digitReversal M := by
    simpa [P, hplace] using hsuf
  exact hmod.symm.trans hmodSuf

theorem palindromic_small_remainder_last_digit
    {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hval : blockValue b = M) :
    ∀ hMne : decimalDigits M ≠ [],
      n % 10 = (decimalDigits M).head hMne := by
  intro hMne
  have hseq : n ∈ PalindromicMembers := ⟨⟨b :: rest, hT, hS⟩, hpal⟩
  exact palindromic_last_digit_eq_first_digit_of_leading hseq hT hval hMne

/-- The palindromic half of the small-remainder bound. -/
def PalindromicLeadingPartBounded : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    digitReversal n = n →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    remainderSum (b :: rest) M < leadingPlace n M →
      M ≤ B

/-- Palindromic small-remainder witnesses whose tail length is neither zero nor
the leading-block length. The equal-length case has leading value at most `2`,
and the equal-tail case has leading value at most `7`. -/
def PalindromicLeadingPartOtherTailBounded : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    digitReversal n = n →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    remainderSum (b :: rest) M < leadingPlace n M →
    digitLength n - digitLength M ≠ digitLength M →
    digitLength M < digitLength n →
      M ≤ B

theorem palindromicLeadingPartBounded_of_leadingPartBounded
    (hB : LeadingPartBounded) : PalindromicLeadingPartBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro n M b rest _hpal hT hS hL hval hR
  exact hB n M b rest hT hS hL hval hR

/-- The small-remainder bound is the maximum of the palindromic bound and the
non-palindromic bound. -/
theorem leadingPartBounded_of_palindromic_and_nonPalindromic
    (hP : PalindromicLeadingPartBounded)
    (hN : NonPalindromicLeadingPartBounded) :
    LeadingPartBounded := by
  obtain ⟨B, hB⟩ := hP
  obtain ⟨C, hC⟩ := hN
  refine ⟨max B C, ?_⟩
  intro n M b rest hT hS hL hval hR
  by_cases hpal : digitReversal n = n
  · exact le_trans (hB n M b rest hpal hT hS hL hval hR) (le_max_left _ _)
  · exact le_trans (hC n M b rest hpal hT hS hL hval hR) (le_max_right _ _)

theorem palindromicLeadingPartBounded_of_other_tail
    (hB : PalindromicLeadingPartOtherTailBounded) :
    PalindromicLeadingPartBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨max 7 B, ?_⟩
  intro n M b rest hpal hT hS hL hval hR
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  have hle : digitLength M ≤ digitLength n := digitLength_leading_le hT hn hval
  by_cases htail : digitLength n - digitLength M = digitLength M
  · exact le_trans
      (palindromic_small_remainder_leading_value_le_seven_of_tail_eq
        hpal hT hS hL hval htail hR)
      (le_max_left _ _)
  · by_cases hlt : digitLength M < digitLength n
    · exact le_trans
        (hB n M b rest hpal hT hS hL hval hR htail hlt)
        (le_max_right _ _)
    · have heq : digitLength n = digitLength M := le_antisymm (le_of_not_gt hlt) hle
      exact le_trans
        (leading_value_le_two_of_single_block hT hS hn hval heq)
        (le_trans (by decide : 2 ≤ 7) (le_max_left _ _))

end A182478
