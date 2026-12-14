import Project.Workspace.Common.FactorialCompare
import Project.Workspace.Common.Bounds
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice


/-!
# Leading-largest members of A182478

Each fixed leading-value slice is finite. Boundedness of the leading block value
therefore implies `LeadingLargestFinite`. The remainder and weak-dominance
inequalities are proved for leading value at least `2`. The remaining gap is
boundedness of that leading value.
-/

namespace A182478




theorem leading_largest_factorial_le {b : List ℕ} {rest : List (List ℕ)}
    (h : LeadingIsLargest (b :: rest)) :
    ∀ c ∈ b :: rest, blockFactorial c ≤ blockFactorial b := by
  intro c hc
  simp at hc
  rcases hc with rfl | hc
  · exact le_rfl
  · exact h c hc


/-- A leading-largest witness with leading value `M ≥ 2` has every block value at most `M`. -/
theorem blockValue_le_of_leading_largest {b c : List ℕ} {rest : List (List ℕ)}
    (hL : LeadingIsLargest (b :: rest)) (hM : 2 ≤ blockValue b)
    (hc : c ∈ b :: rest) : blockValue c ≤ blockValue b := by
  have hfac : blockFactorial c ≤ blockFactorial b := leading_largest_factorial_le hL c hc
  exact le_of_factorial_le hM (by simpa [blockFactorial] using hfac)

/-- If the leading value is `1`, every other factorial is at most `1`, so every block value is `0` or `1`. -/
theorem blockValue_le_one_of_leading_one {b c : List ℕ} {rest : List (List ℕ)}
    (hL : LeadingIsLargest (b :: rest)) (hM : blockValue b = 1)
    (hc : c ∈ b :: rest) : blockValue c ≤ 1 := by
  have hfac : blockFactorial c ≤ blockFactorial b := leading_largest_factorial_le hL c hc
  have : Nat.factorial (blockValue c) ≤ 1 := by
    simpa [blockFactorial, hM] using hfac
  exact le_one_of_factorial_le_one this

/-- If every block factorial is at most `M!`, the member is at most `D * M!`. -/
theorem leading_sum_le {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    n ≤ digitLength n * Nat.factorial M := by
  have hle : ∀ c ∈ b :: rest, blockFactorial c ≤ Nat.factorial M := by
    intro c hc
    have := leading_largest_factorial_le hL c hc
    simpa [blockFactorial, hval] using this
  have hsum : truncationSum (b :: rest) ≤ (b :: rest).length * Nat.factorial M :=
    sum_map_le_length_mul (b :: rest) blockFactorial (Nat.factorial M) hle
  have hk : (b :: rest).length ≤ digitLength n := blocks_length_le_digits hT
  have hnle : n ≤ (b :: rest).length * Nat.factorial M := by
    simpa [hS] using hsum
  exact le_trans hnle (Nat.mul_le_mul_right _ hk)


/-- Members that have a leading-largest witness whose leading block value is `M`. -/
def LeadingLargestWithValue (M : ℕ) : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsLargest (b :: rest) ∧
      blockValue b = M }

theorem ne_zero_of_leadingLargestWithValue {n M : ℕ}
    (hn : n ∈ LeadingLargestWithValue M) : n ≠ 0 := by
  obtain ⟨b, rest, hT, _, _, _⟩ := hn
  intro hz
  have hflat : (b :: rest).flatten = decimalDigits n := hT.2.2
  have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
  have hnonempty : (b :: rest).flatten ≠ [] := by
    intro hnil
    have : b ++ rest.flatten = [] := by simpa using hnil
    exact hbne (List.append_eq_nil_iff.mp this).1
  have hdigits : decimalDigits n = [] := by
    subst hz
    simp [decimalDigits, Nat.digits_zero]
  exact hnonempty (hflat.trans hdigits)

theorem digitLength_lt_digitBound_of_slice {n M : ℕ}
    (hn : n ∈ LeadingLargestWithValue M) :
    digitLength n < digitBound (Nat.factorial M) := by
  have hne : n ≠ 0 := ne_zero_of_leadingLargestWithValue hn
  obtain ⟨b, rest, hT, hS, hL, hval⟩ := hn
  have hle : n ≤ digitLength n * Nat.factorial M := leading_sum_le hT hS hL hval
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hne
  by_contra hge
  have hge' : digitBound (Nat.factorial M) ≤ digitLength n := Nat.le_of_not_gt hge
  have hlt : digitLength n * Nat.factorial M < 10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge (Nat.factorial M) _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

/-- A bounded digit length bounds `n`, so each fixed leading-value slice is finite. -/
theorem leadingLargestWithValue_finite (M : ℕ) :
    (LeadingLargestWithValue M).Finite := by
  refine Set.Finite.subset (Set.finite_le_nat (10 ^ digitBound (Nat.factorial M))) ?_
  intro n hn
  have hDlt : digitLength n < digitBound (Nat.factorial M) :=
    digitLength_lt_digitBound_of_slice hn
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤ 10 ^ digitBound (Nat.factorial M) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hDlt)
  exact Nat.le_of_lt (lt_of_lt_of_le hnlt hmono)

theorem mem_leadingLargestMembers_iff {n : ℕ} :
    n ∈ LeadingLargestMembers ↔ ∃ M, n ∈ LeadingLargestWithValue M := by
  constructor
  · intro hn
    obtain ⟨bs, hT, hS, hL⟩ := hn
    cases bs with
    | nil => exact (hT.1 rfl).elim
    | cons b rest =>
      exact ⟨blockValue b, b, rest, hT, hS, hL, rfl⟩
  · rintro ⟨M, b, rest, hT, hS, hL, _⟩
    exact ⟨b :: rest, hT, hS, hL⟩

/-- The leading block value is bounded on leading-largest witnesses. -/
def LeadingValueBounded : Prop :=
  ∃ B : ℕ, ∀ M : ℕ, (LeadingLargestWithValue M).Nonempty → M ≤ B

/-- If the leading block value is bounded, the leading-largest class is a finite union of finite slices. -/
theorem leadingLargestFinite_of_leadingValueBounded
    (hB : LeadingValueBounded) : LeadingLargestFinite := by
  obtain ⟨B, hB⟩ := hB
  let slices : Set ℕ :=
    ⋃ M ∈ (Finset.range (B + 1) : Set ℕ), LeadingLargestWithValue M
  have hsub : LeadingLargestMembers ⊆ slices := by
    intro n hn
    obtain ⟨M, hM⟩ := mem_leadingLargestMembers_iff.mp hn
    have hMB : M ≤ B := hB M ⟨n, hM⟩
    refine Set.mem_iUnion.2 ⟨M, Set.mem_iUnion.2 ⟨?_, hM⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hMB))
  have hfin : slices.Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ =>
      leadingLargestWithValue_finite _
  exact hfin.subset hsub

/-- Number of blocks whose value equals `M`. -/
def maxBlockCount (bs : List (List ℕ)) (M : ℕ) : ℕ :=
  (bs.filter fun b => decide (blockValue b = M)).length

/-- Sum of the factorials of the blocks whose value is not `M`. -/
def remainderSum (bs : List (List ℕ)) (M : ℕ) : ℕ :=
  ((bs.filter fun b => decide (blockValue b ≠ M)).map blockFactorial).sum

theorem truncationSum_eq_count_add_remainder (bs : List (List ℕ)) (M : ℕ) :
    truncationSum bs =
      maxBlockCount bs M * Nat.factorial M + remainderSum bs M := by
  induction bs with
  | nil =>
    simp [truncationSum, maxBlockCount, remainderSum]
  | cons b rest ih =>
    by_cases h : blockValue b = M
    · simp [truncationSum, maxBlockCount, remainderSum, blockFactorial, h] at ih ⊢
      rw [ih, Nat.succ_mul]
      omega
    · simp [truncationSum, maxBlockCount, remainderSum, blockFactorial, h] at ih ⊢
      rw [ih]
      omega

theorem length_filter_ne (bs : List (List ℕ)) (M : ℕ) :
    (bs.filter fun b => decide (blockValue b ≠ M)).length =
      bs.length - maxBlockCount bs M := by
  have hsplit :
      bs.length =
        maxBlockCount bs M +
          (bs.filter fun b => decide (blockValue b ≠ M)).length := by
    induction bs with
    | nil => simp [maxBlockCount]
    | cons b rest ih =>
      by_cases h : blockValue b = M
      · simp [maxBlockCount, h]
        simp [maxBlockCount] at ih
        omega
      · simp [maxBlockCount, h]
        simp [maxBlockCount] at ih
        omega
  omega

theorem remainderSum_le {bs : List (List ℕ)} {M : ℕ} (_hM : 1 ≤ M)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M) :
    remainderSum bs M ≤
      (bs.length - maxBlockCount bs M) * Nat.factorial (M - 1) := by
  have hle :
      ∀ b ∈ bs.filter fun b => decide (blockValue b ≠ M),
        blockFactorial b ≤ Nat.factorial (M - 1) := by
    intro b hb
    have hbmem : b ∈ bs := (List.mem_filter.mp hb).1
    have hne : blockValue b ≠ M := of_decide_eq_true (List.mem_filter.mp hb).2
    have hleM : blockValue b ≤ M := hvals b hbmem
    have hpred : blockValue b ≤ M - 1 := Nat.le_pred_of_lt (lt_of_le_of_ne hleM hne)
    exact Nat.factorial_le hpred
  have hsum :=
    sum_map_le_length_mul
      (bs.filter fun b => decide (blockValue b ≠ M))
      blockFactorial (Nat.factorial (M - 1)) hle
  rw [length_filter_ne] at hsum
  simpa [remainderSum] using hsum

/-- Remainder bound: the non-maximal factorials contribute at most `(k - m) * (M - 1)!`. -/
def RemainderBound : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    2 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
      remainderSum (b :: rest) M ≤
        ((b :: rest).length - maxBlockCount (b :: rest) M) *
          Nat.factorial (M - 1)

theorem remainderBound : RemainderBound := by
  intro n M b rest hM _hT _hS hL hval
  refine remainderSum_le (le_trans (by decide : 1 ≤ 2) hM) ?_
  intro c hc
  have := blockValue_le_of_leading_largest hL (by simpa [hval] using hM) hc
  simpa [hval] using this

/-- Weak factorial dominance in natural-number form. -/
def WeakDominance : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    2 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
      maxBlockCount (b :: rest) M ≤ n / Nat.factorial M ∧
        n / Nat.factorial M ≤
          maxBlockCount (b :: rest) M +
            ((b :: rest).length - maxBlockCount (b :: rest) M) / M

theorem weakDominance : WeakDominance := by
  intro n M b rest hM hT hS hL hval
  let bs := b :: rest
  let m := maxBlockCount bs M
  let k := bs.length
  let R := remainderSum bs M
  let F := Nat.factorial M
  have hFpos : 0 < F := Nat.factorial_pos M
  have hsplit : n = m * F + R := by
    simpa [bs, m, R, F, hS] using truncationSum_eq_count_add_remainder bs M
  have hmle : m * F ≤ n := by
    rw [hsplit]
    exact Nat.le_add_right _ _
  have hleft : m ≤ n / F := (Nat.le_div_iff_mul_le hFpos).mpr hmle
  have hR : R ≤ (k - m) * Nat.factorial (M - 1) :=
    remainderBound n M b rest hM hT hS hL hval
  have hdivR : R / F ≤ ((k - m) * Nat.factorial (M - 1)) / F :=
    Nat.div_le_div_right hR
  have hMne : M ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hM)
  have hF : F = M * Nat.factorial (M - 1) := (Nat.mul_factorial_pred hMne).symm
  have hpredpos : 0 < Nat.factorial (M - 1) := Nat.factorial_pos _
  have hquot :
      ((k - m) * Nat.factorial (M - 1)) / F = (k - m) / M := by
    rw [hF]
    exact Nat.mul_div_mul_right (k - m) M hpredpos
  have hRdiv : R / F ≤ (k - m) / M := by
    simpa [hquot] using hdivR
  have hquotn : n / F = m + R / F := by
    have hn' : n = R + F * m := by
      rw [hsplit, Nat.mul_comm m F, Nat.add_comm]
    rw [hn', Nat.add_mul_div_left R m hFpos, Nat.add_comm]
  have hright : n / F ≤ m + (k - m) / M := by
    rw [hquotn]
    exact Nat.add_le_add_left hRdiv m
  exact ⟨hleft, hright⟩

/-- Digit length of a fixed leading-value slice is bounded by the leading factorial. -/
def DigitLengthBound : Prop :=
  ∀ (M n : ℕ), n ∈ LeadingLargestWithValue M →
    digitLength n < digitBound (Nat.factorial M)

theorem digitLengthBound : DigitLengthBound :=
  fun _ _ hn => digitLength_lt_digitBound_of_slice hn

theorem leading_digits_eq_block {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) :
    (decimalDigits n).take b.length = b := by
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  rw [← hflat]
  simp

/-- The leading digits of `n` are the leading block, and `n` is the corresponding multiple plus remainder. -/
def LeadingDigitsMatchMultiple : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
      (decimalDigits n).take b.length = b ∧
        n = maxBlockCount (b :: rest) M * Nat.factorial M +
          remainderSum (b :: rest) M

theorem leadingDigitsMatchMultiple : LeadingDigitsMatchMultiple := by
  intro n M b rest hT hS _hL _hval
  refine ⟨leading_digits_eq_block hT, ?_⟩
  simpa [hS] using truncationSum_eq_count_add_remainder (b :: rest) M

/-- A remainder large enough to move the leading digits cannot be supplied by the smaller factorials,
once the block count is at most the digit length and the digit length is controlled by the leading value.
This implication is the remaining route from the proved bounds to a bound on the leading value. -/
def LargeRemainderImpossible : Prop :=
  LeadingDigitsMatchMultiple → RemainderBound → WeakDominance → DigitLengthBound →
    LeadingValueBounded

/-- The remaining gap for leading-largest finiteness is boundedness of the leading block value. -/
theorem leadingLargestFinite_of_largeRemainderImpossible
    (h : LargeRemainderImpossible) : LeadingLargestFinite :=
  leadingLargestFinite_of_leadingValueBounded
    (h leadingDigitsMatchMultiple remainderBound weakDominance digitLengthBound)

end A182478
