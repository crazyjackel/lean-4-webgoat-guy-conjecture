import Project.A182478.PivotClass
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Trailing-largest members of A182478

Each fixed trailing-value slice is finite. Boundedness of the trailing block
value therefore implies `TrailingLargestFinite`. Trailing digits agree with the
number modulo powers of ten, and factorials of large enough values vanish modulo
those powers. The remaining gap is boundedness of the trailing value.
-/

namespace A182478

/-- Members that have a trailing-largest witness whose trailing block value is `T`. -/
def TrailingLargestWithValue (T : ℕ) : Set ℕ :=
  { n | ∃ init b,
      IsTruncation n (init ++ [b]) ∧
      truncationSum (init ++ [b]) = n ∧
      TrailingIsLargest (init ++ [b]) ∧
      blockValue b = T }

theorem trailingIsLargest_iff {init : List (List ℕ)} {b : List ℕ} :
    TrailingIsLargest (init ++ [b]) ↔
      ∀ c ∈ init, blockFactorial c ≤ blockFactorial b := by
  have hrev : (init ++ [b]).reverse = b :: init.reverse := by
    simp
  constructor
  · intro h c hc
    have hc' : c ∈ init.reverse := by simpa using hc
    have h' := h
    unfold TrailingIsLargest at h'
    rw [hrev] at h'
    exact h' c hc'
  · intro h
    unfold TrailingIsLargest
    rw [hrev]
    intro c hc
    have hc' : c ∈ init := by simpa using hc
    exact h c hc'

theorem trailing_largest_factorial_le {init : List (List ℕ)} {b c : List ℕ}
    (hL : TrailingIsLargest (init ++ [b]))
    (hc : c ∈ init ++ [b]) :
    blockFactorial c ≤ blockFactorial b := by
  have hrest := (trailingIsLargest_iff).mp hL
  simp at hc
  rcases hc with hc | rfl
  · exact hrest c hc
  · exact le_rfl

/-- If every block factorial is at most `T!`, the member is at most `D * T!`. -/
theorem trailing_sum_le {n T : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hL : TrailingIsLargest (init ++ [b]))
    (hval : blockValue b = T) :
    n ≤ digitLength n * Nat.factorial T := by
  have hle : ∀ c ∈ init ++ [b], blockFactorial c ≤ Nat.factorial T := by
    intro c hc
    have := trailing_largest_factorial_le hL hc
    simpa [blockFactorial, hval] using this
  have hsum :
      truncationSum (init ++ [b]) ≤ (init ++ [b]).length * Nat.factorial T :=
    sum_map_le_length_mul (init ++ [b]) blockFactorial (Nat.factorial T) hle
  have hk : (init ++ [b]).length ≤ digitLength n := blocks_length_le_digits hT
  have hnle : n ≤ (init ++ [b]).length * Nat.factorial T := by
    simpa [hS] using hsum
  exact le_trans hnle (Nat.mul_le_mul_right _ hk)

theorem ne_zero_of_trailingLargestWithValue {n T : ℕ}
    (hn : n ∈ TrailingLargestWithValue T) : n ≠ 0 := by
  obtain ⟨init, b, hT, _, _, _⟩ := hn
  intro hz
  have hflat : (init ++ [b]).flatten = decimalDigits n := hT.2.2
  have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
  have hnonempty : (init ++ [b]).flatten ≠ [] := by
    intro hnil
    have : init.flatten ++ b = [] := by simpa using hnil
    exact hbne (List.append_eq_nil_iff.mp this).2
  have hdigits : decimalDigits n = [] := by
    subst hz
    simp [decimalDigits, Nat.digits_zero]
  exact hnonempty (hflat.trans hdigits)

theorem digitLength_lt_digitBound_of_trailing_slice {n T : ℕ}
    (hn : n ∈ TrailingLargestWithValue T) :
    digitLength n < digitBound (Nat.factorial T) := by
  have hne : n ≠ 0 := ne_zero_of_trailingLargestWithValue hn
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn
  have hle : n ≤ digitLength n * Nat.factorial T := trailing_sum_le hT hS hL hval
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hne
  by_contra hge
  have hge' : digitBound (Nat.factorial T) ≤ digitLength n := Nat.le_of_not_gt hge
  have hlt : digitLength n * Nat.factorial T < 10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge (Nat.factorial T) _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

/-- A bounded digit length bounds `n`, so each fixed trailing-value slice is finite. -/
theorem trailingLargestWithValue_finite (T : ℕ) :
    (TrailingLargestWithValue T).Finite := by
  refine Set.Finite.subset (Set.finite_le_nat (10 ^ digitBound (Nat.factorial T))) ?_
  intro n hn
  have hDlt : digitLength n < digitBound (Nat.factorial T) :=
    digitLength_lt_digitBound_of_trailing_slice hn
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤ 10 ^ digitBound (Nat.factorial T) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hDlt)
  exact Nat.le_of_lt (lt_of_lt_of_le hnlt hmono)

theorem mem_trailingLargestMembers_iff {n : ℕ} :
    n ∈ TrailingLargestMembers ↔ ∃ T, n ∈ TrailingLargestWithValue T := by
  constructor
  · intro hn
    obtain ⟨bs, hT, hS, hL⟩ := hn
    have hne : bs ≠ [] := hT.1
    refine ⟨blockValue (bs.getLast hne), bs.dropLast, bs.getLast hne, ?_, ?_, ?_, rfl⟩
    · simpa [List.dropLast_append_getLast hne] using hT
    · simpa [List.dropLast_append_getLast hne] using hS
    · simpa [List.dropLast_append_getLast hne] using hL
  · rintro ⟨T, init, b, hT, hS, hL, _⟩
    exact ⟨init ++ [b], hT, hS, hL⟩

/-- The trailing block value is bounded on trailing-largest witnesses. -/
def TrailingValueBounded : Prop :=
  ∃ B : ℕ, ∀ T : ℕ, (TrailingLargestWithValue T).Nonempty → T ≤ B

/-- If the trailing block value is bounded, the trailing-largest class is a finite union of finite slices. -/
theorem trailingLargestFinite_of_trailingValueBounded
    (hB : TrailingValueBounded) : TrailingLargestFinite := by
  obtain ⟨B, hB⟩ := hB
  let slices : Set ℕ :=
    ⋃ T ∈ (Finset.range (B + 1) : Set ℕ), TrailingLargestWithValue T
  have hsub : TrailingLargestMembers ⊆ slices := by
    intro n hn
    obtain ⟨T, hT⟩ := mem_trailingLargestMembers_iff.mp hn
    have hTB : T ≤ B := hB T ⟨n, hT⟩
    refine Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨?_, hT⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hTB))
  have hfin : slices.Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ =>
      trailingLargestWithValue_finite _
  exact hfin.subset hsub

theorem digitLength_le_self_all (n : ℕ) : digitLength n ≤ n := by
  cases n with
  | zero => simp [digitLength, decimalDigits, Nat.digits_zero]
  | succ n => exact digitLength_le_self (Nat.succ_le_succ (Nat.zero_le n))

theorem digitLength_lt_self_of_two_le {n : ℕ} (hn : 2 ≤ n) : digitLength n < n := by
  by_cases hsmall : n < 10
  · have hlen : digitLength n = 1 := by
      have hpos : n ≠ 0 := by omega
      have hge : 1 ≤ digitLength n :=
        Nat.succ_le_of_lt (digitLength_pos_of_ne_zero hpos)
      have hlt : digitLength n ≤ 1 := by
        have : n < 10 ^ 1 := by simpa using hsmall
        have hlen' : (Nat.digits 10 n).length ≤ 1 :=
          (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr this
        simpa [digitLength, decimalDigits, List.length_reverse] using hlen'
      exact le_antisymm hlt hge
    omega
  · have hge : 10 ≤ n := Nat.le_of_not_gt hsmall
    have hlen : digitLength n = digitLength (n / 10) + 1 := by
      have hpos : 0 < n := by omega
      simp [digitLength, decimalDigits, Nat.digits_def' (by decide : 1 < 10) hpos]
    have hle := digitLength_le_self_all (n / 10)
    have hbound : n / 10 + 1 < n := by
      have : n / 10 ≤ n / 10 := le_rfl
      have hmul : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
      have hpos : 1 ≤ n / 10 := Nat.div_pos hge (by decide)
      omega
    rw [hlen]
    exact lt_of_le_of_lt (Nat.add_le_add_right hle 1) hbound

theorem le_one_of_le_digitLength {n : ℕ} (_hn : n ≠ 0) (hle : n ≤ digitLength n) :
    n ≤ 1 := by
  by_contra hgt
  have htwo : 2 ≤ n := by omega
  have := digitLength_lt_self_of_two_le htwo
  exact (Nat.not_lt_of_ge hle) this

theorem blockValue_le_one_of_trailing_le_one {init : List (List ℕ)} {b c : List ℕ}
    (hL : TrailingIsLargest (init ++ [b]))
    (hTval : blockValue b ≤ 1)
    (hc : c ∈ init ++ [b]) :
    blockValue c ≤ 1 := by
  have hfac : blockFactorial c ≤ blockFactorial b := trailing_largest_factorial_le hL hc
  have hb : Nat.factorial (blockValue b) ≤ 1 := by
    have : blockValue b = 0 ∨ blockValue b = 1 := by omega
    rcases this with h | h <;> simp [h]
  have : Nat.factorial (blockValue c) ≤ 1 := le_trans (by simpa [blockFactorial] using hfac) hb
  exact le_one_of_factorial_le_one this

theorem trailing_sum_eq_length_of_value_le_one {n T : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hS : truncationSum (init ++ [b]) = n)
    (hL : TrailingIsLargest (init ++ [b]))
    (hval : blockValue b = T)
    (hTval : T ≤ 1) :
    n = (init ++ [b]).length := by
  have hfac : ∀ c ∈ init ++ [b], blockFactorial c = 1 := by
    intro c hc
    have hle := blockValue_le_one_of_trailing_le_one hL (by simpa [hval] using hTval) hc
    have : blockValue c = 0 ∨ blockValue c = 1 := by omega
    rcases this with h | h <;> simp [blockFactorial, h]
  have hsum : truncationSum (init ++ [b]) = (init ++ [b]).length := by
    have : ((init ++ [b]).map blockFactorial).sum = ((init ++ [b]).map fun _ => 1).sum := by
      congr 1
      apply List.map_congr_left
      intro c hc
      exact hfac c hc
    have hones : ((init ++ [b]).map fun _ => (1 : ℕ)).sum = (init ++ [b]).length := by
      induction init ++ [b] with
      | nil => simp
      | cons _ rest ih =>
        simp [Nat.add_comm]
    simpa [truncationSum, this, hones]
  simpa [hS] using hsum

theorem trailing_value_le_one_le_digitLength {n T : ℕ}
    (hn : n ∈ TrailingLargestWithValue T) (hTval : T ≤ 1) :
    n ≤ digitLength n := by
  obtain ⟨init, b, hTr, hS, hL, hval⟩ := hn
  have heq := trailing_sum_eq_length_of_value_le_one hS hL hval hTval
  have hk : (init ++ [b]).length ≤ digitLength n := blocks_length_le_digits hTr
  simpa [heq] using hk

theorem trailingLargestWithValue_le_one_subset {T : ℕ} (hTval : T ≤ 1) :
    TrailingLargestWithValue T ⊆ { n | n ≤ 1 } := by
  intro n hn
  have hn0 : n ≠ 0 := ne_zero_of_trailingLargestWithValue hn
  have hle := trailing_value_le_one_le_digitLength hn hTval
  exact le_one_of_le_digitLength hn0 hle

theorem trailingLargestWithValue_le_one_finite {T : ℕ} (hTval : T ≤ 1) :
    (TrailingLargestWithValue T).Finite :=
  Set.Finite.subset (Set.finite_le_nat 1) (trailingLargestWithValue_le_one_subset hTval)

theorem trailingLargest_value_le_one_union_finite :
    (TrailingLargestWithValue 0 ∪ TrailingLargestWithValue 1).Finite :=
  (trailingLargestWithValue_le_one_finite (by decide)).union
    (trailingLargestWithValue_le_one_finite (by decide))

/-- If the sequence is infinite and the edge classes are finite, the remainder is infinite. -/
theorem infiniteRemainder : InfiniteRemainder := by
  intro hinf hL hT
  have hunion : (LeadingLargestMembers ∪ TrailingLargestMembers).Finite :=
    hL.union hT
  exact infinite_diff_of_finite hinf hunion

theorem trailingLargestFinite_implies_difference_finite
    (h : TrailingLargestFinite) :
    (TrailingLargestMembers \ LeadingLargestMembers).Finite :=
  h.subset Set.sdiff_subset

theorem trailing_block_suffix {n : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b])) :
    (decimalDigits n).drop ((decimalDigits n).length - b.length) = b := by
  have hflat : init.flatten ++ b = decimalDigits n := by
    simpa using hT.2.2
  have hlen : (decimalDigits n).length - b.length = init.flatten.length := by
    rw [← hflat]
    simp
  rw [hlen, ← hflat]
  simp

theorem trailing_value_eq_mod {n : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b])) :
    blockValue b = n % 10 ^ b.length := by
  have hflat : init.flatten ++ b = decimalDigits n := by
    simpa using hT.2.2
  have hrev : b.reverse = (Nat.digits 10 n).take b.length := by
    have hlenb : b.length ≤ (decimalDigits n).length := by
      have : b.length ≤ (init.flatten ++ b).length := by simp
      simpa [hflat] using this
    have hsuf := trailing_block_suffix hT
    have : b.reverse = (decimalDigits n).reverse.take b.length := by
      rw [← hsuf, List.reverse_drop]
      simp [Nat.sub_sub_self hlenb]
    simpa [decimalDigits] using this
  have hmod : n % 10 ^ b.length = Nat.ofDigits 10 ((Nat.digits 10 n).take b.length) :=
    Nat.self_mod_pow_eq_ofDigits_take b.length n (by decide)
  simp [blockValue, hrev, hmod]

theorem trailing_block_length_ge_digitLength {b : List ℕ}
    (hdigits : ∀ x ∈ b, x < 10) (hv : blockValue b ≠ 0) :
    digitLength (blockValue b) ≤ b.length :=
  block_length_ge_digitLength hdigits hv

theorem trailing_last_digit_eq {n : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b])) :
    blockValue b % 10 = n % 10 := by
  have hval := trailing_value_eq_mod hT
  have hpos : 1 ≤ b.length := List.length_pos_iff.mpr (hT.2.1 b (by simp)).1
  have hdvd : 10 ∣ 10 ^ b.length := by
    have : 10 ^ 1 ∣ 10 ^ b.length :=
      Nat.pow_dvd_pow 10 hpos
    simpa using this
  rw [hval]
  exact Nat.mod_mod_of_dvd n hdvd

theorem trailing_mod_pow_eq {n m : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hm : m ≤ b.length) :
    blockValue b % 10 ^ m = n % 10 ^ m := by
  have hval := trailing_value_eq_mod hT
  have hdvd : 10 ^ m ∣ 10 ^ b.length := Nat.pow_dvd_pow 10 hm
  rw [hval]
  exact Nat.mod_mod_of_dvd n hdvd

theorem ten_dvd_factorial_of_five_le {k : ℕ} (hk : 5 ≤ k) : 10 ∣ Nat.factorial k := by
  have h2 : 2 ∣ Nat.factorial k :=
    Nat.dvd_factorial (by decide) (le_trans (by decide : 2 ≤ 5) hk)
  have h5 : 5 ∣ Nat.factorial k := Nat.dvd_factorial (by decide) hk
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) h2 h5

theorem hundred_dvd_factorial_ten : 100 ∣ Nat.factorial 10 := by
  decide

theorem hundred_dvd_factorial_of_ten_le {k : ℕ} (hk : 10 ≤ k) : 100 ∣ Nat.factorial k :=
  Nat.dvd_trans hundred_dvd_factorial_ten (Nat.factorial_dvd_factorial hk)

theorem factorial_dvd_factorial_of_le {m k : ℕ} (h : m ≤ k) :
    Nat.factorial m ∣ Nat.factorial k :=
  Nat.factorial_dvd_factorial h

theorem ten_pow_dvd_factorial_of_le {r m k : ℕ} (h : m ≤ k)
    (hdvd : 10 ^ r ∣ Nat.factorial m) : 10 ^ r ∣ Nat.factorial k :=
  Nat.dvd_trans hdvd (factorial_dvd_factorial_of_le h)

theorem factorial_zero_mod10 : Nat.factorial 0 % 10 = 1 := by decide
theorem factorial_one_mod10 : Nat.factorial 1 % 10 = 1 := by decide
theorem factorial_two_mod10 : Nat.factorial 2 % 10 = 2 := by decide
theorem factorial_three_mod10 : Nat.factorial 3 % 10 = 6 := by decide
theorem factorial_four_mod10 : Nat.factorial 4 % 10 = 4 := by decide

/-- Sum of the factorials of blocks whose value is less than `5`. -/
def smallFactorialSum (bs : List (List ℕ)) : ℕ :=
  ((bs.filter fun b => decide (blockValue b < 5)).map blockFactorial).sum

theorem sum_mod_eq_small_of_large_dvd (bs : List (List ℕ)) :
    (bs.map blockFactorial).sum % 10 = smallFactorialSum bs % 10 := by
  induction bs with
  | nil => simp [smallFactorialSum]
  | cons b rest ih =>
    by_cases hsmall : blockValue b < 5
    · simp [smallFactorialSum, hsmall]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      simp [smallFactorialSum]
    · have hge : 5 ≤ blockValue b := Nat.le_of_not_gt hsmall
      have hdvd : 10 ∣ blockFactorial b := by
        simpa [blockFactorial] using ten_dvd_factorial_of_five_le hge
      have hzero : blockFactorial b % 10 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [smallFactorialSum, hsmall]
      rw [Nat.add_mod, hzero, ih]
      simp [smallFactorialSum]

theorem member_mod10_eq_smallFactorialSum {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 10 = smallFactorialSum bs % 10 := by
  have hsum := sum_mod_eq_small_of_large_dvd bs
  have : truncationSum bs % 10 = smallFactorialSum bs % 10 := by
    simpa [truncationSum] using hsum
  simpa [hS] using this

theorem trailing_last_digit_eq_smallFactorialSum {n T : ℕ} {init : List (List ℕ)}
    {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (_hL : TrailingIsLargest (init ++ [b]))
    (hval : blockValue b = T)
    (_hge : 5 ≤ T) :
    T % 10 = smallFactorialSum (init ++ [b]) % 10 := by
  have hlast := trailing_last_digit_eq hT
  have hsmall := member_mod10_eq_smallFactorialSum hS
  have := hlast.trans hsmall
  simpa [hval] using this

/-- Sum of the factorials that are not divisible by `10^m`. -/
def survivingFactorialSum (bs : List (List ℕ)) (m : ℕ) : ℕ :=
  ((bs.filter fun b => decide (¬ 10 ^ m ∣ blockFactorial b)).map blockFactorial).sum

theorem sum_mod_eq_surviving (bs : List (List ℕ)) (m : ℕ) :
    (bs.map blockFactorial).sum % 10 ^ m = survivingFactorialSum bs m % 10 ^ m := by
  induction bs with
  | nil => simp [survivingFactorialSum]
  | cons b rest ih =>
    by_cases hsurv : ¬ 10 ^ m ∣ blockFactorial b
    · simp [survivingFactorialSum, hsurv]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      simp [survivingFactorialSum]
    · have hdvd : 10 ^ m ∣ blockFactorial b := not_not.mp hsurv
      have hzero : blockFactorial b % 10 ^ m = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [survivingFactorialSum, hsurv]
      rw [Nat.add_mod, hzero, ih]
      simp [survivingFactorialSum]

theorem trailing_mod_eq_surviving {n T m : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hval : blockValue b = T)
    (hm : m ≤ b.length)
    (_hdvd : 10 ^ m ∣ Nat.factorial T) :
    T % 10 ^ m = survivingFactorialSum (init ++ [b]) m % 10 ^ m := by
  have hmod := trailing_mod_pow_eq hT hm
  have hsum := sum_mod_eq_surviving (init ++ [b]) m
  have hnmod : n % 10 ^ m = survivingFactorialSum (init ++ [b]) m % 10 ^ m := by
    have : truncationSum (init ++ [b]) % 10 ^ m =
        survivingFactorialSum (init ++ [b]) m % 10 ^ m := by
      simpa [truncationSum] using hsum
    simpa [hS] using this
  have := hmod.trans hnmod
  simpa [hval] using this

theorem trailing_mod_eq_surviving_of_lt {n T m : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hval : blockValue b = T)
    (hm : m ≤ b.length)
    (hdvd : 10 ^ m ∣ Nat.factorial T)
    (hlt : survivingFactorialSum (init ++ [b]) m < 10 ^ m) :
    T % 10 ^ m = survivingFactorialSum (init ++ [b]) m := by
  have heq := trailing_mod_eq_surviving hT hS hval hm hdvd
  have hmod : survivingFactorialSum (init ++ [b]) m % 10 ^ m =
      survivingFactorialSum (init ++ [b]) m :=
    Nat.mod_eq_of_lt hlt
  exact heq.trans hmod

/-- The modular constraints bound the trailing value of a trailing-largest witness. -/
def TrailingModularBound : Prop :=
  ∃ B : ℕ, ∀ (n T : ℕ) (init : List (List ℕ)) (b : List ℕ),
    IsTruncation n (init ++ [b]) →
    truncationSum (init ++ [b]) = n →
    TrailingIsLargest (init ++ [b]) →
    blockValue b = T →
    blockValue b % 10 = n % 10 →
    (5 ≤ T → T % 10 = smallFactorialSum (init ++ [b]) % 10) →
    (∀ m, m ≤ b.length → 10 ^ m ∣ Nat.factorial T →
      T % 10 ^ m = survivingFactorialSum (init ++ [b]) m % 10 ^ m) →
      T ≤ B

theorem trailingValueBounded_of_trailingModularBound
    (hB : TrailingModularBound) : TrailingValueBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro T hne
  obtain ⟨n, hn⟩ := hne
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn
  refine hB n T init b hT hS hL hval (trailing_last_digit_eq hT) ?_ ?_
  · intro hge
    exact trailing_last_digit_eq_smallFactorialSum hT hS hL hval hge
  · intro m hm hdvd
    exact trailing_mod_eq_surviving hT hS hval hm hdvd

theorem trailingLargestFinite_of_trailingModularBound
    (hB : TrailingModularBound) : TrailingLargestFinite :=
  trailingLargestFinite_of_trailingValueBounded
    (trailingValueBounded_of_trailingModularBound hB)

end A182478
