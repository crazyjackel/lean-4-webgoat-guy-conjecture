import Project.Workspace.Edge.Smallest
import Project.Workspace.SmallValue.Basic
import Project.Workspace.Modular.LastDigit
import Project.Workspace.Modular.PrimeFactorial
import Project.Workspace.TrailingLargest.NonPalindromic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ModEq

/-!
# Elementary combination results

Parity of factorials, palindromic small blocks, reduction of small maximal
values to `SmallValueMembers 9`, equal largest-and-smallest edges, and the
trailing-zero bound coming from a smallest block value. The interior-maximum
intermediate claim is named and left unproved.
-/

namespace A182478

/-! ## Factorial parity -/

theorem factorial_mod_two_eq_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    Nat.factorial k % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide) hk)

theorem even_factorial_of_two_le {k : ℕ} (hk : 2 ≤ k) : 2 ∣ Nat.factorial k :=
  Nat.dvd_factorial (by decide) hk

theorem factorial_odd_iff_le_one {k : ℕ} :
    Nat.factorial k % 2 = 1 ↔ k ≤ 1 := by
  constructor
  · intro hodd
    by_contra hgt
    have hk : 2 ≤ k := by omega
    have := factorial_mod_two_eq_zero_of_two_le hk
    omega
  · intro hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> decide

theorem factorial_eq_one_of_le_one {k : ℕ} (hk : k ≤ 1) : Nat.factorial k = 1 := by
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> simp

theorem sum_mod_two_eq_zero_of_forall_even {l : List ℕ}
    (h : ∀ a ∈ l, a % 2 = 0) : l.sum % 2 = 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : a % 2 = 0 := h a (by simp)
    have hrest : ∀ x ∈ rest, x % 2 = 0 := fun x hx => h x (by simp [hx])
    have ih' := ih hrest
    simp only [List.sum_cons]
    omega

theorem truncationSum_mod_two_eq_zero_of_forall_ge_two {bs : List (List ℕ)}
    (h : ∀ b ∈ bs, 2 ≤ blockValue b) :
    truncationSum bs % 2 = 0 := by
  refine sum_mod_two_eq_zero_of_forall_even ?_
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact factorial_mod_two_eq_zero_of_two_le (h b hb)

/-- A witnessing truncation whose block values are all at least `2` has even
factorial sum, so the member is even. -/
theorem even_of_forall_blockValue_ge_two {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) (h : ∀ b ∈ bs, 2 ≤ blockValue b) :
    n % 2 = 0 := by
  simpa [hS] using truncationSum_mod_two_eq_zero_of_forall_ge_two h

theorem last_digit_even_of_even {n : ℕ} (h : n % 2 = 0) : (n % 10) % 2 = 0 := by
  have := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 10)
  simpa [this] using h

theorem even_last_digit_of_forall_blockValue_ge_two {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) (h : ∀ b ∈ bs, 2 ≤ blockValue b) :
    (n % 10) % 2 = 0 :=
  last_digit_even_of_even (even_of_forall_blockValue_ge_two hS h)

theorem odd_last_digit_implies_odd {n : ℕ} (h : (n % 10) % 2 = 1) : n % 2 = 1 := by
  have := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 10)
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  omega

/-! ## Trailing-smallest and leading-smallest parity -/

theorem trailing_smallest_even_of_value_ge_two {n : ℕ} {init : List (List ℕ)}
    {b : List ℕ}
    (hS : truncationSum (init ++ [b]) = n)
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hT : 2 ≤ blockValue b) :
    n % 2 = 0 ∧ (n % 10) % 2 = 0 := by
  have hall : ∀ c ∈ init ++ [b], 2 ≤ blockValue c := by
    intro c hc
    exact le_trans hT (blockValue_ge_of_trailing_smallest hSm hT hc)
  have heven := even_of_forall_blockValue_ge_two hS hall
  exact ⟨heven, last_digit_even_of_even heven⟩

theorem trailing_smallest_value_le_one_of_odd_last_digit {n : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hS : truncationSum (init ++ [b]) = n)
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hodd : (n % 10) % 2 = 1) :
    blockValue b ≤ 1 := by
  by_contra hgt
  have hT : 2 ≤ blockValue b := by omega
  have heven := (trailing_smallest_even_of_value_ge_two hS hSm hT).2
  omega

theorem leading_smallest_even_of_value_ge_two {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hS : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest))
    (hM : 2 ≤ blockValue b) :
    n % 2 = 0 ∧ (n % 10) % 2 = 0 := by
  have hall : ∀ c ∈ b :: rest, 2 ≤ blockValue c := by
    intro c hc
    exact le_trans hM (blockValue_ge_of_leading_smallest hSm hM hc)
  have heven := even_of_forall_blockValue_ge_two hS hall
  exact ⟨heven, last_digit_even_of_even heven⟩

theorem leading_smallest_value_le_one_of_odd_last_digit {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hS : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest))
    (hodd : (n % 10) % 2 = 1) :
    blockValue b ≤ 1 := by
  by_contra hgt
  have hM : 2 ≤ blockValue b := by omega
  have heven := (leading_smallest_even_of_value_ge_two hS hSm hM).2
  omega

theorem mixed_even_of_trailing_value_ge_two {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hS : truncationSum (b :: rest) = n)
    (hSm : TrailingIsSmallest (b :: rest))
    (hne : b :: rest ≠ [])
    (hT : 2 ≤ blockValue ((b :: rest).getLast hne)) :
    n % 2 = 0 ∧ (n % 10) % 2 = 0 := by
  have hsplit : (b :: rest).dropLast ++ [(b :: rest).getLast hne] = b :: rest :=
    List.dropLast_append_getLast hne
  have hS' :
      truncationSum ((b :: rest).dropLast ++ [(b :: rest).getLast hne]) = n := by
    simpa [hsplit] using hS
  have hSm' :
      TrailingIsSmallest
        ((b :: rest).dropLast ++ [(b :: rest).getLast hne]) := by
    simpa [hsplit] using hSm
  exact trailing_smallest_even_of_value_ge_two hS' hSm' hT

theorem mixed_trailing_value_le_one_of_odd_last_digit {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hS : truncationSum (b :: rest) = n)
    (hSm : TrailingIsSmallest (b :: rest))
    (hne : b :: rest ≠ [])
    (hodd : (n % 10) % 2 = 1) :
    blockValue ((b :: rest).getLast hne) ≤ 1 := by
  by_contra hgt
  have hT : 2 ≤ blockValue ((b :: rest).getLast hne) := by omega
  have heven := (mixed_even_of_trailing_value_ge_two hS hSm hne hT).2
  omega

/-! ## Trailing-smallest value `4` and the last digit -/

/-- Number of blocks whose value equals `v`. -/
def valueCount (bs : List (List ℕ)) (v : ℕ) : ℕ :=
  (bs.filter fun b => decide (blockValue b = v)).length

theorem factorial_four_mod_ten : Nat.factorial 4 % 10 = 4 := by
  decide

theorem truncationSum_modEq_four_count {bs : List (List ℕ)}
    (hge : ∀ c ∈ bs, 4 ≤ blockValue c) :
    truncationSum bs ≡ 4 * valueCount bs 4 [MOD 10] := by
  induction bs with
  | nil =>
    simp [truncationSum, valueCount, Nat.ModEq]
  | cons c rest ih =>
    have hrest : ∀ x ∈ rest, 4 ≤ blockValue x := fun x hx => hge x (by simp [hx])
    have ih' := ih hrest
    have hsum : truncationSum (c :: rest) = blockFactorial c + truncationSum rest := by
      simp [truncationSum]
    rw [hsum]
    by_cases h4 : blockValue c = 4
    · have hfac : blockFactorial c ≡ 4 [MOD 10] := by
        change blockFactorial c % 10 = 4 % 10
        simp [blockFactorial, h4, factorial_four_mod_ten]
      have hcount : valueCount (c :: rest) 4 = valueCount rest 4 + 1 := by
        simp [valueCount, h4]
      have hmul : 4 * valueCount (c :: rest) 4 = 4 + 4 * valueCount rest 4 := by
        rw [hcount, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [hmul]
      exact Nat.ModEq.add hfac ih'
    · have hc : 4 ≤ blockValue c := hge c (by simp)
      have h5 : 5 ≤ blockValue c := by omega
      have hfac : blockFactorial c ≡ 0 [MOD 10] := by
        change blockFactorial c % 10 = 0 % 10
        simp [blockFactorial_mod10_eq_zero_of_five_le h5]
      have hcount : valueCount (c :: rest) 4 = valueCount rest 4 := by
        simp [valueCount, h4]
      rw [hcount]
      have := Nat.ModEq.add hfac ih'
      simpa using this

theorem trailing_smallest_last_digit_of_value_four {n : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hS : truncationSum (init ++ [b]) = n)
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hval : blockValue b = 4) :
    n % 10 = (4 * valueCount (init ++ [b]) 4) % 10 := by
  have hall : ∀ c ∈ init ++ [b], 4 ≤ blockValue c := by
    intro c hc
    have := blockValue_ge_of_trailing_smallest hSm (by simp [hval]) hc
    simpa [hval] using this
  have hmod := truncationSum_modEq_four_count hall
  have : truncationSum (init ++ [b]) % 10 =
      (4 * valueCount (init ++ [b]) 4) % 10 := hmod
  simpa [hS] using this

/-! ## Odd members and blocks of value `0` or `1` -/

/-- Number of blocks whose value is `0` or `1`. -/
def zeroOneBlockCount (bs : List (List ℕ)) : ℕ :=
  (bs.filter fun b => decide (blockValue b ≤ 1)).length

theorem sum_mod_two_eq_odd_count (l : List ℕ) :
    l.sum % 2 = (l.filter fun a => decide (a % 2 = 1)).length % 2 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.sum_cons]
    by_cases ha : a % 2 = 1
    · have hfilter :
          ((a :: rest).filter fun x => decide (x % 2 = 1)).length =
            (rest.filter fun x => decide (x % 2 = 1)).length + 1 := by
        simp [ha]
      rw [hfilter]
      omega
    · have ha0 : a % 2 = 0 := by
        have : a % 2 < 2 := Nat.mod_lt a (by decide)
        omega
      have hfilter :
          ((a :: rest).filter fun x => decide (x % 2 = 1)).length =
            (rest.filter fun x => decide (x % 2 = 1)).length := by
        simp [ha]
      rw [hfilter]
      omega

theorem odd_factorial_filter_length (bs : List (List ℕ)) :
    ((bs.map blockFactorial).filter fun a => decide (a % 2 = 1)).length =
      zeroOneBlockCount bs := by
  induction bs with
  | nil => simp [zeroOneBlockCount]
  | cons b rest ih =>
    by_cases hle : blockValue b ≤ 1
    · have hodd : blockFactorial b % 2 = 1 := by
        have : Nat.factorial (blockValue b) = 1 := factorial_eq_one_of_le_one hle
        simp [blockFactorial, this]
      have hcount : zeroOneBlockCount (b :: rest) = zeroOneBlockCount rest + 1 := by
        simp [zeroOneBlockCount, hle]
      simp [hodd, hcount, ih]
    · have hge : 2 ≤ blockValue b := by omega
      have heven : blockFactorial b % 2 = 0 :=
        factorial_mod_two_eq_zero_of_two_le hge
      have hne : blockFactorial b % 2 ≠ 1 := by omega
      have hcount : zeroOneBlockCount (b :: rest) = zeroOneBlockCount rest := by
        simp [zeroOneBlockCount, hle]
      simp [hne, hcount, ih]

theorem truncationSum_mod_two_eq_zeroOneBlockCount (bs : List (List ℕ)) :
    truncationSum bs % 2 = zeroOneBlockCount bs % 2 := by
  have hsum := sum_mod_two_eq_odd_count (bs.map blockFactorial)
  have hlen := odd_factorial_filter_length bs
  simpa [truncationSum, hlen] using hsum

/-- An odd member has an odd number of blocks of value `0` or `1` in every
witnessing truncation. -/
theorem odd_member_zeroOneBlockCount_odd {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) (hodd : n % 2 = 1) :
    zeroOneBlockCount bs % 2 = 1 := by
  have := truncationSum_mod_two_eq_zeroOneBlockCount bs
  omega

theorem odd_last_digit_zeroOneBlockCount_odd {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) (hodd : (n % 10) % 2 = 1) :
    zeroOneBlockCount bs % 2 = 1 :=
  odd_member_zeroOneBlockCount_odd hS (odd_last_digit_implies_odd hodd)

/-! ## Palindromic small blocks -/

theorem palindromic_mod10_ne_zero {n : ℕ} (hn : n ∈ PalindromicMembers) :
    n % 10 ≠ 0 := by
  intro h
  have hmem : n ∈ lastDigitClass PalindromicMembers 0 := ⟨hn, h⟩
  have hempty := palindromic_lastDigitClass_zero_empty
  rw [hempty] at hmem
  exact hmem

/-- Every witnessing truncation of a palindromic member contains a block of
value at most `4`. -/
theorem palindromic_exists_blockValue_le_four {n : ℕ}
    (hn : n ∈ PalindromicMembers) {bs : List (List ℕ)}
    (_hT : IsTruncation n bs) (hS : truncationSum bs = n) :
    ∃ b ∈ bs, blockValue b ≤ 4 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ b ∈ bs, 5 ≤ blockValue b := by
    intro b hb
    have : 4 < blockValue b := hnone b hb
    omega
  have hzero := last_digit_zero_of_forall_blockValue_ge_five hS hall
  exact palindromic_mod10_ne_zero hn hzero

theorem palindromic_leading_smallest_value_le_four {n : ℕ}
    (hn : n ∈ PalindromicMembers) {b : List ℕ} {rest : List (List ℕ)}
    (_hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest)) :
    blockValue b ≤ 4 := by
  by_contra hgt
  have hM : 5 ≤ blockValue b := by omega
  have hM2 : 2 ≤ blockValue b := by omega
  have hall : ∀ c ∈ b :: rest, 5 ≤ blockValue c := by
    intro c hc
    exact le_trans hM (blockValue_ge_of_leading_smallest hSm hM2 hc)
  have hzero := last_digit_zero_of_forall_blockValue_ge_five hS hall
  exact palindromic_mod10_ne_zero hn hzero

theorem palindromic_leading_smallest_trailing_largest_value_le_four {n : ℕ}
    (hn : n ∈ PalindromicMembers) {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest))
    (_hL : TrailingIsLargest (b :: rest)) :
    blockValue b ≤ 4 :=
  palindromic_leading_smallest_value_le_four hn hT hS hSm

theorem palindromic_leading_smallest_even_last_digit {n : ℕ}
    (hn : n ∈ PalindromicMembers) {b : List ℕ} {rest : List (List ℕ)}
    (_hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest))
    (hM : 2 ≤ blockValue b) :
    (n % 10) % 2 = 0 ∧ firstDigit n = n % 10 ∧ firstDigit n % 2 = 0 := by
  have heven := (leading_smallest_even_of_value_ge_two hS hSm hM).2
  have hfirst := palindromic_firstDigit_eq_lastDigit hn
  refine ⟨heven, hfirst, ?_⟩
  simpa [hfirst] using heven

/-! ## Small maximal values lie in `SmallValueMembers 9` -/

theorem blockValue_le_nine_of_leading_largest {b c : List ℕ}
    {rest : List (List ℕ)}
    (hL : LeadingIsLargest (b :: rest))
    (hM : blockValue b ≤ 9)
    (hc : c ∈ b :: rest) :
    blockValue c ≤ 9 := by
  by_cases h0 : blockValue b ≤ 1
  · have hfac : blockFactorial c ≤ blockFactorial b :=
      leading_largest_factorial_le hL c hc
    have hb : Nat.factorial (blockValue b) ≤ 1 := by
      have : blockValue b = 0 ∨ blockValue b = 1 := by omega
      rcases this with h | h <;> simp [h]
    have : Nat.factorial (blockValue c) ≤ 1 :=
      le_trans (by simpa [blockFactorial] using hfac) hb
    have := le_one_of_factorial_le_one this
    omega
  · have h2 : 2 ≤ blockValue b := by omega
    have := blockValue_le_of_leading_largest hL h2 hc
    omega

theorem leading_largest_value_le_nine_mem_smallValue {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hM : blockValue b ≤ 9) :
    n ∈ SmallValueMembers 9 :=
  ⟨b :: rest, hT, hS, fun _c hc => blockValue_le_nine_of_leading_largest hL hM hc⟩

theorem mixed_leading_value_le_nine_mem_smallValue {n M : ℕ}
    (hM : M ≤ 9) (hn : n ∈ LeadingLargestTrailingSmallestWithValue M) :
    n ∈ SmallValueMembers 9 := by
  obtain ⟨b, rest, hT, hS, hL, _hSm, hval⟩ := hn
  exact leading_largest_value_le_nine_mem_smallValue hT hS hL (by simpa [hval] using hM)

/-- Mixed members with a leading-largest trailing-smallest witness of leading
value at most `9`. -/
def MixedLeadingValueAtMostNine : Set ℕ :=
  { n | ∃ M, M ≤ 9 ∧ n ∈ LeadingLargestTrailingSmallestWithValue M }

theorem mixedLeadingValueAtMostNine_subset_smallValue :
    MixedLeadingValueAtMostNine ⊆ SmallValueMembers 9 := by
  intro n hn
  obtain ⟨M, hM, hmem⟩ := hn
  exact mixed_leading_value_le_nine_mem_smallValue hM hmem

theorem mixedLeadingValueAtMostNine_finite : MixedLeadingValueAtMostNine.Finite :=
  smallValueMembers_nine_finite.subset mixedLeadingValueAtMostNine_subset_smallValue

theorem mixed_leading_value_ge_ten_of_not_smallValue {n M : ℕ}
    (hn : n ∈ LeadingLargestTrailingSmallestWithValue M)
    (hout : n ∉ SmallValueMembers 9) :
    10 ≤ M := by
  by_contra hlt
  have hM : M ≤ 9 := by omega
  exact hout (mixed_leading_value_le_nine_mem_smallValue hM hn)

theorem blockValue_le_nine_of_trailing_largest {init : List (List ℕ)}
    {b c : List ℕ}
    (hL : TrailingIsLargest (init ++ [b]))
    (hT : blockValue b ≤ 9)
    (hc : c ∈ init ++ [b]) :
    blockValue c ≤ 9 := by
  by_cases h1 : blockValue b ≤ 1
  · have := blockValue_le_one_of_trailing_le_one hL h1 hc
    omega
  · have h2 : 2 ≤ blockValue b := by omega
    have := blockValue_le_trailing_of_two_le hL rfl h2 hc
    omega

theorem trailing_largest_value_le_nine_mem_smallValue {n : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hL : TrailingIsLargest (init ++ [b]))
    (hval : blockValue b ≤ 9) :
    n ∈ SmallValueMembers 9 :=
  ⟨init ++ [b], hT, hS, fun _c hc => blockValue_le_nine_of_trailing_largest hL hval hc⟩

/-- Trailing-largest members with a witness of trailing value at most `9`. -/
def TrailingLargestValueAtMostNine : Set ℕ :=
  { n | ∃ init b,
      IsTruncation n (init ++ [b]) ∧
      truncationSum (init ++ [b]) = n ∧
      TrailingIsLargest (init ++ [b]) ∧
      blockValue b ≤ 9 }

theorem trailingLargestValueAtMostNine_subset_smallValue :
    TrailingLargestValueAtMostNine ⊆ SmallValueMembers 9 := by
  intro n hn
  obtain ⟨init, b, hT, hS, hL, hval⟩ := hn
  exact trailing_largest_value_le_nine_mem_smallValue hT hS hL hval

theorem trailingLargestValueAtMostNine_finite :
    TrailingLargestValueAtMostNine.Finite :=
  smallValueMembers_nine_finite.subset trailingLargestValueAtMostNine_subset_smallValue

theorem trailing_largest_value_ge_ten_of_not_smallValue {n : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hL : TrailingIsLargest (init ++ [b]))
    (hout : n ∉ SmallValueMembers 9) :
    10 ≤ blockValue b := by
  by_contra hlt
  have hval : blockValue b ≤ 9 := by omega
  exact hout (trailing_largest_value_le_nine_mem_smallValue hT hS hL hval)

theorem blockValue_le_of_factorial_le_max {c : List ℕ} {M : ℕ}
    (hfac : blockFactorial c ≤ Nat.factorial M) (hM : M ≤ 9) :
    blockValue c ≤ 9 := by
  by_cases h1 : M ≤ 1
  · have hb : Nat.factorial M ≤ 1 := by
      have : M = 0 ∨ M = 1 := by omega
      rcases this with h | h <;> simp [h]
    have : Nat.factorial (blockValue c) ≤ 1 :=
      le_trans (by simpa [blockFactorial] using hfac) hb
    have := le_one_of_factorial_le_one this
    omega
  · have h2 : 2 ≤ M := by omega
    have := le_of_factorial_le h2 (by simpa [blockFactorial] using hfac)
    omega

theorem middle_pivot_max_value_le_nine_mem_smallValue {n : ℕ}
    {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (_hP : HasMiddlePivot bs)
    (i : Fin bs.length)
    (hmax : ∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i])
    (hM : blockValue bs[i] ≤ 9) :
    n ∈ SmallValueMembers 9 := by
  refine ⟨bs, hT, hS, ?_⟩
  intro c hc
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hc
  have hfac : blockFactorial c ≤ Nat.factorial (blockValue bs[i]) := by
    have hget : bs[j] = c := by
      simpa using hj
    have := hmax j
    simpa [hget, blockFactorial] using this
  exact blockValue_le_of_factorial_le_max hfac hM

/-- Middle-pivot members whose maximal block value is at most `9`. -/
def MiddlePivotMaxValueAtMostNine : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ HasMiddlePivot bs ∧
      ∃ i : Fin bs.length,
        (∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i]) ∧
          blockValue bs[i] ≤ 9 }

theorem middlePivotMaxValueAtMostNine_subset_smallValue :
    MiddlePivotMaxValueAtMostNine ⊆ SmallValueMembers 9 := by
  intro n hn
  obtain ⟨bs, hT, hS, hP, i, hmax, hM⟩ := hn
  exact middle_pivot_max_value_le_nine_mem_smallValue hT hS hP i hmax hM

theorem middlePivotMaxValueAtMostNine_finite :
    MiddlePivotMaxValueAtMostNine.Finite :=
  smallValueMembers_nine_finite.subset middlePivotMaxValueAtMostNine_subset_smallValue

/-! ## Equal factorials and equal edges -/

theorem factorial_zero_eq_factorial_one :
    Nat.factorial 0 = Nat.factorial 1 := by
  simp

/-- Equal factorials imply equal values, except that `0! = 1!`. If one value
is at least `2`, equal factorials imply equal values. -/
theorem eq_of_factorial_eq_of_two_le {a c : ℕ} (ha : 2 ≤ a)
    (h : Nat.factorial a = Nat.factorial c) : a = c := by
  have hc : 2 ≤ c := by
    by_contra hlt
    have hc1 : c ≤ 1 := by omega
    have : Nat.factorial c = 1 := factorial_eq_one_of_le_one hc1
    have h2 : 2 ≤ Nat.factorial a := by
      have : Nat.factorial 2 ≤ Nat.factorial a := Nat.factorial_le ha
      simpa using this
    omega
  exact (Nat.factorial_inj (lt_of_lt_of_le (by decide : 1 < 2) ha)).mp h

theorem eq_of_factorial_eq_of_either_two_le {a c : ℕ}
    (h : Nat.factorial a = Nat.factorial c) (h2 : 2 ≤ a ∨ 2 ≤ c) : a = c := by
  rcases h2 with ha | hc
  · exact eq_of_factorial_eq_of_two_le ha h
  · exact (eq_of_factorial_eq_of_two_le hc h.symm).symm

theorem leading_largest_and_smallest_factorial_eq {b c : List ℕ}
    {rest : List (List ℕ)}
    (hL : LeadingIsLargest (b :: rest))
    (hSm : LeadingIsSmallest (b :: rest))
    (hc : c ∈ b :: rest) :
    blockFactorial c = blockFactorial b := by
  have hle := leading_largest_factorial_le hL c hc
  have hge := leading_smallest_factorial_le hSm hc
  exact le_antisymm hle hge

theorem leading_largest_and_smallest_value_eq {b c : List ℕ}
    {rest : List (List ℕ)}
    (hL : LeadingIsLargest (b :: rest))
    (hSm : LeadingIsSmallest (b :: rest))
    (hM : 2 ≤ blockValue b)
    (hc : c ∈ b :: rest) :
    blockValue c = blockValue b := by
  have hfac := leading_largest_and_smallest_factorial_eq hL hSm hc
  have : Nat.factorial (blockValue c) = Nat.factorial (blockValue b) := by
    simpa [blockFactorial] using hfac
  exact (eq_of_factorial_eq_of_two_le hM this.symm).symm

theorem leading_largest_and_smallest_value_le_four {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hSm : LeadingIsSmallest (b :: rest))
    (hM : 2 ≤ blockValue b) :
    blockValue b ≤ 4 := by
  have hall : ∀ c ∈ b :: rest, blockValue c = blockValue b :=
    fun c hc => leading_largest_and_smallest_value_eq hL hSm hM hc
  have hz : remainderSum (b :: rest) (blockValue b) = 0 :=
    remainderSum_eq_zero_of_forall_eq hall
  have hn : n ≠ 0 := ne_zero_of_truncation hT
  exact remainder_zero_leading_value_le_four hT hS hn rfl hz

theorem trailing_largest_and_smallest_factorial_eq {init : List (List ℕ)}
    {b c : List ℕ}
    (hL : TrailingIsLargest (init ++ [b]))
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hc : c ∈ init ++ [b]) :
    blockFactorial c = blockFactorial b := by
  have hle := trailing_largest_factorial_le hL hc
  have hge := trailing_smallest_factorial_le hSm hc
  exact le_antisymm hle hge

theorem trailing_largest_and_smallest_value_eq {init : List (List ℕ)}
    {b c : List ℕ}
    (hL : TrailingIsLargest (init ++ [b]))
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hT : 2 ≤ blockValue b)
    (hc : c ∈ init ++ [b]) :
    blockValue c = blockValue b := by
  have hfac := trailing_largest_and_smallest_factorial_eq hL hSm hc
  have : Nat.factorial (blockValue c) = Nat.factorial (blockValue b) := by
    simpa [blockFactorial] using hfac
  exact (eq_of_factorial_eq_of_two_le hT this.symm).symm

theorem trailing_largest_and_smallest_value_le_four {n : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (hTrunc : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hL : TrailingIsLargest (init ++ [b]))
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hT : 2 ≤ blockValue b) :
    blockValue b ≤ 4 := by
  have hne : init ++ [b] ≠ [] := by simp
  cases hbs : init ++ [b] with
  | nil => exact (hne hbs).elim
  | cons lead rest =>
    have hTrunc' : IsTruncation n (lead :: rest) := by simpa [hbs] using hTrunc
    have hS' : truncationSum (lead :: rest) = n := by simpa [hbs] using hS
    have hleadMem : lead ∈ init ++ [b] := by
      have : lead ∈ lead :: rest := by simp
      simp [hbs]
    have hlead : blockValue lead = blockValue b :=
      trailing_largest_and_smallest_value_eq hL hSm hT hleadMem
    have hall : ∀ c ∈ lead :: rest, blockValue c = blockValue lead := by
      intro c hc
      have hc' : c ∈ init ++ [b] := by simpa [hbs] using hc
      have := trailing_largest_and_smallest_value_eq hL hSm hT hc'
      simpa [hlead] using this
    have hz : remainderSum (lead :: rest) (blockValue lead) = 0 :=
      remainderSum_eq_zero_of_forall_eq hall
    have hn : n ≠ 0 := ne_zero_of_truncation hTrunc'
    have hle : blockValue lead ≤ 4 :=
      remainder_zero_leading_value_le_four hTrunc' hS' hn rfl hz
    simpa [hlead] using hle

theorem trailing_largest_and_smallest_values_le_one {init : List (List ℕ)}
    {b c : List ℕ}
    (hL : TrailingIsLargest (init ++ [b]))
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hT : blockValue b ≤ 1)
    (hc : c ∈ init ++ [b]) :
    blockValue c ≤ 1 := by
  have hfac := trailing_largest_and_smallest_factorial_eq hL hSm hc
  have hb : Nat.factorial (blockValue b) = 1 := factorial_eq_one_of_le_one hT
  have : Nat.factorial (blockValue c) = 1 := by
    simpa [blockFactorial, hb] using hfac
  exact le_one_of_factorial_le_one (le_of_eq this)

theorem leading_smallest_trailing_smallest_factorial_eq {b : List ℕ}
    {rest : List (List ℕ)}
    (hSm : LeadingIsSmallest (b :: rest))
    (hTs : TrailingIsSmallest (b :: rest))
    (hne : b :: rest ≠ []) :
    blockFactorial b = blockFactorial ((b :: rest).getLast hne) := by
  have hlastMem : (b :: rest).getLast hne ∈ b :: rest := List.getLast_mem hne
  have hle : blockFactorial b ≤ blockFactorial ((b :: rest).getLast hne) :=
    leading_smallest_factorial_le hSm hlastMem
  have hsplit : (b :: rest).dropLast ++ [(b :: rest).getLast hne] = b :: rest :=
    List.dropLast_append_getLast hne
  have hTs' :
      TrailingIsSmallest
        ((b :: rest).dropLast ++ [(b :: rest).getLast hne]) := by
    simpa [hsplit] using hTs
  have hbMem :
      b ∈ (b :: rest).dropLast ++ [(b :: rest).getLast hne] := by
    have : b ∈ b :: rest := by simp
    simp [hsplit]
  have hge :
      blockFactorial ((b :: rest).getLast hne) ≤ blockFactorial b :=
    trailing_smallest_factorial_le hTs' hbMem
  exact le_antisymm hle hge

theorem leading_smallest_trailing_smallest_value_eq {b : List ℕ}
    {rest : List (List ℕ)}
    (hSm : LeadingIsSmallest (b :: rest))
    (hTs : TrailingIsSmallest (b :: rest))
    (hne : b :: rest ≠ [])
    (hM : 2 ≤ blockValue b)
    (_hT : 2 ≤ blockValue ((b :: rest).getLast hne)) :
    blockValue b = blockValue ((b :: rest).getLast hne) ∧
      ∀ c ∈ b :: rest,
        blockValue b ≤ blockValue c := by
  have hfac := leading_smallest_trailing_smallest_factorial_eq hSm hTs hne
  have heqFact :
      Nat.factorial (blockValue b) =
        Nat.factorial (blockValue ((b :: rest).getLast hne)) := by
    simpa [blockFactorial] using hfac
  have heq : blockValue b = blockValue ((b :: rest).getLast hne) :=
    eq_of_factorial_eq_of_two_le hM heqFact
  refine ⟨heq, ?_⟩
  intro c hc
  exact blockValue_ge_of_leading_smallest hSm hM hc

/-! ## Smallest block and trailing zeros -/

/-- Number of factors of `5` in `m!`, which is the trailing-zero count of `m!`. -/
def trailingZeroCount (m : ℕ) : ℕ :=
  padicValNat 5 (Nat.factorial m)

theorem trailingZeroCount_eq_factorization (m : ℕ) :
    trailingZeroCount m = (Nat.factorial m).factorization 5 := by
  have hp : Nat.Prime 5 := by decide
  simp [trailingZeroCount, Nat.factorization_def (Nat.factorial m) hp]

theorem five_pow_trailingZeroCount_dvd (m : ℕ) :
    5 ^ trailingZeroCount m ∣ Nat.factorial m :=
  pow_padicValNat_dvd

theorem factorization_factorial_eq_sum {p m : ℕ} (hp : p.Prime) :
    (Nat.factorial m).factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p m + 1), m / p ^ i :=
  Nat.factorization_factorial hp (Nat.lt_succ_self _)

theorem padicValNat_factorial_eq_sum {p m : ℕ} (hp : p.Prime) :
    padicValNat p (Nat.factorial m) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p m + 1), m / p ^ i := by
  have := factorization_factorial_eq_sum (m := m) hp
  simpa [Nat.factorization_def (Nat.factorial m) hp] using this

theorem log_two_ge_log_five (m : ℕ) : Nat.log 5 m ≤ Nat.log 2 m := by
  by_cases hm : m = 0
  · simp [hm]
  · have hle : Nat.log 5 m ≤ Nat.log 2 m := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      have hpow : 2 ^ Nat.log 5 m ≤ 5 ^ Nat.log 5 m :=
        Nat.pow_le_pow_left (by decide) _
      have h5 : 5 ^ Nat.log 5 m ≤ m :=
        Nat.pow_log_le_self 5 hm
      exact le_trans hpow h5
    exact hle

theorem div_two_pow_ge_div_five_pow (m i : ℕ) : m / 5 ^ i ≤ m / 2 ^ i := by
  have hpow : 2 ^ i ≤ 5 ^ i := Nat.pow_le_pow_left (by decide) i
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
  exact Nat.div_le_div_left hpow hpos

theorem trailingZeroCount_le_padicValNat_two (m : ℕ) :
    trailingZeroCount m ≤ padicValNat 2 (Nat.factorial m) := by
  have h5 := padicValNat_factorial_eq_sum (p := 5) (m := m) (by decide)
  have h2 := padicValNat_factorial_eq_sum (p := 2) (m := m) (by decide)
  have hlog := log_two_ge_log_five m
  have hsub :
      Finset.Ico 1 (Nat.log 5 m + 1) ⊆ Finset.Ico 1 (Nat.log 2 m + 1) := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  have hsumle :
      ∑ i ∈ Finset.Ico 1 (Nat.log 5 m + 1), m / 5 ^ i ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log 5 m + 1), m / 2 ^ i :=
    Finset.sum_le_sum fun i _ => div_two_pow_ge_div_five_pow m i
  have hsumle' :
      ∑ i ∈ Finset.Ico 1 (Nat.log 5 m + 1), m / 2 ^ i ≤
        ∑ i ∈ Finset.Ico 1 (Nat.log 2 m + 1), m / 2 ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have : trailingZeroCount m ≤ padicValNat 2 (Nat.factorial m) := by
    simpa [trailingZeroCount, h5, h2] using le_trans hsumle hsumle'
  exact this

theorem two_pow_trailingZeroCount_dvd (m : ℕ) :
    2 ^ trailingZeroCount m ∣ Nat.factorial m := by
  have hle := trailingZeroCount_le_padicValNat_two m
  have hne : Nat.factorial m ≠ 0 := Nat.factorial_ne_zero m
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide : (2 : ℕ) ≠ 1) hne).mpr hle

theorem ten_pow_trailingZeroCount_dvd_factorial (m : ℕ) :
    10 ^ trailingZeroCount m ∣ Nat.factorial m := by
  have h2 := two_pow_trailingZeroCount_dvd m
  have h5 := five_pow_trailingZeroCount_dvd m
  have hcop : Nat.Coprime (2 ^ trailingZeroCount m) (5 ^ trailingZeroCount m) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 5)
  have hdvd :
      2 ^ trailingZeroCount m * 5 ^ trailingZeroCount m ∣ Nat.factorial m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 h5
  have hpow : 10 ^ trailingZeroCount m =
      2 ^ trailingZeroCount m * 5 ^ trailingZeroCount m := by
    rw [show (10 : ℕ) = 2 * 5 from rfl, Nat.mul_pow]
  rwa [hpow]

theorem factorial_dvd_member_of_block_lower_bound {n m : ℕ}
    {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, m ≤ blockValue b) :
    Nat.factorial m ∣ n := by
  have hdiv : ∀ a ∈ bs.map blockFactorial, Nat.factorial m ∣ a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    simpa [blockFactorial] using factorial_dvd_factorial_of_le (hG b hb)
  have hsum : Nat.factorial m ∣ truncationSum bs := by
    simpa [truncationSum] using dvd_list_sum hdiv
  simpa [hS] using hsum

theorem ten_pow_trailingZeroCount_dvd_of_block_lower_bound {n m : ℕ}
    {bs : List (List ℕ)}
    (_hm : 5 ≤ m)
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, m ≤ blockValue b) :
    10 ^ trailingZeroCount m ∣ n :=
  Nat.dvd_trans (ten_pow_trailingZeroCount_dvd_factorial m)
    (factorial_dvd_member_of_block_lower_bound hS hG)

theorem ends_with_trailingZeroCount_zeros {n m : ℕ} {bs : List (List ℕ)}
    (hm : 5 ≤ m)
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, m ≤ blockValue b) :
    n % 10 ^ trailingZeroCount m = 0 :=
  Nat.mod_eq_zero_of_dvd
    (ten_pow_trailingZeroCount_dvd_of_block_lower_bound hm hS hG)

theorem trailing_value_ge_of_block_lower_bound {n m : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hm : 5 ≤ m)
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, m ≤ blockValue b)
    (htrail : blockValue (bs.getLast hne) ≠ 0) :
    10 ^ trailingZeroCount m ≤ blockValue (bs.getLast hne) := by
  have hn : n ≠ 0 := ne_zero_of_truncation hT
  have hdvd : 10 ^ trailingZeroCount m ∣ n :=
    ten_pow_trailingZeroCount_dvd_of_block_lower_bound hm hS hG
  by_cases hlen : (bs.getLast hne).length ≤ trailingZeroCount m
  · have hzero :=
      trailing_block_zero_of_short hT hne hn hdvd hlen
    exact (htrail hzero).elim
  · have hlen' : trailingZeroCount m ≤ (bs.getLast hne).length :=
      Nat.le_of_not_ge hlen
    have hdvdT : 10 ^ trailingZeroCount m ∣ blockValue (bs.getLast hne) :=
      trailing_block_dvd_of_long hT hne hn hdvd hlen'
    have hpos : 0 < blockValue (bs.getLast hne) := Nat.pos_of_ne_zero htrail
    exact Nat.le_of_dvd hpos hdvdT

theorem trailing_value_zero_or_ge_of_block_lower_bound {n m : ℕ}
    {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hm : 5 ≤ m)
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, m ≤ blockValue b) :
    blockValue (bs.getLast hne) = 0 ∨
      10 ^ trailingZeroCount m ≤ blockValue (bs.getLast hne) := by
  by_cases htrail : blockValue (bs.getLast hne) = 0
  · exact Or.inl htrail
  · exact Or.inr (trailing_value_ge_of_block_lower_bound hT hne hm hS hG htrail)

theorem trailingZeroCount_five : trailingZeroCount 5 = 1 := by
  rw [trailingZeroCount, padicValNat_factorial_eq_sum (by decide : Nat.Prime 5)]
  decide

theorem trailingZeroCount_ten : trailingZeroCount 10 = 2 := by
  rw [trailingZeroCount, padicValNat_factorial_eq_sum (by decide : Nat.Prime 5)]
  decide

theorem trailingZeroCount_twenty : trailingZeroCount 20 = 4 := by
  rw [trailingZeroCount, padicValNat_factorial_eq_sum (by decide : Nat.Prime 5)]
  decide

theorem trailingZeroCount_twentyfive : trailingZeroCount 25 = 6 := by
  rw [trailingZeroCount, padicValNat_factorial_eq_sum (by decide : Nat.Prime 5)]
  decide

theorem trailingZeroCount_fifty : trailingZeroCount 50 = 12 := by
  rw [trailingZeroCount, padicValNat_factorial_eq_sum (by decide : Nat.Prime 5)]
  decide

theorem trailingZeroCount_hundred : trailingZeroCount 100 = 24 := by
  rw [trailingZeroCount, padicValNat_factorial_eq_sum (by decide : Nat.Prime 5)]
  decide

theorem trailing_value_ge_ten_of_min_five {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 5 ≤ blockValue b)
    (htrail : blockValue (bs.getLast hne) ≠ 0) :
    10 ≤ blockValue (bs.getLast hne) := by
  have := trailing_value_ge_of_block_lower_bound hT hne (by decide) hS hG htrail
  simpa [trailingZeroCount_five] using this

theorem trailing_value_ge_hundred_of_min_ten {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 10 ≤ blockValue b)
    (htrail : blockValue (bs.getLast hne) ≠ 0) :
    100 ≤ blockValue (bs.getLast hne) := by
  have := trailing_value_ge_of_block_lower_bound hT hne (by decide) hS hG htrail
  simpa [trailingZeroCount_ten] using this

theorem trailing_value_ge_ten_thousand_of_min_twenty {n : ℕ}
    {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 20 ≤ blockValue b)
    (htrail : blockValue (bs.getLast hne) ≠ 0) :
    10000 ≤ blockValue (bs.getLast hne) := by
  have := trailing_value_ge_of_block_lower_bound hT hne (by decide) hS hG htrail
  simpa [trailingZeroCount_twenty] using this

theorem trailing_value_ge_million_of_min_twentyfive {n : ℕ}
    {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 25 ≤ blockValue b)
    (htrail : blockValue (bs.getLast hne) ≠ 0) :
    1000000 ≤ blockValue (bs.getLast hne) := by
  have := trailing_value_ge_of_block_lower_bound hT hne (by decide) hS hG htrail
  simpa [trailingZeroCount_twentyfive] using this

theorem trailing_value_ge_ten_pow_twelve_of_min_fifty {n : ℕ}
    {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 50 ≤ blockValue b)
    (htrail : blockValue (bs.getLast hne) ≠ 0) :
    10 ^ 12 ≤ blockValue (bs.getLast hne) := by
  have := trailing_value_ge_of_block_lower_bound hT hne (by decide) hS hG htrail
  simpa [trailingZeroCount_fifty] using this

theorem trailing_value_ge_ten_pow_twentyfour_of_min_hundred {n : ℕ}
    {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ [])
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 100 ≤ blockValue b)
    (htrail : blockValue (bs.getLast hne) ≠ 0) :
    10 ^ 24 ≤ blockValue (bs.getLast hne) := by
  have := trailing_value_ge_of_block_lower_bound hT hne (by decide) hS hG htrail
  simpa [trailingZeroCount_hundred] using this

/-! ## Opposite mixed class -/

/-- Members with one witness that is leading-smallest and trailing-largest. -/
def LeadingSmallestTrailingLargestMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧
      LeadingIsSmallest bs ∧ TrailingIsLargest bs }

theorem two_block_leading_smallest_iff_trailing_largest {b c : List ℕ} :
    LeadingIsSmallest [b, c] ↔ TrailingIsLargest [b, c] :=
  leadingIsSmallest_iff_trailingIsLargest_two_block

theorem two_block_opposite_mixed_iff_trailing_largest {b c : List ℕ} :
    (LeadingIsSmallest [b, c] ∧ TrailingIsLargest [b, c]) ↔
      TrailingIsLargest [b, c] := by
  constructor
  · intro h
    exact h.2
  · intro h
    exact ⟨(two_block_leading_smallest_iff_trailing_largest).mpr h, h⟩

theorem two_block_opposite_mixed_iff_leading_smallest {b c : List ℕ} :
    (LeadingIsSmallest [b, c] ∧ TrailingIsLargest [b, c]) ↔
      LeadingIsSmallest [b, c] := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, (two_block_leading_smallest_iff_trailing_largest).mp h⟩

theorem opposite_mixed_trailing_ge_of_leading_value_ge_five {n S : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest))
    (_hL : TrailingIsLargest (b :: rest))
    (hval : blockValue b = S)
    (hS5 : 5 ≤ S)
    (hne : b :: rest ≠ [])
    (htrail : blockValue ((b :: rest).getLast hne) ≠ 0) :
    10 ^ trailingZeroCount S ≤ blockValue ((b :: rest).getLast hne) := by
  have hS2 : 2 ≤ S := by omega
  have hall : ∀ c ∈ b :: rest, S ≤ blockValue c := by
    intro c hc
    have := blockValue_ge_of_leading_smallest hSm (by simpa [hval] using hS2) hc
    simpa [hval] using this
  exact trailing_value_ge_of_block_lower_bound hT hne hS5 hS hall htrail

/-! ## Interior-maximum intermediate claim -/

/-- A witnessing truncation has its maximal factorial strictly in the interior:
some interior block is maximal, and every edge block has strictly smaller
factorial. -/
def MaximalFactorialStrictlyInterior (bs : List (List ℕ)) : Prop :=
  ∃ i : Fin bs.length,
    0 < i.val ∧ i.val + 1 < bs.length ∧
      (∀ j : Fin bs.length, blockFactorial bs[j] ≤ blockFactorial bs[i]) ∧
      (∀ j : Fin bs.length,
        (j.val = 0 ∨ j.val + 1 = bs.length) →
          blockFactorial bs[j] < blockFactorial bs[i])

/-- Every witnessing truncation of `n` has its maximal factorial strictly in
the interior. -/
def InteriorMaximumOnly (n : ℕ) : Prop :=
  ∀ bs, IsTruncation n bs → truncationSum bs = n →
    MaximalFactorialStrictlyInterior bs

/-- Intermediate claim: if `seq` is infinite, then infinitely many members are
non-palindromic and satisfy `InteriorMaximumOnly`. This claim is not asserted.
Palindromic finiteness, leading-largest finiteness, and trailing-largest
finiteness would leave an infinite family whose maximal blocks are interior.
Leading-largest finiteness still depends on `LeadingValueBounded`, and
trailing-largest finiteness still depends on `TrailingValueBounded`. -/
def InteriorMaximumIntermediate : Prop :=
  seq.Infinite →
    { n | n ∈ seq ∧ digitReversal n ≠ n ∧ InteriorMaximumOnly n }.Infinite

end A182478
