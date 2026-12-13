import Project.A182478.TrailingLargest
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Link between leading-largest and trailing-largest members

Reversing the order of the blocks preserves the factorial sum and swaps a
leading-largest witness with a trailing-largest witness. Digit reversal produces
a truncation of the number written by the reversed digits. When the digits are a
palindrome and every block is itself a digit palindrome, that reversal transfers
membership between the two edge classes. The last digits of both classes are
constrained by the same small-block factorials. The two finiteness statements
are named as equivalent only as a claim, because reversal changes the number
unless the digits form a palindrome.
-/

namespace A182478

/-- Reverse the order of the blocks. -/
def blockOrderReverse (bs : List (List ℕ)) : List (List ℕ) :=
  bs.reverse

/-- Reverse the digits inside each block and reverse the block order. -/
def digitReversedBlocks (bs : List (List ℕ)) : List (List ℕ) :=
  (bs.reverse).map List.reverse

/-- The number written by the reversed decimal digits of `n`. -/
def digitReversal (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (decimalDigits n)

theorem sum_nat_reverse (l : List ℕ) : l.reverse.sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.sum_append, ih]
    simp [Nat.add_comm]

theorem truncationSum_blockOrderReverse (bs : List (List ℕ)) :
    truncationSum (blockOrderReverse bs) = truncationSum bs := by
  simp [truncationSum, blockOrderReverse, List.map_reverse]

theorem leadingIsLargest_singleton (b : List ℕ) : LeadingIsLargest [b] := by
  intro c hc
  simp at hc

theorem trailingIsLargest_singleton (b : List ℕ) : TrailingIsLargest [b] := by
  unfold TrailingIsLargest
  simp

theorem leadingIsLargest_reverse {bs : List (List ℕ)} (hne : bs ≠ []) :
    LeadingIsLargest bs ↔ TrailingIsLargest (blockOrderReverse bs) := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b rest =>
    have hrev : blockOrderReverse (b :: rest) = rest.reverse ++ [b] := by
      simp [blockOrderReverse]
    rw [hrev, trailingIsLargest_iff]
    constructor
    · intro h c hc
      exact h c (by simpa using hc)
    · intro h c hc
      exact h c (by simpa using hc)

theorem trailingIsLargest_reverse {bs : List (List ℕ)} (hne : bs ≠ []) :
    TrailingIsLargest bs ↔ LeadingIsLargest (blockOrderReverse bs) := by
  have hrevne : blockOrderReverse bs ≠ [] := by
    simpa [blockOrderReverse] using hne
  have h := leadingIsLargest_reverse (bs := blockOrderReverse bs) hrevne
  have hrr : blockOrderReverse (blockOrderReverse bs) = bs := by
    simp [blockOrderReverse]
  rw [hrr] at h
  exact h.symm

theorem isBlock_reverse {b : List ℕ} (h : IsBlock b) : IsBlock b.reverse := by
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · intro d hd
    exact h.2 d (List.mem_reverse.mp hd)

theorem flatten_digitReversedBlocks (bs : List (List ℕ)) :
    (digitReversedBlocks bs).flatten = bs.flatten.reverse := by
  induction bs with
  | nil => simp [digitReversedBlocks]
  | cons b rest ih =>
    have hmap : (rest.reverse).map List.reverse = (rest.map List.reverse).reverse := by
      simp [List.map_reverse]
    have ih' : ((rest.map List.reverse).reverse).flatten = rest.flatten.reverse := by
      simpa [digitReversedBlocks, hmap] using ih
    simp [digitReversedBlocks, List.reverse_cons, List.map_append, List.flatten_append]
    try rw [List.map_reverse]
    simp [ih']

theorem decimalDigits_lt {n d : ℕ} (hd : d ∈ decimalDigits n) : d < 10 := by
  have hmem : d ∈ Nat.digits 10 n := by
    simpa [decimalDigits] using hd
  exact Nat.digits_lt_base (by decide : 1 < 10) hmem

theorem digitReversal_eq_reversed_value (n : ℕ) :
    Nat.ofDigits 10 ((decimalDigits n).reverse).reverse = digitReversal n := by
  simp [digitReversal]

theorem last_digit_ne_zero_of_mod {n : ℕ} (hn : n ≠ 0) (hmod : n % 10 ≠ 0) :
    ∀ hne : decimalDigits n ≠ [], (decimalDigits n).getLast hne ≠ 0 := by
  intro hne
  have hdigits : Nat.digits 10 n ≠ [] := by
    simpa [decimalDigits] using hne
  have hhead : (decimalDigits n).getLast hne = (Nat.digits 10 n).head hdigits := by
    simp [decimalDigits, List.getLast_reverse]
  have hdef : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) := by
    simpa using Nat.digits_def' (b := 10) (n := n) (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)
  have : (Nat.digits 10 n).head hdigits = n % 10 := by
    simp [hdef]
  rw [hhead, this]
  exact hmod

theorem decimalDigits_digitReversal {n : ℕ} (hn : n ≠ 0) (hmod : n % 10 ≠ 0) :
    decimalDigits (digitReversal n) = (decimalDigits n).reverse := by
  have hlt : ∀ d ∈ decimalDigits n, d < 10 := fun d hd => decimalDigits_lt hd
  have hlast := last_digit_ne_zero_of_mod hn hmod
  have hdigits : Nat.digits 10 (digitReversal n) = decimalDigits n :=
    Nat.digits_ofDigits 10 (by decide) (decimalDigits n) hlt hlast
  simp [decimalDigits, hdigits]

theorem digitReversedBlocks_ne_nil {bs : List (List ℕ)} (hne : bs ≠ []) :
    digitReversedBlocks bs ≠ [] := by
  simpa [digitReversedBlocks] using hne

theorem digitReversedBlocks_isBlock {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) :
    ∀ b ∈ digitReversedBlocks bs, IsBlock b := by
  intro b hb
  have hb' : b ∈ (bs.reverse).map List.reverse := by
    simpa [digitReversedBlocks] using hb
  obtain ⟨c, hc, hbc⟩ := List.mem_map.mp hb'
  subst hbc
  exact isBlock_reverse (hT.2.1 c (List.mem_reverse.mp hc))

/-- Digit-reversed blocks truncate the number written by the reversed digits. -/
theorem digitReversedBlocks_truncation {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hn : n ≠ 0) (hmod : n % 10 ≠ 0) :
    IsTruncation (digitReversal n) (digitReversedBlocks bs) := by
  refine ⟨digitReversedBlocks_ne_nil hT.1, digitReversedBlocks_isBlock hT, ?_⟩
  rw [flatten_digitReversedBlocks, hT.2.2, decimalDigits_digitReversal hn hmod]

theorem digitReversal_ne_self_of_mod_zero {n : ℕ} (hn : n ≠ 0) (hmod : n % 10 = 0) :
    digitReversal n ≠ n := by
  have hne : decimalDigits n ≠ [] := by
    intro h
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp (by simpa [decimalDigits] using h))
  have hlast := last_digit_ne_zero_of_mod (n := n) hn
  have hget : (decimalDigits n).getLast hne = n % 10 := by
    have hdigits : Nat.digits 10 n ≠ [] := by
      simpa [decimalDigits] using hne
    have hhead : (decimalDigits n).getLast hne = (Nat.digits 10 n).head hdigits := by
      simp [decimalDigits, List.getLast_reverse]
    have hdef : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) := by
      simpa using Nat.digits_def' (b := 10) (n := n) (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)
    have : (Nat.digits 10 n).head hdigits = n % 10 := by simp [hdef]
    rw [hhead, this]
  have hsplit : (decimalDigits n).dropLast ++ [(decimalDigits n).getLast hne] =
      decimalDigits n :=
    List.dropLast_append_getLast hne
  have hrev : digitReversal n = Nat.ofDigits 10 (decimalDigits n).dropLast := by
    calc
      digitReversal n = Nat.ofDigits 10 (decimalDigits n) := rfl
      _ = Nat.ofDigits 10 ((decimalDigits n).dropLast ++ [(decimalDigits n).getLast hne]) := by
        rw [hsplit]
      _ = Nat.ofDigits 10 ((decimalDigits n).dropLast ++ [0]) := by
        rw [hget, hmod]
      _ = Nat.ofDigits 10 (decimalDigits n).dropLast := Nat.ofDigits_append_zero _
  have hltDigits : ∀ d ∈ (decimalDigits n).dropLast, d < 10 := by
    intro d hd
    exact decimalDigits_lt (List.dropLast_subset _ hd)
  have hlt : digitReversal n < 10 ^ (decimalDigits n).dropLast.length := by
    rw [hrev]
    exact Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hltDigits
  have hlen : (decimalDigits n).dropLast.length = digitLength n - 1 := by
    simp [digitLength, List.length_dropLast]
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn
  have : digitReversal n < n := by
    have : digitReversal n < 10 ^ (digitLength n - 1) := by
      simpa [hlen] using hlt
    exact Nat.lt_of_lt_of_le this hpow
  exact Nat.ne_of_lt this

theorem mod_ne_zero_of_digitReversal_eq {n : ℕ} (hn : n ≠ 0)
    (hpal : digitReversal n = n) : n % 10 ≠ 0 := by
  intro hmod
  exact digitReversal_ne_self_of_mod_zero hn hmod hpal

theorem map_reverse_eq_self {bs : List (List ℕ)}
    (h : ∀ b ∈ bs, b.reverse = b) : bs.map List.reverse = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b.reverse = b := h b (by simp)
    have hrest : ∀ c ∈ rest, c.reverse = c := fun c hc => h c (by simp [hc])
    simp [hb, ih hrest]

theorem digitReversedBlocks_eq_reverse {bs : List (List ℕ)}
    (h : ∀ b ∈ bs, b.reverse = b) :
    digitReversedBlocks bs = blockOrderReverse bs := by
  have hrev : ∀ b ∈ bs.reverse, b.reverse = b := fun b hb => h b (by simpa using hb)
  simp [digitReversedBlocks, blockOrderReverse, map_reverse_eq_self hrev]

theorem truncationSum_digitReversedBlocks_of_palindromic_blocks
    {bs : List (List ℕ)} (h : ∀ b ∈ bs, b.reverse = b) :
    truncationSum (digitReversedBlocks bs) = truncationSum bs := by
  rw [digitReversedBlocks_eq_reverse h]
  exact truncationSum_blockOrderReverse bs

/-- A palindromic number with a leading-largest witness of digit-palindromic
blocks also has a trailing-largest witness. -/
theorem trailing_of_palindromic_leading {n : ℕ} {bs : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : LeadingIsLargest bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    n ∈ TrailingLargestMembers := by
  have hn : n ≠ 0 := by
    intro hz
    have hflat : bs.flatten = decimalDigits n := hT.2.2
    have hne : bs.flatten ≠ [] := by
      have hb : ∀ c ∈ bs, c ≠ [] := fun c hc => (hT.2.1 c hc).1
      intro hnil
      have : bs = [] := by
        cases bs with
        | nil => rfl
        | cons c cs =>
          have hc : c ≠ [] := hb c (by simp)
          have : c.length + cs.flatten.length = 0 := by
            simpa [List.flatten_cons, List.length_append] using congrArg List.length hnil
          have : 0 < c.length := List.length_pos_iff.mpr hc
          omega
      exact hT.1 this
    have : decimalDigits n = [] := by
      simp [hz, decimalDigits]
    exact hne (hflat.trans this)
  have hmod : n % 10 ≠ 0 := mod_ne_zero_of_digitReversal_eq hn hpal
  have htrunc : IsTruncation n (digitReversedBlocks bs) := by
    simpa [hpal] using digitReversedBlocks_truncation hT hn hmod
  have hsum : truncationSum (digitReversedBlocks bs) = n := by
    rw [truncationSum_digitReversedBlocks_of_palindromic_blocks hblocks, hS]
  have htrail : TrailingIsLargest (digitReversedBlocks bs) := by
    rw [digitReversedBlocks_eq_reverse hblocks]
    exact (leadingIsLargest_reverse hT.1).mp hL
  exact ⟨digitReversedBlocks bs, htrunc, hsum, htrail⟩

/-- A palindromic number with a trailing-largest witness of digit-palindromic
blocks also has a leading-largest witness. -/
theorem leading_of_palindromic_trailing {n : ℕ} {bs : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : TrailingIsLargest bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    n ∈ LeadingLargestMembers := by
  have hn : n ≠ 0 := by
    intro hz
    have hflat : bs.flatten = decimalDigits n := hT.2.2
    have hne : bs.flatten ≠ [] := by
      have hb : ∀ c ∈ bs, c ≠ [] := fun c hc => (hT.2.1 c hc).1
      intro hnil
      have : bs = [] := by
        cases bs with
        | nil => rfl
        | cons c cs =>
          have hc : c ≠ [] := hb c (by simp)
          have : c.length + cs.flatten.length = 0 := by
            simpa [List.flatten_cons, List.length_append] using congrArg List.length hnil
          have : 0 < c.length := List.length_pos_iff.mpr hc
          omega
      exact hT.1 this
    have : decimalDigits n = [] := by
      simp [hz, decimalDigits]
    exact hne (hflat.trans this)
  have hmod : n % 10 ≠ 0 := mod_ne_zero_of_digitReversal_eq hn hpal
  have htrunc : IsTruncation n (digitReversedBlocks bs) := by
    simpa [hpal] using digitReversedBlocks_truncation hT hn hmod
  have hsum : truncationSum (digitReversedBlocks bs) = n := by
    rw [truncationSum_digitReversedBlocks_of_palindromic_blocks hblocks, hS]
  have hlead : LeadingIsLargest (digitReversedBlocks bs) := by
    rw [digitReversedBlocks_eq_reverse hblocks]
    exact (trailingIsLargest_reverse hT.1).mp hL
  exact ⟨digitReversedBlocks bs, htrunc, hsum, hlead⟩

theorem palindromic_leading_iff_trailing_of_blocks {n : ℕ} {bs : List (List ℕ)}
    (_hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (_hS : truncationSum bs = n)
    (hblocks : ∀ b ∈ bs, b.reverse = b) :
    LeadingIsLargest bs ↔ TrailingIsLargest (digitReversedBlocks bs) := by
  rw [digitReversedBlocks_eq_reverse hblocks]
  exact leadingIsLargest_reverse hT.1

/-- Block-order reversal is a trailing-largest truncation of `n` when it keeps
the same digits. -/
theorem trailing_of_blockOrderReverse {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : LeadingIsLargest bs)
    (hflat : (blockOrderReverse bs).flatten = decimalDigits n) :
    n ∈ TrailingLargestMembers := by
  have hne : blockOrderReverse bs ≠ [] := by
    simpa [blockOrderReverse] using hT.1
  have hblocks : ∀ b ∈ blockOrderReverse bs, IsBlock b := by
    intro b hb
    exact hT.2.1 b (by simpa [blockOrderReverse] using hb)
  have htrunc : IsTruncation n (blockOrderReverse bs) :=
    ⟨hne, hblocks, hflat⟩
  have hsum : truncationSum (blockOrderReverse bs) = n := by
    rw [truncationSum_blockOrderReverse, hS]
  have htrail : TrailingIsLargest (blockOrderReverse bs) :=
    (leadingIsLargest_reverse hT.1).mp hL
  exact ⟨blockOrderReverse bs, htrunc, hsum, htrail⟩

theorem leading_of_blockOrderReverse {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : TrailingIsLargest bs)
    (hflat : (blockOrderReverse bs).flatten = decimalDigits n) :
    n ∈ LeadingLargestMembers := by
  have hne : blockOrderReverse bs ≠ [] := by
    simpa [blockOrderReverse] using hT.1
  have hblocks : ∀ b ∈ blockOrderReverse bs, IsBlock b := by
    intro b hb
    exact hT.2.1 b (by simpa [blockOrderReverse] using hb)
  have htrunc : IsTruncation n (blockOrderReverse bs) :=
    ⟨hne, hblocks, hflat⟩
  have hsum : truncationSum (blockOrderReverse bs) = n := by
    rw [truncationSum_blockOrderReverse, hS]
  have hlead : LeadingIsLargest (blockOrderReverse bs) :=
    (trailingIsLargest_reverse hT.1).mp hL
  exact ⟨blockOrderReverse bs, htrunc, hsum, hlead⟩

/-- Palindromic leading-largest members. -/
def PalindromicLeadingLargestMembers : Set ℕ :=
  { n | n ∈ LeadingLargestMembers ∧ digitReversal n = n }

/-- Palindromic trailing-largest members. -/
def PalindromicTrailingLargestMembers : Set ℕ :=
  { n | n ∈ TrailingLargestMembers ∧ digitReversal n = n }

/-- Palindromic edge members that have a witness whose blocks are digit palindromes. -/
def PalindromicBlockEdgeMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧
        (LeadingIsLargest bs ∨ TrailingIsLargest bs) ∧
        ∀ b ∈ bs, b.reverse = b }

theorem palindromicBlockEdge_mem_leading {n : ℕ}
    (hn : n ∈ PalindromicBlockEdgeMembers) : n ∈ LeadingLargestMembers := by
  obtain ⟨hpal, bs, hT, hS, hcase, hblocks⟩ := hn
  rcases hcase with hL | hTrail
  · exact ⟨bs, hT, hS, hL⟩
  · exact leading_of_palindromic_trailing hpal hT hS hTrail hblocks

theorem palindromicBlockEdge_mem_trailing {n : ℕ}
    (hn : n ∈ PalindromicBlockEdgeMembers) : n ∈ TrailingLargestMembers := by
  obtain ⟨hpal, bs, hT, hS, hcase, hblocks⟩ := hn
  rcases hcase with hL | hTrail
  · exact trailing_of_palindromic_leading hpal hT hS hL hblocks
  · exact ⟨bs, hT, hS, hTrail⟩

theorem palindromicLeading_finite_of_leading (h : LeadingLargestFinite) :
    PalindromicLeadingLargestMembers.Finite :=
  h.subset fun _ hn => hn.1

theorem palindromicTrailing_finite_of_trailing (h : TrailingLargestFinite) :
    PalindromicTrailingLargestMembers.Finite :=
  h.subset fun _ hn => hn.1

theorem palindromicBlockEdge_finite_of_leading (h : LeadingLargestFinite) :
    PalindromicBlockEdgeMembers.Finite :=
  h.subset fun _ hn => palindromicBlockEdge_mem_leading hn

theorem palindromicBlockEdge_finite_of_trailing (h : TrailingLargestFinite) :
    PalindromicBlockEdgeMembers.Finite :=
  h.subset fun _ hn => palindromicBlockEdge_mem_trailing hn

theorem palindromicBlockEdge_finite_of_either
    (h : LeadingLargestFinite ∨ TrailingLargestFinite) :
    PalindromicBlockEdgeMembers.Finite := by
  rcases h with hL | hT
  · exact palindromicBlockEdge_finite_of_leading hL
  · exact palindromicBlockEdge_finite_of_trailing hT

theorem palindromicLeading_finite_of_trailing
    (hEq : ∀ n, digitReversal n = n →
      (n ∈ LeadingLargestMembers ↔ n ∈ TrailingLargestMembers))
    (hT : TrailingLargestFinite) :
    PalindromicLeadingLargestMembers.Finite := by
  refine hT.subset ?_
  intro n hn
  exact (hEq n hn.2).mp hn.1

theorem palindromicTrailing_finite_of_leading
    (hEq : ∀ n, digitReversal n = n →
      (n ∈ LeadingLargestMembers ↔ n ∈ TrailingLargestMembers))
    (hL : LeadingLargestFinite) :
    PalindromicTrailingLargestMembers.Finite := by
  refine hL.subset ?_
  intro n hn
  exact (hEq n hn.2).mpr hn.1

/-- Members whose witnessing truncation is a single block. -/
def SingleBlockMembers : Set ℕ :=
  { n | ∃ b, IsTruncation n [b] ∧ truncationSum [b] = n }

theorem singleBlock_mem_leading {n : ℕ} (hn : n ∈ SingleBlockMembers) :
    n ∈ LeadingLargestMembers := by
  obtain ⟨b, hT, hS⟩ := hn
  exact ⟨[b], hT, hS, leadingIsLargest_singleton b⟩

theorem singleBlock_mem_trailing {n : ℕ} (hn : n ∈ SingleBlockMembers) :
    n ∈ TrailingLargestMembers := by
  obtain ⟨b, hT, hS⟩ := hn
  exact ⟨[b], hT, hS, trailingIsLargest_singleton b⟩

theorem singleBlock_ne_zero {n : ℕ} (hn : n ∈ SingleBlockMembers) : n ≠ 0 := by
  obtain ⟨b, hT, _⟩ := hn
  intro hz
  have hflat : b = decimalDigits n := by
    simpa using hT.2.2
  have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
  have : decimalDigits n = [] := by simp [hz, decimalDigits]
  exact hbne (hflat.trans this)

theorem singleBlock_eq_one_or_two {n : ℕ} (hn : n ∈ SingleBlockMembers) :
    n = 1 ∨ n = 2 := by
  obtain ⟨b, hT, hS⟩ := hn
  have hle : blockValue b ≤ 2 :=
    trailing_value_le_two_of_single_block hT hS rfl
  have hnfac : n = Nat.factorial (blockValue b) := by
    simpa [truncationSum, blockFactorial] using hS.symm
  have hmod : blockValue b = n % 10 ^ b.length :=
    trailing_value_eq_mod (init := []) hT
  have hlen : b.length = digitLength n := by
    have hflat : b = decimalDigits n := by
      simpa using hT.2.2
    simp [digitLength, hflat]
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hnT : n = blockValue b := by
    have : n % 10 ^ digitLength n = n := Nat.mod_eq_of_lt hnlt
    simpa [hlen, this] using hmod.symm
  have hval : blockValue b = 1 ∨ blockValue b = 2 := by
    have hfac : blockValue b = Nat.factorial (blockValue b) := hnT.symm.trans hnfac
    interval_cases blockValue b
    · have : Nat.factorial 0 = 1 := rfl
      omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hval with h1 | h2
  · left
    rw [hnT, h1]
  · right
    rw [hnT, h2]

theorem singleBlockMembers_finite : SingleBlockMembers.Finite := by
  refine Set.Finite.subset ((Set.finite_singleton 2).insert 1) ?_
  intro n hn
  have := singleBlock_eq_one_or_two hn
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this

theorem singleBlockMembers_subset_leading :
    SingleBlockMembers ⊆ LeadingLargestMembers :=
  fun _ hn => singleBlock_mem_leading hn

theorem singleBlockMembers_subset_trailing :
    SingleBlockMembers ⊆ TrailingLargestMembers :=
  fun _ hn => singleBlock_mem_trailing hn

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

/-- The claim that leading-largest finiteness and trailing-largest finiteness are equivalent. -/
def EdgeFinitenessEquivalent : Prop :=
  LeadingLargestFinite ↔ TrailingLargestFinite

/-- The claim that a palindromic member has a leading-largest witness exactly when
it has a trailing-largest witness. -/
def PalindromicEdgeTransfer : Prop :=
  ∀ n, digitReversal n = n →
    (n ∈ LeadingLargestMembers ↔ n ∈ TrailingLargestMembers)

theorem palindromicEdgeTransfer_of_block_palindromes
    (hblocks : ∀ n, digitReversal n = n → n ∈ LeadingLargestMembers →
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ LeadingIsLargest bs ∧
        ∀ b ∈ bs, b.reverse = b)
    (hblocks' : ∀ n, digitReversal n = n → n ∈ TrailingLargestMembers →
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ TrailingIsLargest bs ∧
        ∀ b ∈ bs, b.reverse = b) :
    PalindromicEdgeTransfer := by
  intro n hpal
  constructor
  · intro hL
    obtain ⟨bs, hT, hS, hLead, hb⟩ := hblocks n hpal hL
    exact trailing_of_palindromic_leading hpal hT hS hLead hb
  · intro hTm
    obtain ⟨bs, hT, hS, hTrail, hb⟩ := hblocks' n hpal hTm
    exact leading_of_palindromic_trailing hpal hT hS hTrail hb

theorem edgeFinitenessEquivalent_of_palindromic_and_complements
    (hL : LeadingLargestFinite → TrailingLargestFinite)
    (hT : TrailingLargestFinite → LeadingLargestFinite) :
    EdgeFinitenessEquivalent :=
  ⟨hL, hT⟩

theorem leadingLargestFinite_of_edgeFinitenessEquivalent
    (hEq : EdgeFinitenessEquivalent) (hT : TrailingLargestFinite) :
    LeadingLargestFinite :=
  hEq.mpr hT

theorem trailingLargestFinite_of_edgeFinitenessEquivalent
    (hEq : EdgeFinitenessEquivalent) (hL : LeadingLargestFinite) :
    TrailingLargestFinite :=
  hEq.mp hL

theorem palindromicLeading_finite_of_either_edge
    (hEq : PalindromicEdgeTransfer)
    (h : LeadingLargestFinite ∨ TrailingLargestFinite) :
    PalindromicLeadingLargestMembers.Finite := by
  rcases h with hL | hT
  · exact palindromicLeading_finite_of_leading hL
  · exact palindromicLeading_finite_of_trailing hEq hT

theorem palindromicTrailing_finite_of_either_edge
    (hEq : PalindromicEdgeTransfer)
    (h : LeadingLargestFinite ∨ TrailingLargestFinite) :
    PalindromicTrailingLargestMembers.Finite := by
  rcases h with hL | hT
  · exact palindromicTrailing_finite_of_leading hEq hL
  · exact palindromicTrailing_finite_of_trailing hT

end A182478
