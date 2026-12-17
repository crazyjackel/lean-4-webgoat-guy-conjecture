import Project.Workspace.Edge.Link
import Project.Workspace.SingleBlock.Basic
import Project.Workspace.Common.Reversal
import Project.Workspace.Common.Modular
import Project.Workspace.Common.Examples
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Palindromic members of A182478

A palindromic block factorion has decimal digits equal to their reversal.
Fixed digit lengths and fixed edge values give finite slices. The remaining
palindromic finiteness claims reduce to bounds on the leading value, the
trailing value, or the digit length.
-/

namespace A182478

/-- Members whose decimal digits form a palindrome. -/
def PalindromicMembers : Set ℕ :=
  { n | n ∈ seq ∧ digitReversal n = n }

/-- The claim that only finitely many members are palindromes. -/
def PalindromicMembersFinite : Prop :=
  PalindromicMembers.Finite

/-- Palindromic members of digit length `D`. -/
def PalindromicMembersOfLength (D : ℕ) : Set ℕ :=
  { n | n ∈ PalindromicMembers ∧ digitLength n = D }

/-- Palindromic leading-largest members of leading value `M`. -/
def PalindromicLeadingLargestWithValue (M : ℕ) : Set ℕ :=
  { n | n ∈ LeadingLargestWithValue M ∧ digitReversal n = n }

/-- Palindromic trailing-largest members of trailing value `T`. -/
def PalindromicTrailingLargestWithValue (T : ℕ) : Set ℕ :=
  { n | n ∈ TrailingLargestWithValue T ∧ digitReversal n = n }

theorem member_ne_zero {n : ℕ} (h : IsMember n) : n ≠ 0 := by
  intro hz
  obtain ⟨bs, hT, _⟩ := h
  have hb : ∀ c ∈ bs, c ≠ [] := fun c hc => (hT.2.1 c hc).1
  have hne : bs.flatten ≠ [] := by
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
  exact hne (hT.2.2.trans this)

theorem palindromicMember_ne_zero {n : ℕ} (hn : n ∈ PalindromicMembers) : n ≠ 0 :=
  member_ne_zero hn.1

theorem palindrome_digits {n : ℕ} (hn : n ≠ 0) (hpal : digitReversal n = n) :
    decimalDigits n = (decimalDigits n).reverse := by
  have hmod := mod_ne_zero_of_digitReversal_eq hn hpal
  have hdig := decimalDigits_digitReversal hn hmod
  simpa [hpal] using hdig

theorem palindrome_first_eq_last {n : ℕ} (hn : n ≠ 0) (hpal : digitReversal n = n) :
    ∀ hne : decimalDigits n ≠ [],
      (decimalDigits n).head hne = (decimalDigits n).getLast hne := by
  intro hne
  have hrev := palindrome_digits hn hpal
  have hhead : (decimalDigits n).head? = some ((decimalDigits n).head hne) :=
    List.head?_eq_some_head hne
  have hlast : (decimalDigits n).reverse.head? = some ((decimalDigits n).getLast hne) := by
    rw [List.head?_reverse, List.getLast?_eq_some_getLast hne]
  have hsame : (decimalDigits n).head? = (decimalDigits n).reverse.head? := by
    rw [← hrev]
  rw [hhead, hlast] at hsame
  exact Option.some.inj hsame

theorem last_digit_eq_mod10 {n : ℕ} (hn : n ≠ 0) :
    ∀ hne : decimalDigits n ≠ [], (decimalDigits n).getLast hne = n % 10 := by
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

theorem palindromic_first_digit_eq_smallFactorialSum {n : ℕ} {bs : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hS : truncationSum bs = n) :
    ∀ hne : decimalDigits n ≠ [],
      (decimalDigits n).head hne = smallFactorialSum bs % 10 := by
  intro hne
  have hn := palindromicMember_ne_zero hmem
  have hfirst := palindrome_first_eq_last hn hmem.2 hne
  have hlast := last_digit_eq_mod10 hn hne
  have hsmall := member_mod10_eq_smallFactorialSum hS
  rw [hfirst, hlast, hsmall]

theorem palindrome_suffix_eq_reverse_prefix {n k : ℕ}
    (hpal : decimalDigits n = (decimalDigits n).reverse)
    (_hk : k ≤ digitLength n) :
    (decimalDigits n).drop (digitLength n - k) =
      ((decimalDigits n).take k).reverse := by
  have hrevtake := List.reverse_take (l := decimalDigits n) (i := k)
  have hdrop' : (decimalDigits n).drop (digitLength n - k) =
      (decimalDigits n).reverse.drop ((decimalDigits n).length - k) := by
    have hstep : (decimalDigits n).drop (digitLength n - k) =
        (decimalDigits n).reverse.drop (digitLength n - k) :=
      congrArg (fun l => l.drop (digitLength n - k)) hpal
    simpa [digitLength] using hstep
  rw [hdrop', ← hrevtake]

theorem palindromic_last_two_digits_reverse_first_two {n : ℕ}
    (hn : n ≠ 0) (hpal : digitReversal n = n) (hD : 2 ≤ digitLength n) :
    (decimalDigits n).drop (digitLength n - 2) =
      ((decimalDigits n).take 2).reverse :=
  palindrome_suffix_eq_reverse_prefix (palindrome_digits hn hpal) hD

theorem palindromic_mod100_eq_lowFactorialSum {n : ℕ} {bs : List (List ℕ)}
    (_hmem : n ∈ PalindromicMembers)
    (hS : truncationSum bs = n) :
    n % 100 = lowFactorialSum bs % 100 :=
  member_mod100_eq_lowFactorialSum hS

theorem palindromicMembersOfLength_finite (D : ℕ) :
    (PalindromicMembersOfLength D).Finite := by
  refine Set.Finite.subset (Set.finite_le_nat (10 ^ D)) ?_
  intro n hn
  have hlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have : n < 10 ^ D := by simpa [hn.2] using hlt
  exact Nat.le_of_lt this

theorem decimalDigits_of_lt_ten {n : ℕ} (hn : n ≠ 0) (hlt : n < 10) :
    decimalDigits n = [n] := by
  have hdigits : Nat.digits 10 n = [n] := by
    have hdef : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) := by
      simpa using Nat.digits_def' (b := 10) (n := n) (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)
    have hmod : n % 10 = n := Nat.mod_eq_of_lt hlt
    have hdiv : n / 10 = 0 := Nat.div_eq_of_lt hlt
    simp [hdef, hmod, hdiv]
  simp [decimalDigits, hdigits]

theorem digitLength_eq_one_lt_ten {n : ℕ} (hD : digitLength n = 1) : n < 10 := by
  have hlen : (Nat.digits 10 n).length = 1 := by
    simpa [digitLength, decimalDigits, List.length_reverse] using hD
  have : n < 10 ^ (Nat.digits 10 n).length :=
    Nat.lt_base_pow_length_digits (b := 10) (m := n) (by decide)
  simpa [hlen] using this

theorem truncation_of_digitLength_one {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hD : digitLength n = 1) :
    ∃ d, bs = [[d]] ∧ d = n := by
  have hn : n ≠ 0 := by
    intro hz
    have : digitLength n = 0 := by simp [hz, digitLength, decimalDigits]
    omega
  have hlt := digitLength_eq_one_lt_ten hD
  have hdig := decimalDigits_of_lt_ten hn hlt
  have hflat : bs.flatten = [n] := hT.2.2.trans hdig
  have hlen : bs.flatten.length = 1 := by simp [hflat]
  cases bs with
  | nil => exact (hT.1 rfl).elim
  | cons b rest =>
    have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
    have hbpos : 1 ≤ b.length := List.length_pos_iff.mpr hbne
    have hsumlen : b.length + rest.flatten.length = 1 := by
      simpa [List.flatten_cons, List.length_append] using hlen
    have hblen : b.length = 1 := by omega
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons c cs =>
        have hc : c ≠ [] := (hT.2.1 c (by simp)).1
        have hcpos : 1 ≤ c.length := List.length_pos_iff.mpr hc
        have hzero : c.length + cs.flatten.length = 0 := by
          have hrestlen : (c :: cs).flatten.length = 0 := by omega
          simpa [List.flatten_cons, List.length_append] using hrestlen
        omega
    subst hrest
    have hb : b = [n] := by
      simpa using hflat
    refine ⟨n, ?_, rfl⟩
    simp [hb]

theorem factorial_ne_self_of_digit {d : ℕ} (hd : d < 10) (h : Nat.factorial d = d) :
    d = 1 ∨ d = 2 := by
  interval_cases d <;> simp [Nat.factorial] at h <;> omega

theorem palindromic_digitLength_one_eq_one_or_two {n : ℕ}
    (hn : n ∈ PalindromicMembersOfLength 1) : n = 1 ∨ n = 2 := by
  obtain ⟨hmem, hD⟩ := hn
  obtain ⟨bs, hT, hS⟩ := hmem.1
  obtain ⟨d, hbs, hd⟩ := truncation_of_digitLength_one hT hD
  subst hbs
  have hfac : Nat.factorial d = n := by
    simpa [truncationSum, blockFactorial, blockValue] using hS
  have hlt : n < 10 := digitLength_eq_one_lt_ten hD
  have : Nat.factorial n = n := by simpa [hd] using hfac
  have := factorial_ne_self_of_digit hlt this
  simpa using this

theorem digitReversal_one : digitReversal 1 = 1 := by
  decide

theorem digitReversal_two : digitReversal 2 = 2 := by
  decide

theorem digitLength_one : digitLength 1 = 1 := by
  decide

theorem digitLength_two : digitLength 2 = 1 := by
  decide

theorem palindromicMembersOfLength_one :
    PalindromicMembersOfLength 1 = {1, 2} := by
  ext n
  constructor
  · intro hn
    have := palindromic_digitLength_one_eq_one_or_two hn
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  · intro hn
    simp [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    rcases hn with rfl | rfl
    · exact ⟨⟨mem_one, digitReversal_one⟩, digitLength_one⟩
    · exact ⟨⟨mem_two, digitReversal_two⟩, digitLength_two⟩

theorem palindromicMembersOfLength_one_finite :
    (PalindromicMembersOfLength 1).Finite :=
  palindromicMembersOfLength_finite 1

theorem two_digit_palindrome_form {n : ℕ} (hn : n ≠ 0)
    (hpal : digitReversal n = n) (hD : digitLength n = 2) :
    ∃ a, decimalDigits n = [a, a] ∧ n = 11 * a ∧ 1 ≤ a ∧ a ≤ 9 := by
  have hrev := palindrome_digits hn hpal
  have hlen : (decimalDigits n).length = 2 := hD
  match hds : decimalDigits n with
  | [] =>
    simp [hds] at hlen
  | [a] =>
    simp [hds] at hlen
  | a :: b :: rest =>
    have hrest : rest = [] := by
      have : rest.length + 2 = 2 := by
        simpa [hds] using hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hab : a = b := by
      have : [a, b] = [b, a] := by
        simpa [hds] using hrev
      have hheads := congrArg List.head? this
      simp at hheads
      exact hheads
    subst hab
    have ha0 : a ≠ 0 := by
      obtain ⟨d, ds, hdigits, hd⟩ := first_digit_ne_zero hn
      have : d = a := by
        have : d :: ds = [a, a] := hdigits.symm.trans hds
        simpa using (List.cons.inj this).1
      simpa [this] using hd
    have halt : a < 10 := decimalDigits_lt (n := n) (by simp [hds])
    have hval : n = Nat.ofDigits 10 [a, a].reverse := by
      have := ofDigits_decimalDigits n
      simpa [hds] using this.symm
    have hnval : n = a + 10 * a := by
      simpa [Nat.ofDigits] using hval
    refine ⟨a, ?_, ?_, Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha0), Nat.le_pred_of_lt halt⟩
    · rfl
    · omega

theorem length_sum_blocks (bs : List (List ℕ)) :
    bs.flatten.length = (bs.map List.length).sum := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    simp [List.flatten_cons, List.length_append, ih]

theorem two_digit_partition {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hD : digitLength n = 2) :
    (∃ b, bs = [b] ∧ b.length = 2) ∨
      (∃ b c, bs = [b, c] ∧ b.length = 1 ∧ c.length = 1) := by
  have hlen : bs.flatten.length = 2 := by
    simpa [hT.2.2, digitLength] using hD
  have hsum : (bs.map List.length).sum = 2 := by
    rw [← length_sum_blocks, hlen]
  cases bs with
  | nil => exact (hT.1 rfl).elim
  | cons b rest =>
    have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
    have hbpos : 1 ≤ b.length := List.length_pos_iff.mpr hbne
    cases rest with
    | nil =>
      left
      refine ⟨b, rfl, ?_⟩
      simpa using hsum
    | cons c rest2 =>
      have hcne : c ≠ [] := (hT.2.1 c (by simp)).1
      have hcpos : 1 ≤ c.length := List.length_pos_iff.mpr hcne
      cases rest2 with
      | nil =>
        right
        have hbc : b.length + c.length = 2 := by
          simpa using hsum
        refine ⟨b, c, rfl, ?_, ?_⟩ <;> omega
      | cons d rest3 =>
        have hdne : d ≠ [] := (hT.2.1 d (by simp)).1
        have hdpos : 1 ≤ d.length := List.length_pos_iff.mpr hdne
        have hle : b.length + c.length + d.length ≤
            b.length + (c.length + (d.length + (rest3.map List.length).sum)) := by
          omega
        have hsum3 : b.length + (c.length + (d.length + (rest3.map List.length).sum)) = 2 := by
          simpa using hsum
        omega

theorem factorial_ne_self_of_two_digit {n : ℕ} (hge : 10 ≤ n) :
    Nat.factorial n ≠ n := by
  have h3 : 3 ≤ n := by omega
  exact Nat.ne_of_gt (Nat.lt_factorial_self h3)

theorem two_mul_factorial_ne_eleven_mul {a : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) :
    2 * Nat.factorial a ≠ 11 * a := by
  interval_cases a <;> decide

theorem no_two_digit_palindromic_member {n : ℕ}
    (hn : n ∈ PalindromicMembersOfLength 2) : False := by
  obtain ⟨hmem, hD⟩ := hn
  have hn0 := palindromicMember_ne_zero hmem
  obtain ⟨a, hdig, hnval, ha1, ha9⟩ := two_digit_palindrome_form hn0 hmem.2 hD
  obtain ⟨bs, hT, hS⟩ := hmem.1
  rcases two_digit_partition hT hD with ⟨b, hbs, hblen⟩ | ⟨b, c, hbs, hblen, hclen⟩
  · subst hbs
    have hb : b = decimalDigits n := by
      simpa using hT.2.2
    have hval : blockValue b = n := by
      have : blockValue (decimalDigits n) = n := by
        simp [blockValue, ofDigits_decimalDigits]
      simpa [hb] using this
    have hfac : Nat.factorial n = n := by
      simpa [truncationSum, blockFactorial, hval] using hS
    have hge : 10 ≤ n := by
      have : n = 11 * a := hnval
      omega
    exact factorial_ne_self_of_two_digit hge hfac
  · subst hbs
    have hflat : b ++ c = decimalDigits n := by
      simpa using hT.2.2
    have hb : b = [a] := by
      have : b = (decimalDigits n).take 1 := by
        have : (b ++ c).take b.length = b := by simp
        simpa [hflat, hblen] using this.symm
      simpa [hdig] using this
    have hc : c = [a] := by
      have : c = (decimalDigits n).drop 1 := by
        have : (b ++ c).drop b.length = c := by simp
        simpa [hflat, hblen] using this.symm
      simpa [hdig] using this
    have hbval : blockValue b = a := by
      simp [hb, blockValue]
    have hcval : blockValue c = a := by
      simp [hc, blockValue]
    have hsum : Nat.factorial a + Nat.factorial a = n := by
      simpa [truncationSum, blockFactorial, hbval, hcval] using hS
    have : 2 * Nat.factorial a = 11 * a := by
      omega
    exact two_mul_factorial_ne_eleven_mul ha1 ha9 this

theorem palindromicMembersOfLength_two_empty :
    PalindromicMembersOfLength 2 = ∅ := by
  ext n
  constructor
  · intro hn
    exact (no_two_digit_palindromic_member hn).elim
  · intro h
    exact h.elim

theorem palindromicMembersOfLength_two_finite :
    (PalindromicMembersOfLength 2).Finite :=
  palindromicMembersOfLength_finite 2

theorem palindromicLeadingWithValue_finite (M : ℕ) :
    (PalindromicLeadingLargestWithValue M).Finite :=
  (leadingLargestWithValue_finite M).subset fun _ hn => hn.1

theorem palindromicTrailingWithValue_finite (T : ℕ) :
    (PalindromicTrailingLargestWithValue T).Finite :=
  (trailingLargestWithValue_finite T).subset fun _ hn => hn.1

theorem palindromicLeading_finite_of_value_le (B : ℕ) :
    { n | n ∈ PalindromicLeadingLargestMembers ∧
        ∃ M, M ≤ B ∧ n ∈ LeadingLargestWithValue M }.Finite := by
  let slices : Set ℕ :=
    ⋃ M ∈ (Finset.range (B + 1) : Set ℕ), PalindromicLeadingLargestWithValue M
  have hsub :
      { n | n ∈ PalindromicLeadingLargestMembers ∧
          ∃ M, M ≤ B ∧ n ∈ LeadingLargestWithValue M } ⊆ slices := by
    intro n hn
    obtain ⟨hpal, M, hMB, hM⟩ := hn
    refine Set.mem_iUnion.2 ⟨M, Set.mem_iUnion.2 ⟨?_, ⟨hM, hpal.2⟩⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hMB))
  have hfin : slices.Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ =>
      palindromicLeadingWithValue_finite _
  exact hfin.subset hsub

theorem palindromicTrailing_finite_of_value_le (B : ℕ) :
    { n | n ∈ PalindromicTrailingLargestMembers ∧
        ∃ T, T ≤ B ∧ n ∈ TrailingLargestWithValue T }.Finite := by
  let slices : Set ℕ :=
    ⋃ T ∈ (Finset.range (B + 1) : Set ℕ), PalindromicTrailingLargestWithValue T
  have hsub :
      { n | n ∈ PalindromicTrailingLargestMembers ∧
          ∃ T, T ≤ B ∧ n ∈ TrailingLargestWithValue T } ⊆ slices := by
    intro n hn
    obtain ⟨hpal, T, hTB, hT⟩ := hn
    refine Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨?_, ⟨hT, hpal.2⟩⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hTB))
  have hfin : slices.Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ =>
      palindromicTrailingWithValue_finite _
  exact hfin.subset hsub

def SingleBlockPalindromicMembers : Set ℕ :=
  { n | n ∈ SingleBlockMembers ∧ digitReversal n = n }

theorem singleBlockPalindromic_finite : SingleBlockPalindromicMembers.Finite :=
  singleBlockMembers_finite.subset fun _ hn => hn.1

end A182478
