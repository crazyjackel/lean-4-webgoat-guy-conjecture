import Project.Workspace.Palindromic.Leading
import Project.Workspace.Factorion.OneDigit

/-!
# Palindromic Trailing
-/

namespace A182478

theorem trailing_length_ge_digitLength_of_palindrome {n : ℕ}
    {init : List (List ℕ)} {b : List ℕ}
    (_hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (init ++ [b]))
    (hv : blockValue b ≠ 0) :
    digitLength (blockValue b) ≤ b.length :=
  trailing_block_length_ge_digitLength_of_truncation hT hv

theorem trailing_length_le_digitLength {n : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b])) :
    b.length ≤ digitLength n := by
  have hflat : init.flatten ++ b = decimalDigits n := by
    simpa using hT.2.2
  have : b.length ≤ (init.flatten ++ b).length := by simp
  simpa [hflat, digitLength] using this

theorem palindromic_trailing_length_le_two_mul_sq {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    {init : List (List ℕ)} {c : List ℕ}
    (hmem : n ∈ LeadingLargestWithValue M)
    (hM : 1 ≤ M)
    (_hpal : digitReversal n = n)
    (_hlead : IsTruncation n (b :: rest))
    (htrail : IsTruncation n (init ++ [c])) :
    c.length ≤ 2 * M ^ 2 + 2 :=
  le_trans (trailing_length_le_digitLength htrail)
    (digitLength_le_two_mul_sq hmem hM)

theorem leading_value_le_two_of_whole_block {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hwhole : rest = []) :
    M ≤ 2 := by
  have hlen : digitLength n = digitLength M := by
    subst hwhole
    have hflat : b = decimalDigits n := by
      simpa using hT.2.2
    have hb : b.length = digitLength M :=
      leading_block_length_eq_digitLength hT hn hval
    calc
      digitLength n = (decimalDigits n).length := rfl
      _ = b.length := by rw [hflat]
      _ = digitLength M := hb
  exact leading_value_le_two_of_single_block hT hS hn hval hlen

theorem leading_value_le_two_of_digitLength_eq {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (heq : digitLength M = digitLength n) :
    M ≤ 2 :=
  leading_value_le_two_of_single_block hT hS hn hval heq.symm

theorem palindromic_trailing_mod10_eq_first_digit_of_leading {n M T : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    {init : List (List ℕ)} {c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hlead : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (htrail : IsTruncation n (init ++ [c]))
    (hTval : blockValue c = T) :
    ∀ hMne : decimalDigits M ≠ [],
      T % 10 = (decimalDigits M).head hMne := by
  intro hMne
  have hlast := trailing_last_digit_eq htrail
  have hfirst := palindromic_last_digit_eq_first_digit_of_leading hmem hlead hval hMne
  simpa [hTval] using hlast.trans hfirst

theorem palindromic_suffix_block_value_eq_digitReversal {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M) :
    blockValue ((decimalDigits n).drop (digitLength n - digitLength M)) =
      digitReversal M := by
  rw [palindromic_suffix_eq_reverse_leading hmem hT hval]
  exact suffix_value_eq_digitReversal

theorem suffix_value_eq_digitReversal_of_palindromic_leading {n M : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hT : IsTruncation n (b :: rest))
    (hval : blockValue b = M) :
    n % 10 ^ digitLength M = digitReversal M := by
  have hn := palindromicMember_ne_zero hmem
  have hlen : b.length = digitLength M :=
    leading_block_length_eq_digitLength hT hn hval
  have hle : digitLength M ≤ digitLength n :=
    digitLength_leading_le hT hn hval
  have hsuf := palindromic_suffix_eq_reverse_leading hmem hT hval
  have htake : (Nat.digits 10 n).take (digitLength M) = decimalDigits M := by
    have hrev : ((decimalDigits n).drop (digitLength n - digitLength M)).reverse =
        (Nat.digits 10 n).take (digitLength M) := by
      rw [List.reverse_drop]
      have hlenDigits : (Nat.digits 10 n).length = digitLength n := by
        simp [digitLength, decimalDigits, List.length_reverse]
      have hsub : (Nat.digits 10 n).length - (digitLength n - digitLength M) =
          digitLength M := by
        rw [hlenDigits]
        exact Nat.sub_sub_self hle
      simp [decimalDigits, hsub]
    rw [← hrev, hsuf, List.reverse_reverse]
  have hmodpow : n % 10 ^ digitLength M =
      Nat.ofDigits 10 ((Nat.digits 10 n).take (digitLength M)) :=
    Nat.self_mod_pow_eq_ofDigits_take (digitLength M) n (by decide)
  rw [hmodpow, htake]
  rfl

theorem trailing_mod_eq_suffix_of_length_ge {n T M : ℕ}
    {init : List (List ℕ)} {c : List ℕ}
    (htrail : IsTruncation n (init ++ [c]))
    (hTval : blockValue c = T)
    (hlen : digitLength M ≤ c.length) :
    T % 10 ^ digitLength M = n % 10 ^ digitLength M := by
  have hmod := trailing_mod_pow_eq htrail hlen
  simpa [hTval] using hmod

theorem trailing_mod_eq_digitReversal_of_length_ge {n M T : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    {init : List (List ℕ)} {c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hlead : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (htrail : IsTruncation n (init ++ [c]))
    (hTval : blockValue c = T)
    (hlen : digitLength M ≤ c.length) :
    T % 10 ^ digitLength M = digitReversal M := by
  have hmod := trailing_mod_eq_suffix_of_length_ge htrail hTval hlen
  have hsuf := suffix_value_eq_digitReversal_of_palindromic_leading hmem hlead hval
  exact hmod.trans hsuf

theorem digitReversal_lt_pow {M : ℕ} :
    digitReversal M < 10 ^ digitLength M := by
  have hlt : ∀ d ∈ decimalDigits M, d < 10 := fun d hd => decimalDigits_lt hd
  simpa [digitReversal, digitLength] using
    Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hlt

theorem trailing_ge_digitReversal_of_length_ge {n M T : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    {init : List (List ℕ)} {c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hlead : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (htrail : IsTruncation n (init ++ [c]))
    (hTval : blockValue c = T)
    (hlen : digitLength M ≤ c.length) :
    digitReversal M ≤ T := by
  have hmod := trailing_mod_eq_digitReversal_of_length_ge
    hmem hlead hval htrail hTval hlen
  have hle : T % 10 ^ digitLength M ≤ T := Nat.mod_le _ _
  simpa [hmod] using hle

theorem digitReversal_eq_self_of_digit_palindrome {M : ℕ}
    (hpal : (decimalDigits M).reverse = decimalDigits M) :
    digitReversal M = M := by
  have : Nat.ofDigits 10 (decimalDigits M).reverse = M := ofDigits_decimalDigits M
  simpa [digitReversal, hpal] using this

theorem trailing_ge_leading_of_digit_palindrome {n M T : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    {init : List (List ℕ)} {c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hlead : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (htrail : IsTruncation n (init ++ [c]))
    (hTval : blockValue c = T)
    (hlen : digitLength M ≤ c.length)
    (hpalM : (decimalDigits M).reverse = decimalDigits M) :
    M ≤ T := by
  have hge := trailing_ge_digitReversal_of_length_ge
    hmem hlead hval htrail hTval hlen
  simpa [digitReversal_eq_self_of_digit_palindrome hpalM] using hge

theorem trailing_value_eq_digitReversal_of_length_eq {n M T : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    {init : List (List ℕ)} {c : List ℕ}
    (hmem : n ∈ PalindromicMembers)
    (hlead : IsTruncation n (b :: rest))
    (hval : blockValue b = M)
    (htrail : IsTruncation n (init ++ [c]))
    (hTval : blockValue c = T)
    (hlen : c.length = digitLength M) :
    T = digitReversal M := by
  have hmod := trailing_mod_eq_digitReversal_of_length_ge
    hmem hlead hval htrail hTval (by omega)
  have hlt : T < 10 ^ c.length := by
    have hdigits : ∀ x ∈ c.reverse, x < 10 := by
      intro x hx
      exact (htrail.2.1 c (by simp)).2 x (List.mem_reverse.mp hx)
    have hvalLt : blockValue c < 10 ^ c.length := by
      simpa [blockValue] using
        Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits
    simpa [hTval] using hvalLt
  have hTeq : T % 10 ^ digitLength M = T := by
    have : T < 10 ^ digitLength M := by simpa [hlen] using hlt
    exact Nat.mod_eq_of_lt this
  exact hTeq.symm.trans hmod

/-- The trailing constraints relate `T` to `digitReversal M`. They do not by
themselves bound `M`. -/
def PalindromicTrailingRelatesToLeading : Prop :=
  ∀ n M T b rest init c,
    n ∈ PalindromicMembers →
    IsTruncation n (b :: rest) →
    blockValue b = M →
    IsTruncation n (init ++ [c]) →
    blockValue c = T →
    digitLength M ≤ c.length →
    digitReversal M ≤ T

theorem palindromicTrailingRelatesToLeading : PalindromicTrailingRelatesToLeading := by
  intro n M T b rest init c hmem hlead hval htrail hTval hlen
  exact trailing_ge_digitReversal_of_length_ge hmem hlead hval htrail hTval hlen

theorem palindromicSymmetric_leading_eq_digitReversal {n M : ℕ}
    {bs : List (List ℕ)}
    (hmem : n ∈ PalindromicMembers)
    (hpal : digitReversal n = n)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hL : LeadingIsLargest bs)
    (hsym : SymmetricBlockLengths bs)
    (hblocks : ∀ b ∈ bs, b.reverse = b)
    (hval : blockValue (bs.head hT.1) = M) :
    M = digitReversal M := by
  have hn : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  have hlenEq := first_length_eq_last_of_symmetric hT.1 hsym
  have hleadLen : (bs.head hT.1).length = digitLength M := by
    cases bs with
    | nil => exact (hT.1 rfl).elim
    | cons b rest =>
      have hb : blockValue b = M := by simpa using hval
      have hlen := leading_block_length_eq_digitLength hT hn hb
      simpa using hlen
  have hlastLen : (bs.getLast hT.1).length = digitLength M := by
    rw [← hlenEq, hleadLen]
  have hform : bs.dropLast ++ [bs.getLast hT.1] = bs :=
    List.dropLast_append_getLast hT.1
  have htrail : IsTruncation n (bs.dropLast ++ [bs.getLast hT.1]) := by
    simpa [hform] using hT
  have hlead : IsTruncation n (bs.head hT.1 :: bs.tail) := by
    cases bs with
    | nil => exact (hT.1 rfl).elim
    | cons b rest =>
      simpa using hT
  have hleadVal : blockValue (bs.head hT.1) = M := hval
  have hTval : blockValue (bs.getLast hT.1) = blockValue (bs.head hT.1) :=
    palindromicSymmetric_trailing_value_eq_leading hpal hT hS hL hsym hblocks
  have heq := trailing_value_eq_digitReversal_of_length_eq
    (T := blockValue (bs.getLast hT.1))
    hmem hlead hleadVal htrail rfl hlastLen
  exact hval.symm.trans (hTval.symm.trans heq)

theorem palindromic_single_block_leading_value_le_two {n M : ℕ} {b : List ℕ}
    (hT : IsTruncation n [b])
    (hS : truncationSum [b] = n)
    (hval : blockValue b = M) :
    M ≤ 2 := by
  have hn : n ≠ 0 := member_ne_zero ⟨[b], hT, hS⟩
  exact leading_value_le_two_of_whole_block (rest := []) hT hS hn hval rfl

theorem palindromicSymmetric_finite_of_leading_values_bounded
    (hB : ∃ B : ℕ, ∀ n ∈ PalindromicSymmetricLeadingMembers,
      ∃ M, M ≤ B ∧ n ∈ LeadingLargestWithValue M) :
    PalindromicSymmetricLeadingMembers.Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicLeading_finite_of_value_le B).subset ?_
  intro n hn
  have hlead : n ∈ PalindromicLeadingLargestMembers := by
    obtain ⟨hpal, bs, hT, hS, hL, _, _⟩ := hn
    exact ⟨⟨bs, hT, hS, hL⟩, hpal⟩
  obtain ⟨M, hMB, hM⟩ := hB n hn
  exact ⟨hlead, M, hMB, hM⟩

theorem palindromicSymmetric_finite_of_trailing_bound
    (hB : PalindromicTrailingValueBounded) :
    PalindromicSymmetricLeadingMembers.Finite := by
  obtain ⟨B, hB⟩ := palindromicSymmetric_leading_bound_of_trailing_bound hB
  refine (palindromicLeading_finite_of_value_le B).subset ?_
  intro n hn
  have hlead : n ∈ PalindromicLeadingLargestMembers := by
    obtain ⟨hpal, bs, hT, hS, hL, _, _⟩ := hn
    exact ⟨⟨bs, hT, hS, hL⟩, hpal⟩
  obtain ⟨M, hMB, hM⟩ := hB n hn
  exact ⟨hlead, M, hMB, hM⟩

/-- Every block has length at most `L`. -/
def BlocksOfLengthAtMost (L : ℕ) (bs : List (List ℕ)) : Prop :=
  ∀ b ∈ bs, b.length ≤ L

theorem blockValue_lt_pow_of_length_le {b : List ℕ} {L : ℕ}
    (hb : IsBlock b) (hlen : b.length ≤ L) :
    blockValue b < 10 ^ L := by
  have hdigits : ∀ x ∈ b.reverse, x < 10 := by
    intro x hx
    exact hb.2 x (List.mem_reverse.mp hx)
  have hlt : blockValue b < 10 ^ b.length := by
    simpa [blockValue] using
      Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits
  have hpow : 10 ^ b.length ≤ 10 ^ L :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hlen
  exact lt_of_lt_of_le hlt hpow

theorem blockFactorial_le_of_length_le {b : List ℕ} {L : ℕ}
    (hb : IsBlock b) (hlen : b.length ≤ L) :
    blockFactorial b ≤ Nat.factorial (10 ^ L - 1) := by
  have hlt := blockValue_lt_pow_of_length_le hb hlen
  have hle : blockValue b ≤ 10 ^ L - 1 := Nat.le_pred_of_lt hlt
  simpa [blockFactorial] using Nat.factorial_le hle

theorem boundedBlockLength_sum_le {n L : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hL : BlocksOfLengthAtMost L bs) :
    n ≤ digitLength n * Nat.factorial (10 ^ L - 1) := by
  have hle : ∀ c ∈ bs, blockFactorial c ≤ Nat.factorial (10 ^ L - 1) := by
    intro c hc
    exact blockFactorial_le_of_length_le (hT.2.1 c hc) (hL c hc)
  have hsum : truncationSum bs ≤ bs.length * Nat.factorial (10 ^ L - 1) :=
    sum_map_le_length_mul bs blockFactorial (Nat.factorial (10 ^ L - 1)) hle
  have hk : bs.length ≤ digitLength n := blocks_length_le_digits hT
  have hnle : n ≤ bs.length * Nat.factorial (10 ^ L - 1) := by
    simpa [hS] using hsum
  exact le_trans hnle (Nat.mul_le_mul_right _ hk)

theorem digitLength_lt_of_boundedBlockLength {n L : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hL : BlocksOfLengthAtMost L bs) (hn : n ≠ 0) :
    digitLength n < digitBound (Nat.factorial (10 ^ L - 1)) := by
  have hle := boundedBlockLength_sum_le hT hS hL
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn
  by_contra hge
  have hge' : digitBound (Nat.factorial (10 ^ L - 1)) ≤ digitLength n :=
    Nat.le_of_not_gt hge
  have hlt : digitLength n * Nat.factorial (10 ^ L - 1) <
      10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge (Nat.factorial (10 ^ L - 1)) _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

/-- Members that have a witnessing truncation whose blocks have length at most `L`. -/
def BoundedBlockLengthMembers (L : ℕ) : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ BlocksOfLengthAtMost L bs }

theorem boundedBlockLengthMembers_finite (L : ℕ) :
    (BoundedBlockLengthMembers L).Finite := by
  refine Set.Finite.subset
    (Set.finite_le_nat (10 ^ digitBound (Nat.factorial (10 ^ L - 1)))) ?_
  intro n hn
  obtain ⟨bs, hT, hS, hL⟩ := hn
  have hn0 : n ≠ 0 := member_ne_zero ⟨bs, hT, hS⟩
  have hDlt : digitLength n < digitBound (Nat.factorial (10 ^ L - 1)) :=
    digitLength_lt_of_boundedBlockLength hT hS hL hn0
  have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
  have hmono : 10 ^ digitLength n ≤
      10 ^ digitBound (Nat.factorial (10 ^ L - 1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hDlt)
  exact Nat.le_of_lt (lt_of_lt_of_le hnlt hmono)

/-- Palindromic members that have a witness whose blocks have length at most `L`. -/
def PalindromicBoundedBlockLengthMembers (L : ℕ) : Set ℕ :=
  { n | n ∈ BoundedBlockLengthMembers L ∧ digitReversal n = n }

theorem palindromicBoundedBlockLengthMembers_finite (L : ℕ) :
    (PalindromicBoundedBlockLengthMembers L).Finite :=
  (boundedBlockLengthMembers_finite L).subset fun _ hn => hn.1

theorem leading_value_lt_pow_of_bounded_block_length {n M L : ℕ}
    {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hbound : BlocksOfLengthAtMost L (b :: rest))
    (hval : blockValue b = M) :
    M < 10 ^ L := by
  have hlt := blockValue_lt_pow_of_length_le (hT.2.1 b (by simp)) (hbound b (by simp))
  simpa [hval] using hlt

/-- Bounded block length bounds the leading value of that witness. It does not
bound the leading value of an arbitrary palindromic leading-largest witness. -/
def BoundedBlockLengthBoundsLeadingValue : Prop :=
  ∀ n M L b rest,
    IsTruncation n (b :: rest) →
    BlocksOfLengthAtMost L (b :: rest) →
    blockValue b = M →
    M < 10 ^ L

theorem boundedBlockLengthBoundsLeadingValue :
    BoundedBlockLengthBoundsLeadingValue := by
  intro n M L b rest hT hbound hval
  exact leading_value_lt_pow_of_bounded_block_length hT hbound hval

end A182478
