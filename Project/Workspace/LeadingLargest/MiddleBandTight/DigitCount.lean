import Project.Workspace.LeadingLargest.MiddleBandTight.Basic

/-!
# Digit counts for the leading-value `13` case

Digit-count and length lemmas used by the leading-value `13` exclusion.
-/

namespace A182478

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-- Count occurrences of one decimal digit. -/
def digitCount (d : ℕ) (c : List ℕ) : ℕ :=
  (c.filter fun x => decide (x = d)).length

theorem digitCount_append (d : ℕ) (a b : List ℕ) :
    digitCount d (a ++ b) = digitCount d a + digitCount d b := by
  simp [digitCount, List.filter_append]

theorem digitCount_flatten (d : ℕ) (bs : List (List ℕ)) :
    digitCount d bs.flatten = (bs.map (digitCount d)).sum := by
  induction bs with
  | nil => simp [digitCount]
  | cons c cs ih =>
    simp [List.flatten_cons, digitCount_append, ih]

theorem digitCount_replicate_zero (d z : ℕ) (hd : d ≠ 0) :
    digitCount d (List.replicate z 0) = 0 := by
  induction z with
  | zero => simp [digitCount]
  | succ z ih =>
    simp [List.replicate_succ, digitCount, hd.symm]

theorem blockValue_cons_zero (c : List ℕ) :
    blockValue (0 :: c) = blockValue c := by
  simp [blockValue, List.reverse_cons, Nat.ofDigits_append]

theorem blockValue_replicate_zero_append (z : ℕ) (c : List ℕ) :
    blockValue (List.replicate z 0 ++ c) = blockValue c := by
  induction z with
  | zero => simp
  | succ z ih =>
    simp [List.replicate_succ, blockValue_cons_zero, ih]

theorem blockValue_eq_zero_of_all_zero {c : List ℕ}
    (h : ∀ x ∈ c, x = 0) : blockValue c = 0 := by
  induction c with
  | nil => simp [blockValue]
  | cons d ds ih =>
    have hd : d = 0 := h d (by simp)
    have hds : ∀ x ∈ ds, x = 0 := fun x hx => h x (by simp [hx])
    subst hd
    simpa [blockValue_cons_zero] using ih hds

/-- Number of leading zero digits. -/
def leadingZeroCount : List ℕ → ℕ
  | [] => 0
  | d :: ds => if d = 0 then leadingZeroCount ds + 1 else 0

/-- Digits after the leading zeros. -/
def dropLeadingZeros : List ℕ → List ℕ
  | [] => []
  | d :: ds => if d = 0 then dropLeadingZeros ds else d :: ds

theorem leadingZeros_eq_replicate_append (c : List ℕ) :
    c = List.replicate (leadingZeroCount c) 0 ++ dropLeadingZeros c := by
  induction c with
  | nil => simp [leadingZeroCount, dropLeadingZeros]
  | cons d ds ih =>
    by_cases hd : d = 0
    · subst hd
      change 0 :: ds =
        List.replicate (leadingZeroCount ds + 1) 0 ++ dropLeadingZeros ds
      rw [List.replicate_succ, List.cons_append, ← ih]
    · simp [leadingZeroCount, dropLeadingZeros, hd]

theorem dropLeadingZeros_head_ne_zero {c : List ℕ}
    (hne : dropLeadingZeros c ≠ []) :
    ∃ d ds, dropLeadingZeros c = d :: ds ∧ d ≠ 0 := by
  induction c with
  | nil => simp [dropLeadingZeros] at hne
  | cons d ds ih =>
    by_cases hd : d = 0
    · subst hd
      have hne' : dropLeadingZeros ds ≠ [] := by
        simpa [dropLeadingZeros] using hne
      simpa [dropLeadingZeros] using ih hne'
    · refine ⟨d, ds, ?_, hd⟩
      simp [dropLeadingZeros, hd]

theorem block_eq_decimalDigits_of_head_ne_zero {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10)
    (hhead : ∃ d ds, c = d :: ds ∧ d ≠ 0) :
    c = decimalDigits (blockValue c) := by
  obtain ⟨d, ds, hc, hd⟩ := hhead
  have hlt : ∀ x ∈ c.reverse, x < 10 := by
    intro x hx
    exact hdigits x (by simpa using hx)
  have hlast : ∀ hne : c.reverse ≠ [], c.reverse.getLast hne ≠ 0 := by
    intro hne
    have : c.reverse.getLast hne = d := by
      subst hc
      simp
    simpa [this] using hd
  have hdigits' : Nat.digits 10 (Nat.ofDigits 10 c.reverse) = c.reverse :=
    Nat.digits_ofDigits 10 (by decide) c.reverse hlt hlast
  change c = (Nat.digits 10 (blockValue c)).reverse
  rw [show blockValue c = Nat.ofDigits 10 c.reverse from rfl, hdigits', List.reverse_reverse]

/-- A nonzero block is leading zeros followed by the canonical digits of its value. -/
theorem block_eq_zeros_append_decimalDigits {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10)
    (hv : blockValue c ≠ 0) :
    ∃ z, c = List.replicate z 0 ++ decimalDigits (blockValue c) := by
  have hc' : c = List.replicate (leadingZeroCount c) 0 ++ dropLeadingZeros c :=
    leadingZeros_eq_replicate_append c
  have hval : blockValue (dropLeadingZeros c) = blockValue c := by
    have hrep := blockValue_replicate_zero_append (leadingZeroCount c) (dropLeadingZeros c)
    exact hrep.symm.trans (congrArg blockValue hc'.symm)
  have hc'ne : dropLeadingZeros c ≠ [] := by
    intro hnil
    have hall : ∀ x ∈ c, x = 0 := by
      intro x hx
      have hrep : c = List.replicate (leadingZeroCount c) 0 :=
        hc'.trans (by rw [hnil, List.append_nil])
      have hx' : x ∈ List.replicate (leadingZeroCount c) 0 :=
        hrep ▸ hx
      exact List.eq_of_mem_replicate hx'
    exact hv (blockValue_eq_zero_of_all_zero hall)
  have hhead := dropLeadingZeros_head_ne_zero hc'ne
  have hdigits' : ∀ x ∈ dropLeadingZeros c, x < 10 := by
    intro x hx
    have hmem : x ∈ c := by
      rw [hc']
      exact List.mem_append_right _ hx
    exact hdigits x hmem
  have heq := block_eq_decimalDigits_of_head_ne_zero hdigits' hhead
  refine ⟨leadingZeroCount c, ?_⟩
  calc
    c = List.replicate (leadingZeroCount c) 0 ++ dropLeadingZeros c := hc'
    _ = List.replicate (leadingZeroCount c) 0 ++
          decimalDigits (blockValue (dropLeadingZeros c)) :=
        congrArg (List.replicate (leadingZeroCount c) 0 ++ ·) heq
    _ = List.replicate (leadingZeroCount c) 0 ++ decimalDigits (blockValue c) :=
        congrArg (List.replicate (leadingZeroCount c) 0 ++ ·)
          (congrArg decimalDigits hval)

theorem decimalDigits_twelve : decimalDigits 12 = [1, 2] := by
  decide

theorem decimalDigits_thirteen : decimalDigits 13 = [1, 3] := by
  decide

theorem digitCount_one_of_twelve_or_thirteen {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10)
    (hv : blockValue c = 12 ∨ blockValue c = 13) :
    1 ≤ digitCount 1 c := by
  have hvne : blockValue c ≠ 0 := by
    rcases hv with h | h <;> omega
  obtain ⟨z, hz⟩ := block_eq_zeros_append_decimalDigits hdigits hvne
  have hcount : digitCount 1 c =
      digitCount 1 (decimalDigits (blockValue c)) := by
    conv_lhs => rw [hz]
    rw [digitCount_append, digitCount_replicate_zero 1 z (by decide)]
    simp
  rcases hv with h | h
  · rw [hcount, h, decimalDigits_twelve]
    decide
  · rw [hcount, h, decimalDigits_thirteen]
    decide

theorem digitCount_flatten_ge_twelve_thirteen {bs : List (List ℕ)}
    (hdigits : ∀ c ∈ bs, ∀ x ∈ c, x < 10) :
    ((bs.filter fun c => decide (blockValue c = 12 ∨ blockValue c = 13)).length) ≤
      digitCount 1 bs.flatten := by
  induction bs with
  | nil => simp [digitCount]
  | cons c cs ih =>
    have hcs : ∀ d ∈ cs, ∀ x ∈ d, x < 10 := fun d hd => hdigits d (by simp [hd])
    have ih' := ih hcs
    have hc : ∀ x ∈ c, x < 10 := hdigits c (by simp)
    by_cases hv : blockValue c = 12 ∨ blockValue c = 13
    · have hfilter :
          ((c :: cs).filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13)) =
            c :: cs.filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13) := by
        simp [hv]
      rw [hfilter, List.length_cons, List.flatten_cons, digitCount_append]
      have hone := digitCount_one_of_twelve_or_thirteen hc hv
      have := Nat.add_le_add ih' hone
      simpa [Nat.add_comm] using this
    · have hfilter :
          ((c :: cs).filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13)) =
            cs.filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13) := by
        simp [hv]
      rw [hfilter, List.flatten_cons, digitCount_append]
      exact le_trans ih' (Nat.le_add_left _ _)

theorem blockValue_le_nine_of_length_one {c : List ℕ}
    (hlen : c.length = 1) (hdigits : ∀ x ∈ c, x < 10) :
    blockValue c ≤ 9 := by
  have hc : c = [blockValue c] := eq_singleton_of_length_one hlen
  have hlt : blockValue c < 10 := by
    have hmem : blockValue c ∈ c := by
      rw [hc]
      exact List.mem_singleton.mpr rfl
    exact hdigits _ hmem
  omega

theorem factorial_le_nine_of_length_one {c : List ℕ}
    (hlen : c.length = 1) (hdigits : ∀ x ∈ c, x < 10) :
    blockFactorial c ≤ 362880 := by
  have hv := blockValue_le_nine_of_length_one hlen hdigits
  have := Nat.factorial_le hv
  simpa [blockFactorial, factorial_nine] using this

theorem factorial_le_eleven_of_value_le {c : List ℕ}
    (hv : blockValue c ≤ 11) :
    blockFactorial c ≤ 39916800 := by
  have := Nat.factorial_le hv
  simpa [blockFactorial, factorial_eleven] using this

/-- Blocks of value at most `11` occupying at most three digits have factorial sum at most
`11! + 9!`. -/
theorem factorial_sum_le_of_length_le_three {bs : List (List ℕ)}
    (hblocks : ∀ c ∈ bs, IsBlock c)
    (hval : ∀ c ∈ bs, blockValue c ≤ 11)
    (hlen : (bs.map List.length).sum ≤ 3) :
    (bs.map blockFactorial).sum ≤ 39916800 + 362880 := by
  by_cases hlong : ∃ c ∈ bs, 2 ≤ c.length
  · obtain ⟨c, hc, hc2⟩ := hlong
    let restBlocks := bs.erase c
    -- use a direct bound instead of erase, by splitting the list at the long block
    have hsplit :
        (bs.map blockFactorial).sum ≤ 39916800 + 362880 := by
      -- bound the long block by 11!, and the remaining length by at most 1
      have hcmem : c ∈ bs := hc
      have hcle : blockFactorial c ≤ 39916800 := factorial_le_eleven_of_value_le (hval c hcmem)
      have hsumlen := sum_lengths_eq_flatten_length bs
      -- remaining length after removing one occurrence of c
      have hlen_c : c.length + ((bs.erase c).map List.length).sum = (bs.map List.length).sum := by
        have hperm : List.Perm bs (c :: bs.erase c) := List.perm_cons_erase hc
        have hsum := (hperm.map List.length).sum_eq
        rw [List.map_cons, List.sum_cons] at hsum
        exact hsum.symm
      have hrestlen : ((bs.erase c).map List.length).sum ≤ 1 := by
        have : c.length + ((bs.erase c).map List.length).sum ≤ 3 := by
          simpa [hlen_c] using hlen
        omega
      have hrestbound : ((bs.erase c).map blockFactorial).sum ≤ 362880 := by
        have hrestblocks : ∀ d ∈ bs.erase c, IsBlock d := fun d hd =>
          hblocks d (List.mem_of_mem_erase hd)
        by_cases hnil : bs.erase c = []
        · simp [hnil]
        · have hrestpos : 1 ≤ ((bs.erase c).map List.length).sum := by
            have hne : ∀ d ∈ bs.erase c, d ≠ [] := fun d hd => (hrestblocks d hd).1
            have := length_le_flatten_length hne
            have hpos : 1 ≤ (bs.erase c).length :=
              Nat.succ_le_of_lt (List.length_pos_iff.mpr hnil)
            have hflat : ((bs.erase c).map List.length).sum = (bs.erase c).flatten.length :=
              sum_lengths_eq_flatten_length _
            have hlenle : (bs.erase c).length ≤ ((bs.erase c).map List.length).sum := by
              rw [hflat]
              exact this
            exact le_trans hpos hlenle
          have hrestlen1 : ((bs.erase c).map List.length).sum = 1 := by omega
          have hlenone : (bs.erase c).length = 1 := by
            have hne : ∀ d ∈ bs.erase c, d ≠ [] := fun d hd => (hrestblocks d hd).1
            have hle := length_le_flatten_length hne
            have hflat : ((bs.erase c).map List.length).sum = (bs.erase c).flatten.length :=
              sum_lengths_eq_flatten_length _
            have : (bs.erase c).length ≤ 1 := by
              have hlenle : (bs.erase c).length ≤ ((bs.erase c).map List.length).sum := by
                rw [hflat]
                exact hle
              omega
            have : 1 ≤ (bs.erase c).length :=
              Nat.succ_le_of_lt (List.length_pos_iff.mpr hnil)
            omega
          obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlenone
          have hdmem : d ∈ bs.erase c := by
            rw [hd]
            simp
          have hdlen : d.length = 1 := by
            have : d.length ≤ ((bs.erase c).map List.length).sum := by
              rw [hd]
              simp
            have : 1 ≤ d.length :=
              List.length_pos_iff.mpr (hrestblocks d hdmem).1
            omega
          have hfac := factorial_le_nine_of_length_one hdlen (hrestblocks d hdmem).2
          rw [hd]
          simpa using hfac
      have hsum :
          (bs.map blockFactorial).sum =
            blockFactorial c + ((bs.erase c).map blockFactorial).sum := by
        have hperm : List.Perm bs (c :: bs.erase c) := List.perm_cons_erase hc
        have hsum := (hperm.map blockFactorial).sum_eq
        rw [List.map_cons, List.sum_cons] at hsum
        exact hsum
      rw [hsum]
      exact Nat.add_le_add hcle hrestbound
    exact hsplit
  · have hall : ∀ c ∈ bs, c.length = 1 := by
      intro c hc
      have hpos : 1 ≤ c.length := List.length_pos_iff.mpr (hblocks c hc).1
      have hnot : ¬ 2 ≤ c.length := fun h2 => hlong ⟨c, hc, h2⟩
      omega
    have hcount : bs.length = (bs.map List.length).sum := by
      have : (bs.map List.length).sum = (bs.map fun _ => 1).sum := by
        congr 1
        apply List.map_congr_left
        intro c hc
        exact hall c hc
      simpa using this.symm
    have hle : (bs.map blockFactorial).sum ≤ bs.length * 362880 := by
      refine sum_map_le_length_mul bs blockFactorial 362880 ?_
      intro c hc
      exact factorial_le_nine_of_length_one (hall c hc) (hblocks c hc).2
    have hlen3 : bs.length ≤ 3 := by
      simpa [hcount] using hlen
    have : bs.length * 362880 ≤ 3 * 362880 := Nat.mul_le_mul_right _ hlen3
    have hsmall : 3 * 362880 ≤ 39916800 + 362880 := by decide
    exact le_trans hle (le_trans this hsmall)

theorem length_eq_thirteen_twelve_other (bs : List (List ℕ)) :
    (bs.filter fun c => decide (blockValue c = 12 ∨ blockValue c = 13)).length =
      (bs.filter fun c => decide (blockValue c = 12)).length +
        (bs.filter fun c => decide (blockValue c = 13)).length := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    have hsame :
        (cs.filter fun d => decide (blockValue d = 12 ∨ blockValue d = 13)).length =
          (cs.filter fun d =>
              decide (blockValue d = 12) || decide (blockValue d = 13)).length := by
      congr 1
      apply List.filter_congr
      intro d hd
      by_cases h12 : blockValue d = 12
      · simp [h12]
      · by_cases h13 : blockValue d = 13
        · simp [h12, h13]
        · simp [h12, h13]
    by_cases h12 : blockValue c = 12
    · have hne : blockValue c ≠ 13 := by omega
      have hkeep12 : decide (blockValue c = 12) = true := by simp [h12]
      have hkeepOr :
          (decide (blockValue c = 12) || decide (blockValue c = 13)) = true := by
        simp [h12]
      simp [hkeep12, hkeepOr, hne]
      omega
    · by_cases h13 : blockValue c = 13
      · have hkeep13 : decide (blockValue c = 13) = true := by simp [h13]
        have hkeepOr :
            (decide (blockValue c = 12) || decide (blockValue c = 13)) = true := by
          simp [h13]
        have hdrop12 : decide (blockValue c = 12) = false := by simp [h12]
        simp [hkeep13, hkeepOr, hdrop12]
        omega
      · have hdrop12 : decide (blockValue c = 12) = false := by simp [h12]
        have hdrop13 : decide (blockValue c = 13) = false := by simp [h13]
        have hdropOr :
            (decide (blockValue c = 12) || decide (blockValue c = 13)) = false := by
          simp [h12, h13]
        simp [hdrop12, hdrop13, hdropOr]
        omega

theorem sum_lengths_eq_thirteen_split (bs : List (List ℕ)) :
    (bs.map List.length).sum =
      ((bs.filter fun c => decide (blockValue c = 13)).map List.length).sum +
        ((bs.filter fun c => decide (blockValue c = 12)).map List.length).sum +
          ((bs.filter fun c =>
              decide (blockValue c ≠ 13 ∧ blockValue c ≠ 12)).map List.length).sum := by
  induction bs with
  | nil => simp
  | cons c cs ih =>
    by_cases h13 : blockValue c = 13
    · have h12 : blockValue c ≠ 12 := by omega
      simp [h13, ih]
      omega
    · by_cases h12 : blockValue c = 12
      · simp [h12, h13, ih]
        omega
      · simp [h13, h12, ih]
        omega

theorem length_ge_two_of_value_twelve {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10) (hv : blockValue c = 12) :
    2 ≤ c.length := by
  have hne : blockValue c ≠ 0 := by omega
  have := block_length_ge_digitLength hdigits hne
  simpa [hv, digitLength_twelve] using this

theorem length_ge_two_of_value_thirteen {c : List ℕ}
    (hdigits : ∀ x ∈ c, x < 10) (hv : blockValue c = 13) :
    2 ≤ c.length := by
  have hne : blockValue c ≠ 0 := by omega
  have := block_length_ge_digitLength hdigits hne
  simpa [hv, digitLength_thirteen] using this

end A182478
