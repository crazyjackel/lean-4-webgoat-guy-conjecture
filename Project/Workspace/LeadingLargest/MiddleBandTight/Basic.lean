import Project.Workspace.LeadingLargest.Remainder
import Project.Workspace.LeadingLargest.NonPalindromic

/-!
# Middle-band shared lemmas

Numeric facts, window comparisons, and remainder-count bounds used by the
leading-value exclusions.
-/

namespace A182478

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem factorial_eight : Nat.factorial 8 = 40320 := by decide

theorem factorial_nine : Nat.factorial 9 = 362880 := by decide

theorem factorial_ten : Nat.factorial 10 = 3628800 := by decide

theorem factorial_eleven : Nat.factorial 11 = 39916800 := by decide

theorem factorial_twelve : Nat.factorial 12 = 479001600 := by decide

theorem factorial_thirteen : Nat.factorial 13 = 6227020800 := by decide

theorem digitLength_eight : digitLength 8 = 1 := by decide

theorem digitLength_nine : digitLength 9 = 1 := by decide

theorem digitLength_ten_eq : digitLength 10 = 2 := by decide

theorem digitLength_eleven : digitLength 11 = 2 := by decide

theorem digitLength_twelve : digitLength 12 = 2 := by decide

theorem digitLength_thirteen : digitLength 13 = 2 := by decide

theorem digitLength_factorial_eight : digitLength (Nat.factorial 8) = 5 := by decide

theorem digitLength_factorial_nine : digitLength (Nat.factorial 9) = 6 := by decide

theorem digitLength_factorial_ten : digitLength (Nat.factorial 10) = 7 := by decide

theorem digitLength_factorial_eleven : digitLength (Nat.factorial 11) = 8 := by decide

theorem digitLength_factorial_twelve : digitLength (Nat.factorial 12) = 9 := by decide

theorem digitLength_factorial_thirteen : digitLength (Nat.factorial 13) = 10 := by decide

theorem digitLength_seven_pred : digitLength 7 = 1 := by decide

theorem digitLength_eight_pred : digitLength 8 = 1 := by decide

theorem digitLength_nine_pred : digitLength 9 = 1 := by decide

/-- The digit length of a leading-value witness is the leading length plus the tail length. -/
theorem digitLength_eq_leading_add_tail {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M) :
    digitLength n = digitLength M + (digitLength n - digitLength M) := by
  have hlen : b.length = digitLength M := leading_block_length_eq_digitLength hT hn hval
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  have hD : digitLength n = b.length + rest.flatten.length := by
    simp [digitLength, ← hflat]
  have htail := trailing_flatten_length hT hn hval
  omega

/-- A leading-largest witness cannot sit in a prefix window above its digit-length factorial bound. -/
theorem false_of_window_gt_digit_factorial {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hn : n ≠ 0)
    (hbig : digitLength n * Nat.factorial M < M * leadingPlace n M) : False := by
  have hle : n ≤ digitLength n * Nat.factorial M := leading_sum_le hT hS hL hval
  have hge : M * leadingPlace n M ≤ n := (prefix_window hT hn hval).2.1
  exact (Nat.not_lt_of_ge (le_trans hge hle)) hbig

theorem ten_pow_five : 10 ^ 5 = 100000 := by decide

theorem ten_pow_six : 10 ^ 6 = 1000000 := by
  calc
    10 ^ 6 = 10 ^ 5 * 10 := by rw [show 6 = 5 + 1 from rfl, Nat.pow_succ]
    _ = 100000 * 10 := by rw [ten_pow_five]
    _ = 1000000 := by decide

theorem ten_pow_seven : 10 ^ 7 = 10000000 := by
  calc
    10 ^ 7 = 10 ^ 6 * 10 := by rw [show 7 = 6 + 1 from rfl, Nat.pow_succ]
    _ = 1000000 * 10 := by rw [ten_pow_six]
    _ = 10000000 := by decide

theorem ten_pow_eight : 10 ^ 8 = 100000000 := by
  calc
    10 ^ 8 = 10 ^ 7 * 10 := by rw [show 8 = 7 + 1 from rfl, Nat.pow_succ]
    _ = 10000000 * 10 := by rw [ten_pow_seven]
    _ = 100000000 := by decide

theorem ten_pow_nine : 10 ^ 9 = 1000000000 := by
  calc
    10 ^ 9 = 10 ^ 8 * 10 := by rw [show 9 = 8 + 1 from rfl, Nat.pow_succ]
    _ = 100000000 * 10 := by rw [ten_pow_eight]
    _ = 1000000000 := by decide

theorem ten_pow_ten : 10 ^ 10 = 10000000000 := by
  calc
    10 ^ 10 = 10 ^ 9 * 10 := by rw [show 10 = 9 + 1 from rfl, Nat.pow_succ]
    _ = 1000000000 * 10 := by rw [ten_pow_nine]
    _ = 10000000000 := by decide

theorem size_gap_eight : ∀ t, 5 ≤ t → (t + 1) * 40320 < 8 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hstep : (t + 1 + 1) * 40320 = (t + 1) * 40320 + 40320 := Nat.succ_mul _ _
    have hsucc : (t + 1) * 40320 + 1 ≤ 8 * 10 ^ t := Nat.succ_le_of_lt ih
    have hbound : (t + 1 + 1) * 40320 ≤ 8 * 10 ^ t + 40319 := by
      rw [hstep]
      exact Nat.add_le_add_right (Nat.le_of_succ_le_succ (by
        simpa [Nat.succ_eq_add_one] using hsucc)) 40319
    have hpowge : 10 ^ 5 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 40319 < 72 * 10 ^ t := by
      have hmul : 72 * 10 ^ 5 ≤ 72 * 10 ^ t := Nat.mul_le_mul_left 72 hpowge
      have hbase : 40319 < 72 * 10 ^ 5 := by decide
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 8 * 10 ^ t * 10 = 8 * 10 ^ t + 72 * 10 ^ t := by
      ring
    have hgap : 8 * 10 ^ t + 40319 < 8 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 1) * 40320 < 8 * 10 ^ (t + 1) := by
      have hrw : 8 * 10 ^ (t + 1) = 8 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    simpa [Nat.add_assoc] using hlt

theorem size_gap_nine : ∀ t, 6 ≤ t → (t + 1) * 362880 < 9 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_six]
    exact (by decide : (6 + 1) * 362880 < 9 * 1000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 1) * 362880 = (t + 1) * 362880 + 362880 := Nat.succ_mul _ _
    have hsucc : (t + 1) * 362880 + 1 ≤ 9 * 10 ^ t := Nat.succ_le_of_lt ih
    have hbound : (t + 1 + 1) * 362880 ≤ 9 * 10 ^ t + 362879 := by
      rw [hstep]
      exact Nat.add_le_add_right (Nat.le_of_succ_le_succ (by
        simpa [Nat.succ_eq_add_one] using hsucc)) 362879
    have hpowge : 10 ^ 6 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 362879 < 81 * 10 ^ t := by
      have hmul : 81 * 10 ^ 6 ≤ 81 * 10 ^ t := Nat.mul_le_mul_left 81 hpowge
      have hbase : 362879 < 81 * 10 ^ 6 := by
        rw [ten_pow_six]
        exact (by decide : 362879 < 81 * 1000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 9 * 10 ^ t * 10 = 9 * 10 ^ t + 81 * 10 ^ t := by
      ring
    have hgap : 9 * 10 ^ t + 362879 < 9 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 1) * 362880 < 9 * 10 ^ (t + 1) := by
      have hrw : 9 * 10 ^ (t + 1) = 9 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    simpa [Nat.add_assoc] using hlt

theorem size_gap_ten : ∀ t, 7 ≤ t → (t + 2) * 3628800 < 10 * 10 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [ten_pow_seven]
    exact (by norm_num : (7 + 2) * 3628800 < 10 * 10000000)
  | succ t ht ih =>
    have hstep : (t + 1 + 2) * 3628800 = (t + 2) * 3628800 + 3628800 := by
      have : t + 1 + 2 = Nat.succ (t + 2) := by omega
      rw [this, Nat.succ_mul]
    have hle : (t + 2) * 3628800 ≤ 10 * 10 ^ t - 1 := Nat.le_pred_of_lt ih
    have hbound : (t + 1 + 2) * 3628800 ≤ 10 * 10 ^ t + 3628799 := by
      rw [hstep]
      have : (t + 2) * 3628800 + 3628800 ≤ 10 * 10 ^ t - 1 + 3628800 :=
        Nat.add_le_add_right hle _
      have hsimp : 10 * 10 ^ t - 1 + 3628800 = 10 * 10 ^ t + 3628799 := by
        omega
      exact le_trans this (le_of_eq hsimp)
    have hpowge : 10 ^ 7 ≤ 10 ^ t := Nat.pow_le_pow_right (by decide) ht
    have hbig : 3628799 < 90 * 10 ^ t := by
      have hmul : 90 * 10 ^ 7 ≤ 90 * 10 ^ t := Nat.mul_le_mul_left 90 hpowge
      have hbase : 3628799 < 90 * 10 ^ 7 := by
        rw [ten_pow_seven]
        exact (by norm_num : 3628799 < 90 * 10000000)
      exact lt_of_lt_of_le hbase hmul
    have hsplit : 10 * 10 ^ t * 10 = 10 * 10 ^ t + 90 * 10 ^ t := by
      ring
    have hgap : 10 * 10 ^ t + 3628799 < 10 * 10 ^ t * 10 := by
      rw [hsplit]
      exact Nat.add_lt_add_left hbig _
    have hlt : (t + 1 + 2) * 3628800 < 10 * 10 ^ (t + 1) := by
      have hrw : 10 * 10 ^ (t + 1) = 10 * 10 ^ t * 10 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hrw]
      exact lt_of_le_of_lt hbound hgap
    exact hlt

/-- Tail blocks of value `M` are the multiplicity blocks other than the leading block. -/
theorem tail_count_eq_pred {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hval : blockValue b = M) :
    (rest.filter fun c => decide (blockValue c = M)).length =
      maxBlockCount (b :: rest) M - 1 := by
  have hfilter :
      (b :: rest).filter (fun c => decide (blockValue c = M)) =
        b :: rest.filter (fun c => decide (blockValue c = M)) := by
    simp [hval]
  have hm : 1 ≤ maxBlockCount (b :: rest) M := maxBlockCount_pos hval
  simp [maxBlockCount, hfilter]

theorem tail_value_length_ge {M : ℕ} {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hblocks : ∀ c ∈ rest, IsBlock c) :
    (rest.filter fun c => decide (blockValue c = M)).length * digitLength M ≤
      ((rest.filter fun c => decide (blockValue c = M)).map List.length).sum := by
  refine length_mul_le_sum_lengths ?_
  intro c hc
  have hvalc : blockValue c = M := of_decide_eq_true (List.mem_filter.mp hc).2
  have hdigits : ∀ x ∈ c, x < 10 := (hblocks c (List.mem_filter.mp hc).1).2
  have hne : blockValue c ≠ 0 := by
    intro hz
    have : M = 0 := hvalc.symm.trans hz
    omega
  have := block_length_ge_digitLength hdigits hne
  simpa [hvalc] using this

/-- Remainder blocks occupy at most the tail digits left by the extra blocks of value `M`. -/
theorem remainder_count_le_available {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    ((b :: rest).filter fun c => decide (blockValue c ≠ M)).length ≤
      digitLength n - digitLength M -
        (maxBlockCount (b :: rest) M - 1) * digitLength M := by
  rw [remainder_filter_cons hval]
  let same := rest.filter fun c => decide (blockValue c = M)
  let rem := rest.filter fun c => decide (blockValue c ≠ M)
  have hblocks : ∀ c ∈ rest, IsBlock c := fun c hc => hT.2.1 c (by simp [hc])
  have hne :=
    filter_blocks_nonempty
      (bs := rest)
      (p := fun c => decide (blockValue c ≠ M))
      hblocks
  have hlen := length_le_sum_lengths hne
  have hsame := tail_value_length_ge (M := M) (rest := rest) hM hblocks
  have hdisj :
      ∀ c,
        decide (blockValue c = M) = true →
          decide (blockValue c ≠ M) = true → False := by
    intro c hp hq
    have hvalc : blockValue c = M := of_decide_eq_true hp
    have hneM : blockValue c ≠ M := of_decide_eq_true hq
    exact hneM hvalc
  have hsum :=
    sum_lengths_two_filters_le rest
      (fun c => decide (blockValue c = M))
      (fun c => decide (blockValue c ≠ M))
      hdisj
  have htail := trailing_flatten_length hT hn hval
  have hcount := tail_count_eq_pred (b := b) (rest := rest) (M := M) hval
  have htotal :
      same.length * digitLength M + rem.length ≤ digitLength n - digitLength M := by
    have hle :
        same.length * digitLength M + rem.length ≤
          (same.map List.length).sum + (rem.map List.length).sum :=
      Nat.add_le_add hsame hlen
    exact le_trans hle (le_trans hsum (le_of_eq htail))
  have hrem : rem.length ≤
      digitLength n - digitLength M - same.length * digitLength M :=
    Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using htotal)
  simpa [same, rem, hcount] using hrem

/-- The remainder is at most the available tail digits times `(M - 1)!`. -/
theorem remainder_le_available_mul {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      (digitLength n - digitLength M -
          (maxBlockCount (b :: rest) M - 1) * digitLength M) *
        Nat.factorial (M - 1) := by
  have hR := remainderSum_le_filter_length hM hL hval
  have hcount := remainder_count_le_available (by omega) hT hn hval
  exact le_trans hR (Nat.mul_le_mul_right _ hcount)


end A182478
