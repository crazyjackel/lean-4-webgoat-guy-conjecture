import Project.A182478.LeadingLargest
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Leading block values of A182478

Canonical leading blocks, the prefix window, and a quadratic digit-length bound
used to test whether the leading value is bounded.
-/

namespace A182478

theorem digitLength_eq_digits_length (n : ℕ) :
    digitLength n = (Nat.digits 10 n).length := by
  simp [digitLength, decimalDigits]

theorem digitLength_mono {a b : ℕ} (h : a ≤ b) : digitLength a ≤ digitLength b := by
  simpa [digitLength_eq_digits_length] using Nat.le_length_digits_le 10 a b h

theorem ofDigits_decimalDigits (n : ℕ) :
    Nat.ofDigits 10 (decimalDigits n).reverse = n := by
  simp [decimalDigits, Nat.ofDigits_digits]

theorem first_digit_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∃ d ds, decimalDigits n = d :: ds ∧ d ≠ 0 := by
  have hdigits : Nat.digits 10 n ≠ [] := by
    intro h
    exact hn ((Nat.digits_eq_nil_iff_eq_zero).mp h)
  have hlast : (Nat.digits 10 n).getLast hdigits ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 hn
  have hrev : decimalDigits n ≠ [] := by
    simpa [decimalDigits] using hdigits
  refine ⟨(decimalDigits n).head hrev, (decimalDigits n).tail, ?_, ?_⟩
  · exact (List.cons_head_tail hrev).symm
  · have hhead : (decimalDigits n).head hrev = (Nat.digits 10 n).getLast hdigits := by
      simp [decimalDigits, List.head_reverse]
    simpa [hhead] using hlast

theorem leading_block_head_ne_zero {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) :
    ∃ d ds, b = d :: ds ∧ d ≠ 0 := by
  obtain ⟨d, ds, hdigits, hd⟩ := first_digit_ne_zero hn
  have htake : (decimalDigits n).take b.length = b := leading_digits_eq_block hT
  have hbne : b ≠ [] := (hT.2.1 b (by simp)).1
  have hbpos : 0 < b.length := List.length_pos_iff.mpr hbne
  have hprefix : decimalDigits n = d :: ds := hdigits
  cases b with
  | nil => exact (hbne rfl).elim
  | cons d' ds' =>
    refine ⟨d', ds', rfl, ?_⟩
    have htake' : (d :: ds).take (d' :: ds').length = d' :: ds' := by
      simpa [hprefix] using htake
    have hneTake : (d :: ds).take (d' :: ds').length ≠ [] := by
      intro hnil
      have : d' :: ds' = [] := htake'.symm.trans hnil
      cases this
    have hheadTake :
        ((d :: ds).take (d' :: ds').length).head hneTake = (d :: ds).head (by simp) :=
      List.head_take hneTake
    have hheadEq : ((d :: ds).take (d' :: ds').length).head hneTake = d' := by
      have hopt : ((d :: ds).take (d' :: ds').length).head? = (d' :: ds').head? := by
        rw [htake']
      have hleft : ((d :: ds).take (d' :: ds').length).head? =
          some (((d :: ds).take (d' :: ds').length).head hneTake) :=
        List.head?_eq_some_head hneTake
      have hright : (d' :: ds').head? = some d' := rfl
      exact Option.some.inj (hleft.symm.trans (hopt.trans hright))
    have hd' : d' = d := by
      have hheadD : (d :: ds).head (by simp) = d := by simp
      exact hheadEq.symm.trans (hheadTake.trans hheadD)
    simpa [hd'] using hd

theorem blockValue_ne_zero_of_head_ne_zero {b : List ℕ} {d : ℕ} {ds : List ℕ}
    (hb : b = d :: ds) (hd : d ≠ 0) : blockValue b ≠ 0 := by
  intro hz
  have hdigits : ∀ x ∈ b.reverse, x = 0 := by
    intro x hx
    exact Nat.digits_zero_of_eq_zero (by decide : 10 ≠ 0) (by simpa [blockValue] using hz) x hx
  have hmem : d ∈ b.reverse := by
    simp [hb]
  exact hd (hdigits d hmem)

/-- A positive member cannot have leading block value `0`. -/
theorem leading_value_ne_zero {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) : blockValue b ≠ 0 := by
  obtain ⟨d, ds, hb, hd⟩ := leading_block_head_ne_zero hT hn
  exact blockValue_ne_zero_of_head_ne_zero hb hd

theorem leadingLargestWithValue_zero_empty : LeadingLargestWithValue 0 = ∅ := by
  ext n
  constructor
  · intro hn
    have hmem := hn
    obtain ⟨b, rest, hT, _, _, hval⟩ := hn
    have hne : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
    exact (leading_value_ne_zero hT hne hval).elim
  · intro h
    exact h.elim

theorem reverse_getLast_eq_head {d : ℕ} {ds : List ℕ} :
    (d :: ds).reverse.getLast (by simp) = d := by
  rw [List.getLast_reverse]
  simp

/-- The leading block of a positive member is the canonical decimal representation of its value. -/
theorem leading_block_eq_decimalDigits {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) :
    b = decimalDigits (blockValue b) := by
  obtain ⟨d, ds, hb, hd⟩ := leading_block_head_ne_zero hT hn
  have hlt : ∀ x ∈ b.reverse, x < 10 := by
    intro x hx
    have hx' : x ∈ b := by simpa using hx
    exact (hT.2.1 b (by simp)).2 x hx'
  have hlast : ∀ hne : b.reverse ≠ [], b.reverse.getLast hne ≠ 0 := by
    intro hne
    have : b.reverse.getLast hne = d := by
      subst hb
      simp
    simpa [this] using hd
  have hdigits : Nat.digits 10 (Nat.ofDigits 10 b.reverse) = b.reverse :=
    Nat.digits_ofDigits 10 (by decide) b.reverse hlt hlast
  have : decimalDigits (blockValue b) = b := by
    change (Nat.digits 10 (blockValue b)).reverse = b
    rw [show blockValue b = Nat.ofDigits 10 b.reverse from rfl, hdigits, List.reverse_reverse]
  exact this.symm

theorem leading_block_length_eq_digitLength {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M) :
    b.length = digitLength M := by
  have hb : b = decimalDigits (blockValue b) := leading_block_eq_decimalDigits hT hn
  calc
    b.length = (decimalDigits (blockValue b)).length := congrArg List.length hb
    _ = digitLength (blockValue b) := rfl
    _ = digitLength M := by rw [hval]

theorem tail_digits_lt {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) :
    ∀ x ∈ rest.flatten, x < 10 := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx
  exact (hT.2.1 c (by simp [hc])).2 x hxc

theorem prefix_window {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M) :
    n / 10 ^ (digitLength n - digitLength M) = M ∧
      M * 10 ^ (digitLength n - digitLength M) ≤ n ∧
        n < (M + 1) * 10 ^ (digitLength n - digitLength M) := by
  have hb : b = decimalDigits M := by
    simpa [hval] using leading_block_eq_decimalDigits hT hn
  have hlen : b.length = digitLength M := leading_block_length_eq_digitLength hT hn hval
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  have hD : digitLength n = b.length + rest.flatten.length := by
    simp [digitLength, ← hflat]
  have htail : rest.flatten.length = digitLength n - digitLength M := by
    rw [hD, hlen, Nat.add_sub_cancel_left]
  have hnrep :
      n = Nat.ofDigits 10 rest.flatten.reverse +
        10 ^ rest.flatten.length * blockValue b := by
    have hrev : (decimalDigits n).reverse = rest.flatten.reverse ++ b.reverse := by
      rw [← hflat, List.reverse_append]
    calc
      n = Nat.ofDigits 10 (decimalDigits n).reverse := (ofDigits_decimalDigits n).symm
      _ = Nat.ofDigits 10 (rest.flatten.reverse ++ b.reverse) := by rw [hrev]
      _ = Nat.ofDigits 10 rest.flatten.reverse +
            10 ^ rest.flatten.reverse.length * Nat.ofDigits 10 b.reverse :=
          Nat.ofDigits_append
      _ = Nat.ofDigits 10 rest.flatten.reverse +
            10 ^ rest.flatten.length * blockValue b := by
          simp [blockValue, List.length_reverse]
  have htailLt : Nat.ofDigits 10 rest.flatten.reverse < 10 ^ rest.flatten.length := by
    have hlt : ∀ x ∈ rest.flatten.reverse, x < 10 := by
      intro x hx
      exact tail_digits_lt hT x (by simpa using hx)
    simpa [List.length_reverse] using
      Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) hlt
  have hPpos : 0 < 10 ^ rest.flatten.length := Nat.pow_pos (by decide)
  have hdiv :
      n / 10 ^ rest.flatten.length = M := by
    rw [hnrep, hval, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt htailLt, Nat.zero_add]
  have hle : M * 10 ^ rest.flatten.length ≤ n := by
    rw [hnrep, hval, Nat.mul_comm]
    exact Nat.le_add_left _ _
  have hlt : n < (M + 1) * 10 ^ rest.flatten.length := by
    rw [hnrep, hval]
    have : Nat.ofDigits 10 rest.flatten.reverse + 10 ^ rest.flatten.length * M <
        10 ^ rest.flatten.length + 10 ^ rest.flatten.length * M :=
      Nat.add_lt_add_right htailLt _
    have hsum : 10 ^ rest.flatten.length + 10 ^ rest.flatten.length * M =
        (M + 1) * 10 ^ rest.flatten.length := by
      rw [Nat.mul_comm (10 ^ rest.flatten.length) M, Nat.succ_mul, Nat.add_comm]
    exact lt_of_lt_of_eq this hsum
  simpa [htail] using And.intro hdiv (And.intro hle hlt)

theorem maxBlockCount_pos {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hval : blockValue b = M) :
    1 ≤ maxBlockCount (b :: rest) M := by
  simp [maxBlockCount, hval]

/-- The leading block contributes `M!`, so a leading-value witness is at least `M!`. -/
theorem factorial_le_of_leading_value {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hS : truncationSum (b :: rest) = n) (hval : blockValue b = M) :
    Nat.factorial M ≤ n := by
  have hm : 1 ≤ maxBlockCount (b :: rest) M := maxBlockCount_pos hval
  have hsplit := truncationSum_eq_count_add_remainder (b :: rest) M
  have hmul : maxBlockCount (b :: rest) M * Nat.factorial M ≤ truncationSum (b :: rest) := by
    rw [hsplit]
    exact Nat.le_add_right _ _
  have hfac : Nat.factorial M ≤ maxBlockCount (b :: rest) M * Nat.factorial M :=
    Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 1) hm)
  exact le_trans hfac (by simpa [hS] using hmul)

theorem lt_ten_pow_self {M : ℕ} (_hM : 1 ≤ M) : M < 10 ^ M :=
  lt_of_lt_of_le (lt_two_pow M) (Nat.pow_le_pow_left (by decide) M)

theorem digitLength_le_self {M : ℕ} (hM : 1 ≤ M) : digitLength M ≤ M := by
  have hlt : M < 10 ^ M := lt_ten_pow_self hM
  have : (Nat.digits 10 M).length ≤ M :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) M).mpr hlt
  simpa [digitLength_eq_digits_length] using this

theorem digitLength_pow_self_le_sq {M : ℕ} (hM : 1 ≤ M) :
    digitLength (M ^ M) ≤ M * digitLength M := by
  have hMlt : M < 10 ^ digitLength M := lt_pow_digitLength M
  have hpow : M ^ M < (10 ^ digitLength M) ^ M :=
    Nat.pow_lt_pow_left hMlt (Nat.ne_of_gt hM)
  have hbase : (10 ^ digitLength M) ^ M = 10 ^ (digitLength M * M) :=
    (Nat.pow_mul 10 (digitLength M) M).symm
  have hlt : M ^ M < 10 ^ (digitLength M * M) := by
    simpa [hbase] using hpow
  have : (Nat.digits 10 (M ^ M)).length ≤ digitLength M * M :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) (M ^ M)).mpr hlt
  simpa [digitLength_eq_digits_length, Nat.mul_comm] using this

theorem digitLength_factorial_le_sq {M : ℕ} (hM : 1 ≤ M) :
    digitLength (Nat.factorial M) ≤ M ^ 2 := by
  have hle : Nat.factorial M ≤ M ^ M := Nat.factorial_le_pow M
  have hmono := digitLength_mono hle
  have hpow := digitLength_pow_self_le_sq hM
  have hL := digitLength_le_self hM
  have : digitLength (M ^ M) ≤ M * M :=
    le_trans hpow (Nat.mul_le_mul_left M hL)
  exact le_trans hmono (by simpa [pow_two] using this)

theorem digitLength_ten_pow (k : ℕ) : digitLength (10 ^ k) = k + 1 := by
  have hle : digitLength (10 ^ k) ≤ k + 1 := by
    have hlt : 10 ^ k < 10 ^ (k + 1) :=
      Nat.pow_lt_pow_of_lt (by decide : 1 < 10) (Nat.lt_succ_self k)
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) (10 ^ k)).mpr hlt
    simpa [digitLength_eq_digits_length] using this
  have hgt : k < digitLength (10 ^ k) := by
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) (10 ^ k)).mpr (le_rfl : 10 ^ k ≤ 10 ^ k)
    simpa [digitLength_eq_digits_length] using this
  omega

theorem digitLength_succ_le (n : ℕ) : digitLength (n + 1) ≤ digitLength n + 1 := by
  by_cases h : n + 1 < 10 ^ digitLength n
  · have : (Nat.digits 10 (n + 1)).length ≤ digitLength n :=
      (Nat.digits_length_le_iff (by decide : 1 < 10) (n + 1)).mpr h
    exact le_trans (by simpa [digitLength_eq_digits_length] using this) (Nat.le_add_right _ _)
  · have hge : 10 ^ digitLength n ≤ n + 1 := Nat.le_of_not_gt h
    have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
    have heq : n + 1 = 10 ^ digitLength n := by
      have : n + 1 ≤ 10 ^ digitLength n := Nat.succ_le_of_lt hnlt
      exact le_antisymm this hge
    have hlen : digitLength (10 ^ digitLength n) = digitLength n + 1 :=
      digitLength_ten_pow (digitLength n)
    simp [heq, hlen]

theorem digitLength_of_le_succ_factorial {D M : ℕ} (hD : D ≤ Nat.factorial M + 1) :
    digitLength D ≤ digitLength (Nat.factorial M) + 1 := by
  have hmono : digitLength D ≤ digitLength (Nat.factorial M + 1) := digitLength_mono hD
  exact le_trans hmono (digitLength_succ_le (Nat.factorial M))

theorem digitLength_mul_le {a b : ℕ} (_ha : a ≠ 0) (_hb : b ≠ 0) :
    digitLength (a * b) ≤ digitLength a + digitLength b := by
  have ha' : a < 10 ^ digitLength a := lt_pow_digitLength a
  have hb' : b < 10 ^ digitLength b := lt_pow_digitLength b
  have hmul : a * b < 10 ^ digitLength a * 10 ^ digitLength b :=
    Nat.mul_lt_mul_of_lt_of_le ha' (Nat.le_of_lt hb') (Nat.pow_pos (by decide))
  have hpow : 10 ^ digitLength a * 10 ^ digitLength b =
      10 ^ (digitLength a + digitLength b) := (Nat.pow_add _ _ _).symm
  have hlt : a * b < 10 ^ (digitLength a + digitLength b) := by
    simpa [hpow] using hmul
  have : (Nat.digits 10 (a * b)).length ≤ digitLength a + digitLength b :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) (a * b)).mpr hlt
  simpa [digitLength_eq_digits_length] using this

/-- A leading-largest witness with leading value `M ≥ 1` has digit length at most `2 * M^2 + 2`. -/
theorem digitLength_le_two_mul_sq {n M : ℕ}
    (hn : n ∈ LeadingLargestWithValue M) (hM : 1 ≤ M) :
    digitLength n ≤ 2 * M ^ 2 + 2 := by
  have hmem := hn
  have hne : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  obtain ⟨b, rest, hT, hS, hL, hval⟩ := hn
  have hle : n ≤ digitLength n * Nat.factorial M := leading_sum_le hT hS hL hval
  have hDpos : 0 < digitLength n := digitLength_pos_of_ne_zero hne
  have hDlt : digitLength n < digitBound (Nat.factorial M) :=
    digitLength_lt_digitBound_of_slice hmem
  have hDle : digitLength n ≤ Nat.factorial M + 1 := by
    have : digitLength n ≤ Nat.factorial M + 1 := by
      have : digitLength n < Nat.factorial M + 2 := by
        simpa [digitBound] using hDlt
      omega
    exact this
  have hmono : digitLength n ≤ digitLength (digitLength n * Nat.factorial M) :=
    digitLength_mono hle
  have hfacne : Nat.factorial M ≠ 0 := Nat.factorial_ne_zero M
  have hDne : digitLength n ≠ 0 := Nat.ne_of_gt hDpos
  have hmul : digitLength (digitLength n * Nat.factorial M) ≤
      digitLength (digitLength n) + digitLength (Nat.factorial M) :=
    digitLength_mul_le hDne hfacne
  have hDlen : digitLength (digitLength n) ≤ digitLength (Nat.factorial M) + 1 :=
    digitLength_of_le_succ_factorial hDle
  have hsq : digitLength (Nat.factorial M) ≤ M ^ 2 := digitLength_factorial_le_sq hM
  have : digitLength n ≤ M ^ 2 + 1 + M ^ 2 := by
    have h1 : digitLength n ≤ digitLength (digitLength n) + digitLength (Nat.factorial M) :=
      le_trans hmono hmul
    have h2 : digitLength (digitLength n) + digitLength (Nat.factorial M) ≤
        digitLength (Nat.factorial M) + 1 + digitLength (Nat.factorial M) :=
      Nat.add_le_add_right hDlen _
    have h3 : digitLength (Nat.factorial M) + 1 + digitLength (Nat.factorial M) ≤
        M ^ 2 + 1 + M ^ 2 :=
      Nat.add_le_add (Nat.add_le_add_right hsq 1) hsq
    exact le_trans h1 (le_trans h2 h3)
  omega

theorem remainder_le_digitLength_mul {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤ digitLength n * Nat.factorial (M - 1) := by
  have hR := remainderBound n M b rest hM hT hS hL hval
  have hk : (b :: rest).length ≤ digitLength n := blocks_length_le_digits hT
  have hdiff : (b :: rest).length - maxBlockCount (b :: rest) M ≤ digitLength n :=
    le_trans (Nat.sub_le _ _) hk
  exact le_trans hR (Nat.mul_le_mul_right _ hdiff)

theorem maxBlockCount_le_digitLength {n : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (M : ℕ) :
    maxBlockCount (b :: rest) M ≤ digitLength n := by
  have hle : maxBlockCount (b :: rest) M ≤ (b :: rest).length := by
    simpa [maxBlockCount] using List.length_filter_le
      (fun b => decide (blockValue b = M)) (b :: rest)
  exact le_trans hle (blocks_length_le_digits hT)

/-- If the whole digit string is the leading block, the leading value is `1` or `2`. -/
theorem leading_value_le_two_of_single_block {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hsingle : digitLength n = digitLength M) :
    M ≤ 2 := by
  have hlen : b.length = digitLength M := leading_block_length_eq_digitLength hT hn hval
  have hflat : b ++ rest.flatten = decimalDigits n := by
    simpa using hT.2.2
  have hD : digitLength n = b.length + rest.flatten.length := by
    simp [digitLength, ← hflat]
  have htail : rest.flatten.length = 0 := by
    have : b.length + rest.flatten.length = b.length := by
      rw [← hD, hsingle, hlen]
    omega
  have hrest : rest = [] := by
    cases rest with
    | nil => rfl
    | cons c cs =>
      have hc : c ≠ [] := (hT.2.1 c (by simp)).1
      have : c.length + cs.flatten.length = 0 := by
        simpa [List.flatten_cons, List.length_append] using htail
      have : 0 < c.length := List.length_pos_iff.mpr hc
      omega
  subst hrest
  have hnM : n = M := by
    have hb : b = decimalDigits M := by
      simpa [hval] using leading_block_eq_decimalDigits hT hn
    have hdigits : decimalDigits n = decimalDigits M := by
      simpa [hb] using hflat.symm
    have hsame : Nat.ofDigits 10 (decimalDigits n).reverse =
        Nat.ofDigits 10 (decimalDigits M).reverse := by
      rw [hdigits]
    simpa [ofDigits_decimalDigits] using hsame
  have hnfac : n = Nat.factorial M := by
    simpa [truncationSum, blockFactorial, hval] using hS.symm
  have hMfac : M = Nat.factorial M := hnM.symm.trans hnfac
  by_contra hgt
  have hM3 : 3 ≤ M := by omega
  have hpred : Nat.factorial M = M * Nat.factorial (M - 1) :=
    (Nat.mul_factorial_pred (by omega : M ≠ 0)).symm
  have htwo : 2 ≤ Nat.factorial (M - 1) := by
    have : Nat.factorial 2 ≤ Nat.factorial (M - 1) := Nat.factorial_le (by omega)
    simpa using this
  have hmul : M * 2 ≤ Nat.factorial M := by
    rw [hpred]
    exact Nat.mul_le_mul_left M htwo
  have hlt : M < Nat.factorial M :=
    lt_of_lt_of_le (by omega : M < M * 2) hmul
  exact (ne_of_lt hlt) hMfac

/-- Adding a remainder smaller than the place value changes the leading quotient by at most one. -/
theorem div_add_small {a R P : ℕ} (hP : 0 < P) (hR : R < P) :
    (a + R) / P = a / P ∨ (a + R) / P = a / P + 1 := by
  have hsplit : (a + R) / P = a / P + (a % P + R) / P := by
    have : a + R = a % P + R + P * (a / P) := by
      have := Nat.div_add_mod a P
      omega
    rw [this, Nat.add_mul_div_left _ _ hP, Nat.add_comm]
  have hmod : a % P < P := Nat.mod_lt a hP
  have hsum : a % P + R < 2 * P := by omega
  have hquot : (a % P + R) / P < 2 :=
    (Nat.div_lt_iff_lt_mul hP).mpr (by simpa [Nat.mul_comm] using hsum)
  have hle1 : (a % P + R) / P ≤ 1 := Nat.lt_succ_iff.mp hquot
  rcases Nat.eq_zero_or_pos ((a % P + R) / P) with h0 | hpos
  · left
    simp [hsplit, h0]
  · right
    have h1 : (a % P + R) / P = 1 := le_antisymm hle1 hpos
    simp [hsplit, h1]

/-- If the remainder is smaller than the trailing place value, the leading value is the
leading part of `m * M!` or one more. -/
theorem leading_value_eq_leading_part_or_succ {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : remainderSum (b :: rest) M < 10 ^ (digitLength n - digitLength M)) :
    let m := maxBlockCount (b :: rest) M
    let P := 10 ^ (digitLength n - digitLength M)
    M = (m * Nat.factorial M) / P ∨ M = (m * Nat.factorial M) / P + 1 := by
  intro m P
  have hwindow := prefix_window hT hn hval
  have hsplit : n = m * Nat.factorial M + remainderSum (b :: rest) M := by
    simpa [m, hS] using truncationSum_eq_count_add_remainder (b :: rest) M
  have hP : 0 < P := Nat.pow_pos (by decide)
  have hdiv : (m * Nat.factorial M + remainderSum (b :: rest) M) / P = M := by
    simpa [P, hsplit] using hwindow.1
  have hcases := div_add_small (a := m * Nat.factorial M) hP hR
  rcases hcases with h | h
  · left
    simpa [h] using hdiv.symm
  · right
    simpa [h] using hdiv.symm

/-- Place value of the digits after the canonical leading block. -/
def leadingPlace (n M : ℕ) : ℕ :=
  10 ^ (digitLength n - digitLength M)

/-- For large leading values, the remainder stays below the trailing place value. -/
def RemainderBelowPlace : Prop :=
  ∃ M0 : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    M0 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M

/-- The leading-part constraint cannot hold for arbitrarily large leading values. -/
def LeadingPartBounded : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    remainderSum (b :: rest) M < leadingPlace n M →
      M ≤ B

/-- A remainder at least as large as the trailing place value cannot occur once the digit
length is bounded by `2 * M^2 + 2`. -/
def LargeRemainderCannotChangeLeadingDigits : Prop :=
  ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    2 ≤ M →
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength n ≤ 2 * M ^ 2 + 2 →
    leadingPlace n M ≤ remainderSum (b :: rest) M →
      False

theorem leadingValueBounded_of_remainder_and_leadingPart
    (hR : RemainderBelowPlace) (hB : LeadingPartBounded) : LeadingValueBounded := by
  obtain ⟨M0, hR⟩ := hR
  obtain ⟨B, hB⟩ := hB
  refine ⟨max M0 B, ?_⟩
  intro M hM
  obtain ⟨n, hn⟩ := hM
  have hmem := hn
  obtain ⟨b, rest, hT, hS, hL, hval⟩ := hn
  by_cases hsmall : M < M0
  · exact le_trans (Nat.le_of_lt hsmall) (le_max_left _ _)
  · have hge : M0 ≤ M := Nat.le_of_not_gt hsmall
    have hbelow : remainderSum (b :: rest) M < leadingPlace n M :=
      hR n M b rest hge hT hS hL hval
    exact le_trans (hB n M b rest hT hS hL hval hbelow) (le_max_right _ _)

theorem remainderBelowPlace_of_largeRemainder
    (h : LargeRemainderCannotChangeLeadingDigits) : RemainderBelowPlace := by
  refine ⟨2, ?_⟩
  intro n M b rest hM hT hS hL hval
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) hM
  have hD : digitLength n ≤ 2 * M ^ 2 + 2 := digitLength_le_two_mul_sq hmem hM1
  by_contra hge
  exact h n M b rest hM hT hS hL hval hD (Nat.le_of_not_gt hge)

theorem leadingValueBounded_of_largeRemainder_and_leadingPart
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hB : LeadingPartBounded) : LeadingValueBounded :=
  leadingValueBounded_of_remainder_and_leadingPart
    (remainderBelowPlace_of_largeRemainder hL) hB

theorem digitLength_leading_le {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0) (hval : blockValue b = M) :
    digitLength M ≤ digitLength n := by
  have hlen : b.length = digitLength M := leading_block_length_eq_digitLength hT hn hval
  have htake : (decimalDigits n).take b.length = b := leading_digits_eq_block hT
  have hle : b.length ≤ (decimalDigits n).length := by
    have : ((decimalDigits n).take b.length).length ≤ (decimalDigits n).length :=
      List.length_take_le' _ _
    simpa [htake] using this
  simpa [digitLength, hlen] using hle

/-- When the number is longer than its leading block, the prefix window still has to bound the leading value. -/
def PrefixWindowBoundsLeadingValue : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    digitLength M < digitLength n →
      M ≤ B

theorem leadingValueBounded_of_prefixWindow
    (h : PrefixWindowBoundsLeadingValue) : LeadingValueBounded := by
  obtain ⟨B, hB⟩ := h
  refine ⟨max B 2, ?_⟩
  intro M hne
  obtain ⟨n, hn⟩ := hne
  have hmem := hn
  obtain ⟨b, rest, hT, hS, hL, hval⟩ := hn
  have hn0 : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  by_cases hlen : digitLength n = digitLength M
  · exact le_trans
      (leading_value_le_two_of_single_block hT hS hn0 hval hlen)
      (le_max_right _ _)
  · have hle : digitLength M ≤ digitLength n := digitLength_leading_le hT hn0 hval
    have hlt : digitLength M < digitLength n :=
      lt_of_le_of_ne hle (Ne.symm hlen)
    exact le_trans (hB n M b rest hT hS hL hval hlt) (le_max_left _ _)

/-- The remaining leading-value gap is the longer-than-block case, split into a large-remainder
comparison and a bound on the leading part of `m * M!`. -/
theorem leadingLargestFinite_of_leading_value_gap
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hB : LeadingPartBounded) : LeadingLargestFinite :=
  leadingLargestFinite_of_leadingValueBounded
    (leadingValueBounded_of_largeRemainder_and_leadingPart hL hB)

end A182478
