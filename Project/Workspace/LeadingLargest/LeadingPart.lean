import Project.Workspace.LeadingLargest.Remainder
import Project.Workspace.LeadingLargest.NonPalindromic
import Project.Workspace.TrailingLargest.Basic

/-!
# Leading part of a small-remainder leading-largest witness

When the remainder is below the place value, the leading value equals the
leading part of `m * M!` or one more. Remainder zero forces every block to
have the leading value, and that case has leading value at most `4`. The
positive-remainder case remains the bound needed for `LeadingPartBounded`.
-/

namespace A182478

theorem leadingPlace_pos (n M : ℕ) : 0 < leadingPlace n M :=
  Nat.pow_pos (by decide)

/-- The leading part of `m * M!` is `M` or `M - 1` when the remainder is below
the place value. -/
theorem leading_part_eq_self_or_pred {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : remainderSum (b :: rest) M < leadingPlace n M) :
    (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M = M ∨
      (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M =
        M - 1 := by
  have hcases :=
    leading_value_eq_leading_part_or_succ hT hS hn hval
      (by simpa [leadingPlace] using hR)
  rcases hcases with h | h
  · left
    simpa [leadingPlace] using h.symm
  · right
    have hM : 1 ≤ M := by
      have : M ≠ 0 := by simpa [hval] using leading_value_ne_zero hT hn
      omega
    have :
        M =
          (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M +
            1 := by
      simpa [leadingPlace] using h
    omega

theorem leading_part_eq_self_interval {a M P : ℕ} (hP : 0 < P)
    (hQ : a / P = M) :
    M * P ≤ a ∧ a < (M + 1) * P := by
  constructor
  · exact (Nat.le_div_iff_mul_le hP).mp (by omega)
  · have hmod : a % P < P := Nat.mod_lt a hP
    have hsplit : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
    have hlt : a < P * (a / P) + P := by omega
    have heq : P * (a / P) + P = (a / P + 1) * P := by
      calc
        P * (a / P) + P = (a / P) * P + P := by rw [Nat.mul_comm]
        _ = (a / P) * P + 1 * P := by rw [Nat.one_mul]
        _ = (a / P + 1) * P := by rw [← Nat.add_mul]
    have : a < (a / P + 1) * P := by
      rwa [heq] at hlt
    simpa [hQ] using this

theorem leading_part_eq_pred_interval {a M P : ℕ} (hP : 0 < P)
    (hM : 1 ≤ M) (hQ : a / P = M - 1) :
    (M - 1) * P ≤ a ∧ a < M * P := by
  have h := leading_part_eq_self_interval (a := a) (M := M - 1) hP hQ
  have : M - 1 + 1 = M := Nat.sub_add_cancel hM
  exact ⟨h.1, by simpa [this] using h.2⟩

theorem leading_part_eq_self_of_remainder_zero {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : remainderSum (b :: rest) M < leadingPlace n M)
    (hz : remainderSum (b :: rest) M = 0) :
    (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M = M := by
  have hcases := leading_part_eq_self_or_pred hT hS hn hval hR
  have hnM :
      n = maxBlockCount (b :: rest) M * Nat.factorial M := by
    have hsplit := truncationSum_eq_count_add_remainder (b :: rest) M
    simpa [hS, hz] using hsplit
  have hdiv : n / leadingPlace n M = M := by
    simpa [leadingPlace] using (prefix_window hT hn hval).1
  rcases hcases with h | h
  · exact h
  · have : n / leadingPlace n M =
        (maxBlockCount (b :: rest) M * Nat.factorial M) /
          leadingPlace n M := by
      simp [hnM]
    omega

theorem forall_blockValue_eq_of_remainder_zero {bs : List (List ℕ)} {M : ℕ}
    (h : remainderSum bs M = 0) : ∀ c ∈ bs, blockValue c = M := by
  intro c hc
  by_contra hne
  have hmem : c ∈ bs.filter fun b => decide (blockValue b ≠ M) :=
    List.mem_filter.mpr ⟨hc, by simp [hne]⟩
  have hle :
      blockFactorial c ≤
        ((bs.filter fun b => decide (blockValue b ≠ M)).map blockFactorial).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨c, hmem, rfl⟩)
  have hpos : 0 < blockFactorial c := Nat.factorial_pos _
  have : 0 < remainderSum bs M := lt_of_lt_of_le hpos (by simpa [remainderSum] using hle)
  omega

theorem leading_value_le_two_of_equal_length {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hlen : digitLength n = digitLength M) :
    M ≤ 2 :=
  leading_value_le_two_of_single_block hT hS hn hval hlen

theorem leading_value_le_one_of_eq_one {M : ℕ} (hM : M = 1) : M ≤ 1 := by
  omega

theorem ofDigits_eq_zero_of_forall_zero {l : List ℕ}
    (h : ∀ d ∈ l, d = 0) : Nat.ofDigits 10 l = 0 := by
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hd : d = 0 := h d (by simp)
    have hds : ∀ x ∈ ds, x = 0 := fun x hx => h x (by simp [hx])
    simp [Nat.ofDigits, hd, ih hds]

theorem digits_eq_zero_of_ofDigits_eq_zero {l : List ℕ}
    (hdig : ∀ d ∈ l, d < 10)
    (h : Nat.ofDigits 10 l = 0) : ∀ d ∈ l, d = 0 := by
  induction l with
  | nil =>
    intro d hd
    cases hd
  | cons d ds ih =>
    have hdlt : d < 10 := hdig d (by simp)
    have hds : ∀ x ∈ ds, x < 10 := fun x hx => hdig x (by simp [hx])
    simp [Nat.ofDigits] at h
    have hd : d = 0 := by omega
    have hrest : Nat.ofDigits 10 ds = 0 := by omega
    intro x hx
    simp at hx
    rcases hx with rfl | hx
    · exact hd
    · exact ih hds hrest x hx

theorem last_block_suffix {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ []) :
    (decimalDigits n).drop
        ((decimalDigits n).length - (bs.getLast hne).length) =
      bs.getLast hne := by
  have hflat : bs.flatten = decimalDigits n := hT.2.2
  have hsplit : bs.dropLast ++ [bs.getLast hne] = bs :=
    List.dropLast_append_getLast hne
  have hflat' : bs.dropLast.flatten ++ bs.getLast hne = decimalDigits n := by
    have : (bs.dropLast ++ [bs.getLast hne]).flatten = decimalDigits n := by
      simpa [hsplit] using hflat
    simpa using this
  have hlen :
      (decimalDigits n).length - (bs.getLast hne).length =
        bs.dropLast.flatten.length := by
    rw [← hflat']
    simp
  rw [hlen, ← hflat']
  simp

theorem last_digits_eq_reverse_take {n k : ℕ} (_hn : n ≠ 0)
    (hk : k ≤ digitLength n) :
    (decimalDigits n).drop (digitLength n - k) =
      ((Nat.digits 10 n).take k).reverse := by
  have hlen : (Nat.digits 10 n).length = digitLength n :=
    (digitLength_eq_digits_length n).symm
  have hk' : k ≤ (Nat.digits 10 n).length := by simpa [hlen] using hk
  have hdrop :
      (Nat.digits 10 n).length - ((Nat.digits 10 n).length - k) = k :=
    Nat.sub_sub_self hk'
  simp [decimalDigits, digitLength, List.drop_reverse, hdrop]

theorem last_digits_zero_of_mod_eq_zero {n k : ℕ} (hn : n ≠ 0)
    (hk : k ≤ digitLength n) (hmod : n % 10 ^ k = 0) :
    ∀ d ∈ (decimalDigits n).drop (digitLength n - k), d = 0 := by
  have htake :
      Nat.ofDigits 10 ((Nat.digits 10 n).take k) = 0 := by
    have := Nat.self_mod_pow_eq_ofDigits_take k n (by decide : 1 < 10)
    simpa [this] using hmod
  have hdig : ∀ d ∈ (Nat.digits 10 n).take k, d < 10 := by
    intro d hd
    exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_of_mem_take hd)
  have hz := digits_eq_zero_of_ofDigits_eq_zero hdig htake
  intro d hd
  have hd' : d ∈ ((Nat.digits 10 n).take k).reverse := by
    simpa [last_digits_eq_reverse_take hn hk] using hd
  exact hz d (List.mem_reverse.mp hd')

theorem blockValue_mod_pow_eq_suffix {b : List ℕ} {k : ℕ}
    (hk : k ≤ b.length) :
    blockValue b % 10 ^ k =
      blockValue (b.drop (b.length - k)) % 10 ^ k := by
  have hsplit : b.take (b.length - k) ++ b.drop (b.length - k) = b :=
    List.take_append_drop _ _
  have hrev :
      b.reverse =
        (b.drop (b.length - k)).reverse ++ (b.take (b.length - k)).reverse := by
    rw [← List.reverse_append, hsplit]
  have hlen : (b.drop (b.length - k)).length = k := by
    rw [List.length_drop]
    omega
  simp [blockValue, hrev, Nat.ofDigits_append, List.length_reverse, hlen,
    Nat.add_mul_mod_self_left]

theorem blockValue_lt_pow_length {b : List ℕ}
    (hb : ∀ d ∈ b, d < 10) :
    blockValue b < 10 ^ b.length := by
  have hdigits : ∀ x ∈ b.reverse, x < 10 := fun x hx => hb x (List.mem_reverse.mp hx)
  simpa [blockValue] using
    Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigits

theorem blockValue_mod_pow_eq_zero_of_suffix_zero {b : List ℕ} {k : ℕ}
    (hk : k ≤ b.length)
    (hz : ∀ d ∈ b.drop (b.length - k), d = 0) :
    blockValue b % 10 ^ k = 0 := by
  have hval : blockValue (b.drop (b.length - k)) = 0 := by
    simp [blockValue, ofDigits_eq_zero_of_forall_zero (fun d hd => hz d (List.mem_reverse.mp hd))]
  have := blockValue_mod_pow_eq_suffix (b := b) hk
  simp [this, hval]

theorem blockValue_eq_zero_of_forall_zero {b : List ℕ}
    (hz : ∀ d ∈ b, d = 0) : blockValue b = 0 := by
  simp [blockValue, ofDigits_eq_zero_of_forall_zero (fun d hd => hz d (List.mem_reverse.mp hd))]

theorem five_mul_succ_le_ten_pow {k : ℕ} (hk : 3 ≤ k) :
    5 * (k + 1) ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 5 * (k + 2) ≤ 10 ^ k + 5 := by omega
    have hfive : 5 ≤ 10 ^ k := by
      have : 10 ^ 3 ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have htwo : 10 ^ k + 5 ≤ 2 * 10 ^ k := by omega
    have hten : 2 * 10 ^ k ≤ 10 * 10 ^ k := by omega
    have hpow : 10 * 10 ^ k = 10 ^ (k + 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    omega

theorem lt_ten_pow_div_five {M : ℕ} (hM : 15 ≤ M) : M < 10 ^ (M / 5) := by
  have hk : 3 ≤ M / 5 := by omega
  have hlt : M < 5 * (M / 5 + 1) := by
    have := Nat.div_add_mod M 5
    have hmod : M % 5 < 5 := Nat.mod_lt M (by decide)
    omega
  exact lt_of_lt_of_le hlt (five_mul_succ_le_ten_pow hk)

theorem three_not_dvd_ten_pow (t : ℕ) : ¬ 3 ∣ 10 ^ t := by
  intro h
  have hzero : 10 ^ t % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have hone : 10 ^ t % 3 = 1 := by
    have : (10 ^ t) % 3 = (10 % 3) ^ t % 3 := Nat.pow_mod _ _ _
    simp [this]
  omega

theorem three_dvd_factorial_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    3 ∣ Nat.factorial k :=
  Nat.dvd_factorial (by decide) hk

theorem remainder_zero_impossible_of_place_dvd {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 4 ≤ M)
    (hS : truncationSum (b :: rest) = n)
    (hval : blockValue b = M)
    (hR : remainderSum (b :: rest) M < leadingPlace n M)
    (hdvd : leadingPlace n M ∣
      maxBlockCount (b :: rest) M * Nat.factorial M)
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0) :
    False := by
  let m := maxBlockCount (b :: rest) M
  let P := leadingPlace n M
  have hP : 0 < P := leadingPlace_pos n M
  have hmod : (m * Nat.factorial M) % P = 0 :=
    Nat.mod_eq_zero_of_dvd hdvd
  have hcases := leading_part_eq_self_or_pred hT hS hn hval hR
  have hQ : (m * Nat.factorial M) / P = M := by
    rcases hcases with h | h
    · simpa [m, P] using h
    · have hpred :
          (m * Nat.factorial M) / P = M - 1 := by
        simpa [m, P] using h
      have hM1 : 1 ≤ M := by omega
      have hmul :
          m * Nat.factorial M = (M - 1) * P := by
        have hdiv := Nat.div_add_mod (m * Nat.factorial M) P
        have : m * Nat.factorial M = P * (M - 1) := by
          simpa [hmod, hpred] using hdiv.symm
        simpa [Nat.mul_comm] using this
      have hnle : n < M * P := by
        have hsplit := truncationSum_eq_count_add_remainder (b :: rest) M
        have hn' : n = m * Nat.factorial M + remainderSum (b :: rest) M := by
          simpa [hS, m] using hsplit
        have hRlt : remainderSum (b :: rest) M < P := by
          simpa [P] using hR
        have hn'' : n = (M - 1) * P + remainderSum (b :: rest) M := by
          rw [hn', hmul]
        have : n < (M - 1) * P + P := by omega
        have hsum : (M - 1) * P + P = M * P := by
          have : (M - 1 + 1) * P = M * P := by
            rw [Nat.sub_add_cancel hM1]
          simpa [Nat.add_mul, Nat.one_mul] using this
        omega
      have hge : M * P ≤ n := by
        simpa [P, leadingPlace] using (prefix_window hT hn hval).2.1
      omega
  have hmul : m * Nat.factorial M = M * P := by
    have := Nat.div_add_mod (m * Nat.factorial M) P
    simp [hmod, hQ] at this
    simpa [Nat.mul_comm] using this.symm
  have hfact : Nat.factorial M = M * Nat.factorial (M - 1) := by
    have : M ≠ 0 := by omega
    simpa [Nat.mul_comm] using (Nat.mul_factorial_pred this).symm
  have hcancel : m * Nat.factorial (M - 1) = P := by
    have : M * (m * Nat.factorial (M - 1)) = M * P := by
      calc
        M * (m * Nat.factorial (M - 1))
            = m * (M * Nat.factorial (M - 1)) := by ring
        _ = m * Nat.factorial M := by rw [hfact]
        _ = M * P := hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) this
  have hdvd3 : 3 ∣ Nat.factorial (M - 1) :=
    three_dvd_factorial_of_three_le (by omega)
  have hdvdP : 3 ∣ P := by
    have : 3 ∣ m * Nat.factorial (M - 1) :=
      Nat.dvd_trans hdvd3 (Nat.dvd_mul_left _ _)
    simpa [hcancel] using this
  have hpow : P = 10 ^ (digitLength n - digitLength M) := rfl
  exact three_not_dvd_ten_pow _ (by simpa [hpow] using hdvdP)

theorem place_dvd_factorial_of_le_div_five {n M : ℕ}
    (_hM : 5 ≤ M)
    (ht : digitLength n - digitLength M ≤ M / 5) :
    leadingPlace n M ∣ Nat.factorial M := by
  have hmul : 5 * (digitLength n - digitLength M) ≤ M := by
    have : 5 * (M / 5) ≤ M := Nat.mul_div_le M 5
    exact le_trans (Nat.mul_le_mul_left 5 ht) this
  simpa [leadingPlace] using ten_pow_dvd_factorial_of_mul_le hmul

theorem small_remainder_impossible_of_short_tail {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 5 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : remainderSum (b :: rest) M < leadingPlace n M)
    (ht : digitLength n - digitLength M ≤ M / 5) :
    False := by
  have hdvdM := place_dvd_factorial_of_le_div_five (n := n) hM ht
  have hdvd :
      leadingPlace n M ∣
        maxBlockCount (b :: rest) M * Nat.factorial M :=
    Nat.dvd_trans hdvdM (Nat.dvd_mul_left _ _)
  exact remainder_zero_impossible_of_place_dvd (by omega) hS hval hR hdvd hT hn

theorem remainder_zero_leading_value_le_four {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hz : remainderSum (b :: rest) M = 0) :
    M ≤ 4 := by
  by_contra hgt
  have hM : 5 ≤ M := by omega
  have hall := forall_blockValue_eq_of_remainder_zero hz
  have hne : b :: rest ≠ [] := by simp
  have hlastMem : (b :: rest).getLast hne ∈ b :: rest := List.getLast_mem hne
  have hlastVal : blockValue ((b :: rest).getLast hne) = M :=
    hall _ hlastMem
  have hlastNe : (b :: rest).getLast hne ≠ [] :=
    (hT.2.1 _ hlastMem).1
  have hlastDig : ∀ d ∈ (b :: rest).getLast hne, d < 10 :=
    (hT.2.1 _ hlastMem).2
  let k := M / 5
  have hkpos : 1 ≤ k := by
    have : 5 ≤ M := hM
    omega
  have hnM : n = maxBlockCount (b :: rest) M * Nat.factorial M := by
    have hsplit := truncationSum_eq_count_add_remainder (b :: rest) M
    simpa [hS, hz] using hsplit
  have hdvdM : 10 ^ k ∣ Nat.factorial M := by
    have hmul : 5 * k ≤ M := Nat.mul_div_le M 5
    exact ten_pow_dvd_factorial_of_mul_le hmul
  have hdvdN : 10 ^ k ∣ n := by
    have : 10 ^ k ∣ maxBlockCount (b :: rest) M * Nat.factorial M :=
      Nat.dvd_trans hdvdM (Nat.dvd_mul_left _ _)
    simpa [hnM] using this
  have hmod : n % 10 ^ k = 0 := Nat.mod_eq_zero_of_dvd hdvdN
  have hkD : k ≤ digitLength n := by
    by_contra hgt
    have hlt : digitLength n < k := Nat.lt_of_not_ge hgt
    have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
    have hpow : 10 ^ digitLength n ≤ 10 ^ k :=
      Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hlt)
    have hnsmall : n < 10 ^ k := lt_of_lt_of_le hnlt hpow
    have : n = 0 := by
      have := Nat.mod_eq_of_lt hnsmall
      omega
    exact hn this
  have hzero := last_digits_zero_of_mod_eq_zero hn hkD hmod
  have hsuf := last_block_suffix hT hne
  let last := (b :: rest).getLast hne
  have hdrop :
      (decimalDigits n).drop (digitLength n - last.length) = last := by
    simpa [last, digitLength] using hsuf
  have hlenD : last.length ≤ digitLength n := by
    have hsuf' :
        (decimalDigits n).drop
            ((decimalDigits n).length - last.length) = last := by
      simpa [last, digitLength] using hsuf
    have hlenEq :
        last.length =
          ((decimalDigits n).drop
            ((decimalDigits n).length - last.length)).length := by
      simp [hsuf']
    have hleDrop :
        ((decimalDigits n).drop
          ((decimalDigits n).length - last.length)).length ≤
          (decimalDigits n).length := by
      simp [List.length_drop]
    have : last.length ≤ (decimalDigits n).length := by omega
    simpa [digitLength] using this
  by_cases hlen : last.length ≤ k
  · have hsub : ∀ d ∈ last, d = 0 := by
      intro d hd
      have hdLast :
          d ∈ (decimalDigits n).drop (digitLength n - last.length) := by
        simpa [hdrop] using hd
      have hdropEq :
          (decimalDigits n).drop (digitLength n - last.length) =
            ((decimalDigits n).drop (digitLength n - k)).drop
              (k - last.length) := by
        rw [List.drop_drop]
        congr 1
        omega
      have hdmem :
          d ∈ (decimalDigits n).drop (digitLength n - k) := by
        have : d ∈ ((decimalDigits n).drop (digitLength n - k)).drop
            (k - last.length) := by
          simpa [hdropEq] using hdLast
        exact List.mem_of_mem_drop this
      exact hzero d hdmem
    have hzeroVal : blockValue last = 0 :=
      blockValue_eq_zero_of_forall_zero hsub
    have : M = 0 := hlastVal.symm.trans hzeroVal
    have : M ≠ 0 := by simpa [hval] using leading_value_ne_zero hT hn
    omega
  · have hlen' : k ≤ last.length := Nat.le_of_not_ge hlen
    have hsuffixZero : ∀ d ∈ last.drop (last.length - k), d = 0 := by
      intro d hd
      have hlastDrop :
          last.drop (last.length - k) =
            (decimalDigits n).drop (digitLength n - k) := by
        calc
          last.drop (last.length - k)
              = ((decimalDigits n).drop (digitLength n - last.length)).drop
                  (last.length - k) := by
                rw [hdrop]
          _ = (decimalDigits n).drop
                (digitLength n - last.length + (last.length - k)) := by
                rw [List.drop_drop]
          _ = (decimalDigits n).drop (digitLength n - k) := by
                congr 1
                omega
      have hdmem :
          d ∈ (decimalDigits n).drop (digitLength n - k) := by
        simpa [hlastDrop] using hd
      exact hzero d hdmem
    have hmodLast : blockValue last % 10 ^ k = 0 :=
      blockValue_mod_pow_eq_zero_of_suffix_zero hlen' hsuffixZero
    have hmodM' : M % 10 ^ k = 0 := by
      rw [← hlastVal]
      exact hmodLast
    have hdvdMval : 10 ^ k ∣ M := Nat.dvd_of_mod_eq_zero hmodM'
    by_cases hsmall : M < 10 ^ k
    · have : M = 0 := Nat.eq_zero_of_dvd_of_lt hdvdMval hsmall
      omega
    · have hge : 10 ^ k ≤ M := Nat.le_of_not_gt hsmall
      by_cases hbig : 15 ≤ M
      · have hlt : M < 10 ^ k := lt_ten_pow_div_five hbig
        omega
      · have hkcases : k = 1 ∨ k = 2 := by
          have : M / 5 = 1 ∨ M / 5 = 2 := by omega
          simpa [k] using this
        rcases hkcases with hk1 | hk2
        · have : 10 ≤ M := by simpa [hk1] using hge
          have : M ≤ 9 := by
            have : M / 5 = 1 := by simpa [k] using hk1
            omega
          omega
        · have : 100 ≤ M := by simpa [hk2] using hge
          omega

theorem leading_value_ne_zero_of_small_remainder {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M) :
    M ≠ 0 := by
  simpa [hval] using leading_value_ne_zero hT hn

theorem leading_part_cases_of_small_remainder {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : remainderSum (b :: rest) M < leadingPlace n M) :
    ((maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M = M ∧
        M * leadingPlace n M ≤
          maxBlockCount (b :: rest) M * Nat.factorial M ∧
        maxBlockCount (b :: rest) M * Nat.factorial M <
          (M + 1) * leadingPlace n M) ∨
      ((maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M =
          M - 1 ∧
        (M - 1) * leadingPlace n M ≤
          maxBlockCount (b :: rest) M * Nat.factorial M ∧
        maxBlockCount (b :: rest) M * Nat.factorial M <
          M * leadingPlace n M) := by
  have hP : 0 < leadingPlace n M := leadingPlace_pos n M
  have hcases := leading_part_eq_self_or_pred hT hS hn hval hR
  rcases hcases with h | h
  · left
    exact ⟨h, leading_part_eq_self_interval hP h⟩
  · right
    have hM : 1 ≤ M := by
      have : M ≠ 0 := by simpa [hval] using leading_value_ne_zero hT hn
      omega
    exact ⟨h, leading_part_eq_pred_interval hP hM h⟩

theorem maxBlockCount_eq_one_or_ge_two {b : List ℕ} {rest : List (List ℕ)}
    {M : ℕ} (hval : blockValue b = M) :
    maxBlockCount (b :: rest) M = 1 ∨ 2 ≤ maxBlockCount (b :: rest) M := by
  have hpos : 1 ≤ maxBlockCount (b :: rest) M := maxBlockCount_pos hval
  omega

theorem remainder_block_value_le_pred {b c : List ℕ} {rest : List (List ℕ)}
    {M : ℕ}
    (hL : LeadingIsLargest (b :: rest))
    (hM : 2 ≤ M)
    (hval : blockValue b = M)
    (hc : c ∈ b :: rest)
    (hne : blockValue c ≠ M) :
    blockValue c ≤ M - 1 := by
  have hle : blockValue c ≤ blockValue b :=
    blockValue_le_of_leading_largest hL (by simpa [hval] using hM) hc
  have hleM : blockValue c ≤ M := by simpa [hval] using hle
  exact Nat.le_pred_of_lt (lt_of_le_of_ne hleM hne)

theorem remainderSum_le_remainder_blocks {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      ((b :: rest).length - maxBlockCount (b :: rest) M) *
        Nat.factorial (M - 1) :=
  remainderBound n M b rest hM hT hS hL hval

theorem exists_remainder_block_of_remainder_pos {bs : List (List ℕ)} {M : ℕ}
    (h : remainderSum bs M ≠ 0) :
    ∃ c ∈ bs, blockValue c ≠ M := by
  by_contra hnone
  have hall : ∀ c ∈ bs, blockValue c = M := by
    intro c hc
    by_contra hne
    exact hnone ⟨c, hc, hne⟩
  have hzero : remainderSum bs M = 0 := by
    have hfilter :
        bs.filter (fun b => decide (blockValue b ≠ M)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c hc
      simp [hall c hc]
    have hdef :
        remainderSum bs M =
          ((bs.filter fun b => decide (blockValue b ≠ M)).map
            blockFactorial).sum :=
      rfl
    rw [hdef, hfilter]
    simp
  exact h hzero

theorem remainder_ge_gap_of_leading_part_pred {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (_hQ :
      (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M =
        M - 1) :
    M * leadingPlace n M -
        maxBlockCount (b :: rest) M * Nat.factorial M ≤
      remainderSum (b :: rest) M := by
  have hge : M * leadingPlace n M ≤ n := by
    simpa [leadingPlace] using (prefix_window hT hn hval).2.1
  have hsplit := truncationSum_eq_count_add_remainder (b :: rest) M
  have hn' :
      n =
        maxBlockCount (b :: rest) M * Nat.factorial M +
          remainderSum (b :: rest) M := by
    simpa [hS] using hsplit
  have hle :
      maxBlockCount (b :: rest) M * Nat.factorial M ≤ n := by
    omega
  omega

theorem leading_part_interval_of_count_one {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hR : remainderSum (b :: rest) M < leadingPlace n M)
    (hm : maxBlockCount (b :: rest) M = 1) :
    (M * leadingPlace n M ≤ Nat.factorial M ∧
        Nat.factorial M < (M + 1) * leadingPlace n M) ∨
      ((M - 1) * leadingPlace n M ≤ Nat.factorial M ∧
        Nat.factorial M < M * leadingPlace n M) := by
  have hcases := leading_part_cases_of_small_remainder hT hS hn hval hR
  rcases hcases with h | h
  · left
    simpa [hm] using h.2
  · right
    simpa [hm] using h.2

theorem leadingPlace_ge_ten_of_longer {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hn : n ≠ 0)
    (hval : blockValue b = M)
    (hlt : digitLength M < digitLength n) :
    10 ≤ leadingPlace n M := by
  have hle : digitLength M ≤ digitLength n :=
    digitLength_leading_le hT hn hval
  have hdiff : 1 ≤ digitLength n - digitLength M := by omega
  have : 10 ^ 1 ≤ 10 ^ (digitLength n - digitLength M) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) hdiff
  simpa [leadingPlace] using this

/-- Leading values are bounded when the remainder is positive and below the
place value. -/
def LeadingPartPositiveRemainderBounded : Prop :=
  ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
    IsTruncation n (b :: rest) →
    truncationSum (b :: rest) = n →
    LeadingIsLargest (b :: rest) →
    blockValue b = M →
    remainderSum (b :: rest) M ≠ 0 →
    remainderSum (b :: rest) M < leadingPlace n M →
      M ≤ B

theorem leadingPartBounded_of_positiveRemainder
    (hB : LeadingPartPositiveRemainderBounded) : LeadingPartBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨max 4 B, ?_⟩
  intro n M b rest hT hS hL hval hR
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hn : n ≠ 0 := ne_zero_of_leadingLargestWithValue hmem
  by_cases hz : remainderSum (b :: rest) M = 0
  · exact le_trans
      (remainder_zero_leading_value_le_four hT hS hn hval hz)
      (le_max_left _ _)
  · exact le_trans (hB n M b rest hT hS hL hval hz hR) (le_max_right _ _)

theorem nonPalindromicLeadingPartBounded_of_positiveRemainder
    (hB : LeadingPartPositiveRemainderBounded) :
    NonPalindromicLeadingPartBounded :=
  nonPalindromicLeadingPartBounded_of_leadingPartBounded
    (leadingPartBounded_of_positiveRemainder hB)

theorem leadingValueBounded_of_remainder_and_positiveRemainder
    (hR : RemainderBelowPlace)
    (hB : LeadingPartPositiveRemainderBounded) : LeadingValueBounded :=
  leadingValueBounded_of_remainder_and_leadingPart hR
    (leadingPartBounded_of_positiveRemainder hB)

theorem leadingValueBounded_of_largeRemainder_and_positiveRemainder
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hB : LeadingPartPositiveRemainderBounded) : LeadingValueBounded :=
  leadingValueBounded_of_largeRemainder_and_leadingPart hL
    (leadingPartBounded_of_positiveRemainder hB)

theorem leadingLargestFinite_of_leading_value_gap_positiveRemainder
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hB : LeadingPartPositiveRemainderBounded) : LeadingLargestFinite :=
  leadingLargestFinite_of_leading_value_gap hL
    (leadingPartBounded_of_positiveRemainder hB)

theorem prefixWindowBoundsLeadingValue_of_eventually_and_positiveRemainder
    (h : LargeRemainderEventuallyImpossible)
    (hB : LeadingPartPositiveRemainderBounded) :
    PrefixWindowBoundsLeadingValue :=
  prefixWindowBoundsLeadingValue_of_eventually_and_leadingPart h
    (leadingPartBounded_of_positiveRemainder hB)

/-- A bound on the leading part of `m * M!` gives `LeadingPartBounded`. -/
theorem leadingPartBounded_of_leading_part_quotient
    (hQ : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤
          B) :
    LeadingPartBounded :=
  leadingPartBounded_of_quotient_bound hQ

theorem nonPalindromicLeadingPartBounded_of_quotient_bound
    (hQ : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤
          B) :
    NonPalindromicLeadingPartBounded :=
  nonPalindromicLeadingPartBounded_of_leadingPartBounded
    (leadingPartBounded_of_leading_part_quotient hQ)

theorem leadingValueBounded_of_remainder_and_quotient_bound
    (hR : RemainderBelowPlace)
    (hQ : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤
          B) :
    LeadingValueBounded :=
  leadingValueBounded_of_remainder_and_leadingPart hR
    (leadingPartBounded_of_leading_part_quotient hQ)

theorem leadingValueBounded_of_largeRemainder_and_quotient_bound
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hQ : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤
          B) :
    LeadingValueBounded :=
  leadingValueBounded_of_largeRemainder_and_leadingPart hL
    (leadingPartBounded_of_leading_part_quotient hQ)

theorem leadingLargestFinite_of_leading_value_gap_quotient_bound
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hQ : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤
          B) :
    LeadingLargestFinite :=
  leadingLargestFinite_of_leading_value_gap hL
    (leadingPartBounded_of_leading_part_quotient hQ)

theorem prefixWindowBoundsLeadingValue_of_largeRemainderBound_and_quotient_bound
    (hQ : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤
          B)
    (hL : PrefixWindowLargeRemainderBounded) :
    PrefixWindowBoundsLeadingValue :=
  prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound
    (leadingPartBounded_of_leading_part_quotient hQ) hL

theorem prefixWindowBoundsLeadingValue_of_eventually_and_quotient_bound
    (h : LargeRemainderEventuallyImpossible)
    (hQ : ∃ B : ℕ, ∀ (n M : ℕ) (b : List ℕ) (rest : List (List ℕ)),
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      remainderSum (b :: rest) M < leadingPlace n M →
        (maxBlockCount (b :: rest) M * Nat.factorial M) / leadingPlace n M ≤
          B) :
    PrefixWindowBoundsLeadingValue :=
  prefixWindowBoundsLeadingValue_of_eventually_and_leadingPart h
    (leadingPartBounded_of_leading_part_quotient hQ)

theorem nonPalindromicLeadingPartBounded_of_leadingPart
    (hB : LeadingPartBounded) : NonPalindromicLeadingPartBounded :=
  nonPalindromicLeadingPartBounded_of_leadingPartBounded hB

theorem leadingValueBounded_of_remainder_and_leadingPartBound
    (hR : RemainderBelowPlace) (hB : LeadingPartBounded) :
    LeadingValueBounded :=
  leadingValueBounded_of_remainder_and_leadingPart hR hB

theorem leadingValueBounded_of_largeRemainder_and_leadingPartBound
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hB : LeadingPartBounded) : LeadingValueBounded :=
  leadingValueBounded_of_largeRemainder_and_leadingPart hL hB

theorem leadingLargestFinite_of_leading_value_gap_leadingPart
    (hL : LargeRemainderCannotChangeLeadingDigits)
    (hB : LeadingPartBounded) : LeadingLargestFinite :=
  leadingLargestFinite_of_leading_value_gap hL hB

theorem prefixWindowBoundsLeadingValue_of_largeRemainderBound_and_leadingPart
    (hB : LeadingPartBounded) (hL : PrefixWindowLargeRemainderBounded) :
    PrefixWindowBoundsLeadingValue :=
  prefixWindowBoundsLeadingValue_of_leadingPart_and_largeRemainderBound hB hL

theorem prefixWindowBoundsLeadingValue_of_eventually_and_leadingPartBound
    (h : LargeRemainderEventuallyImpossible) (hB : LeadingPartBounded) :
    PrefixWindowBoundsLeadingValue :=
  prefixWindowBoundsLeadingValue_of_eventually_and_leadingPart h hB

end A182478
