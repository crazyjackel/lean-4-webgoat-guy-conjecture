import Project.Workspace.TrailingLargest.Basic

/-!
# Prime factorial moduli

Divisibility of a block factorial depends on the size of the block value.
It does not depend on whether that value is prime or composite. A lower bound
on every block value therefore forces the corresponding divisibility of the
member. When every block value reaches the survival threshold for `10 ^ m`,
the trailing residue modulo `10 ^ m` is `0`. A trailing value at least `5`
cannot have every block value at least `5 * digitLength T`.
-/

namespace A182478

theorem dvd_factorial_of_pos_le {d k : ℕ} (hd : 0 < d) (hle : d ≤ k) :
    d ∣ Nat.factorial k :=
  Nat.dvd_factorial hd hle

theorem dvd_list_sum {d : ℕ} {l : List ℕ} (h : ∀ a ∈ l, d ∣ a) : d ∣ l.sum := by
  induction l with
  | nil =>
    simp
  | cons x xs ih =>
    have hx : d ∣ x := h x (by simp)
    have hxs : ∀ a ∈ xs, d ∣ a := fun a ha => h a (by simp [ha])
    simpa using Nat.dvd_add hx (ih hxs)

/-- If every block value is at least `G`, and `0 < d ≤ G`, then `d` divides
every block factorial. -/
theorem dvd_blockFactorial_of_lower_bound {d G : ℕ} {b : List ℕ}
    (hd : 0 < d) (hdG : d ≤ G) (hG : G ≤ blockValue b) :
    d ∣ blockFactorial b :=
  dvd_factorial_of_pos_le hd (le_trans hdG hG)

theorem dvd_truncationSum_of_block_lower_bound {d G : ℕ} {bs : List (List ℕ)}
    (hd : 0 < d) (hdG : d ≤ G)
    (hG : ∀ b ∈ bs, G ≤ blockValue b) :
    d ∣ truncationSum bs := by
  refine dvd_list_sum ?_
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact dvd_blockFactorial_of_lower_bound hd hdG (hG b hb)

theorem dvd_member_of_block_lower_bound {n d G : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, G ≤ blockValue b)
    (hd : 0 < d) (hdG : d ≤ G) :
    d ∣ n := by
  simpa [hS] using dvd_truncationSum_of_block_lower_bound hd hdG hG

theorem ten_pow_dvd_blockFactorial_of_lower_bound {m G : ℕ} {b : List ℕ}
    (hmG : 5 * m ≤ G) (hG : G ≤ blockValue b) :
    10 ^ m ∣ blockFactorial b :=
  ten_pow_dvd_factorial_of_mul_le (le_trans hmG hG)

theorem ten_pow_dvd_truncationSum_of_block_lower_bound {m G : ℕ}
    {bs : List (List ℕ)}
    (hmG : 5 * m ≤ G)
    (hG : ∀ b ∈ bs, G ≤ blockValue b) :
    10 ^ m ∣ truncationSum bs := by
  refine dvd_list_sum ?_
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact ten_pow_dvd_blockFactorial_of_lower_bound hmG (hG b hb)

theorem ten_pow_dvd_member_of_block_lower_bound {n m G : ℕ}
    {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, G ≤ blockValue b)
    (hmG : 5 * m ≤ G) :
    10 ^ m ∣ n := by
  simpa [hS] using ten_pow_dvd_truncationSum_of_block_lower_bound hmG hG

theorem survivingFactorialSum_eq_zero_of_all_dvd {bs : List (List ℕ)} {m : ℕ}
    (h : ∀ b ∈ bs, 10 ^ m ∣ blockFactorial b) :
    survivingFactorialSum bs m = 0 := by
  have hfilter :
      bs.filter (fun b => decide (¬ 10 ^ m ∣ blockFactorial b)) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro b hb
    have hdvd := h b hb
    simp [hdvd]
  unfold survivingFactorialSum
  rw [hfilter]
  simp

theorem survivingFactorialSum_eq_zero_of_block_lower_bound {m G : ℕ}
    {bs : List (List ℕ)}
    (hmG : 5 * m ≤ G)
    (hG : ∀ b ∈ bs, G ≤ blockValue b) :
    survivingFactorialSum bs m = 0 :=
  survivingFactorialSum_eq_zero_of_all_dvd fun b hb =>
    ten_pow_dvd_blockFactorial_of_lower_bound hmG (hG b hb)

/-- When every block value reaches the survival threshold for `10 ^ m`, the
trailing residue modulo `10 ^ m` is `0`. -/
theorem trailing_mod_eq_zero_of_block_lower_bound
    {n T G m : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hval : blockValue b = T)
    (hG : ∀ c ∈ init ++ [b], G ≤ blockValue c)
    (hmG : 5 * m ≤ G)
    (hm : m ≤ b.length) :
    T % 10 ^ m = 0 := by
  have hdvd : 10 ^ m ∣ n :=
    ten_pow_dvd_member_of_block_lower_bound hS hG hmG
  have hmod : n % 10 ^ m = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have htrail := trailing_mod_pow_eq hT hm
  simpa [hval, hmod] using htrail

theorem ten_dvd_member_of_block_lower_bound_five {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 5 ≤ blockValue b) :
    10 ∣ n := by
  have := ten_pow_dvd_member_of_block_lower_bound (m := 1) hS hG (by simp)
  simpa using this

theorem last_digit_eq_zero_of_block_lower_bound_five {n : ℕ}
    {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 5 ≤ blockValue b) :
    n % 10 = 0 :=
  Nat.mod_eq_zero_of_dvd (ten_dvd_member_of_block_lower_bound_five hS hG)

theorem trailing_last_digit_eq_zero_of_block_lower_bound_five
    {n T : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hval : blockValue b = T)
    (hG : ∀ c ∈ init ++ [b], 5 ≤ blockValue c) :
    T % 10 = 0 := by
  have hlen : 1 ≤ b.length := List.length_pos_iff.mpr (hT.2.1 b (by simp)).1
  have := trailing_mod_eq_zero_of_block_lower_bound (G := 5) (m := 1)
    hT hS hval hG (by simp) hlen
  simpa using this

/-- A trailing value at least `5` cannot have every block value at least
`5 * digitLength T`. The trailing residue would be `0`, which forces the
trailing value to be `0`. -/
theorem not_all_blocks_ge_survival_threshold
    {n T : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hT : IsTruncation n (init ++ [b]))
    (hS : truncationSum (init ++ [b]) = n)
    (hval : blockValue b = T)
    (hge : 5 ≤ T)
    (hG : ∀ c ∈ init ++ [b], 5 * digitLength T ≤ blockValue c) :
    False := by
  have hlen : digitLength T ≤ b.length := by
    have := trailing_block_length_ge_digitLength_of_truncation hT
      (by omega : blockValue b ≠ 0)
    simpa [hval] using this
  have hmod : T % 10 ^ digitLength T = 0 :=
    trailing_mod_eq_zero_of_block_lower_bound hT hS hval hG le_rfl hlen
  have hlt : T < 10 ^ digitLength T := lt_pow_digitLength T
  have hzero : T = 0 := by
    have := Nat.mod_eq_of_lt hlt
    omega
  omega

/-- A value less than `5` has factorial less than `5!`. -/
theorem factorial_lt_five_factorial_of_lt_five {k : ℕ} (hk : k < 5) :
    Nat.factorial k < Nat.factorial 5 := by
  have hk4 : k ≤ 4 := Nat.le_of_lt_succ hk
  have hle : Nat.factorial k ≤ Nat.factorial 4 := Nat.factorial_le hk4
  have h4 : Nat.factorial 4 = 24 := by decide
  have h5 : Nat.factorial 5 = 120 := by decide
  omega

/-- A value at least `5` has factorial at least `5!`. -/
theorem five_factorial_le_factorial_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    Nat.factorial 5 ≤ Nat.factorial k :=
  Nat.factorial_le hk

theorem factorial_lt_five_factorial_iff {k : ℕ} :
    Nat.factorial k < Nat.factorial 5 ↔ k < 5 := by
  constructor
  · intro h
    by_contra hge
    have : 5 ≤ k := Nat.le_of_not_gt hge
    exact Nat.not_lt_of_ge (five_factorial_le_factorial_of_five_le this) h
  · exact factorial_lt_five_factorial_of_lt_five

/-- A block of value at least `5` contributes `0` to the last digit. -/
theorem blockFactorial_mod10_eq_zero_of_five_le {b : List ℕ}
    (h : 5 ≤ blockValue b) :
    blockFactorial b % 10 = 0 :=
  Nat.mod_eq_zero_of_dvd
    (by simpa [blockFactorial] using ten_dvd_factorial_of_five_le h)

/-- Values less than `5` control the last digit completely. -/
theorem last_digit_controlled_by_values_lt_five {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 10 = smallFactorialSum bs % 10 :=
  member_mod10_eq_smallFactorialSum hS

theorem smallFactorialSum_eq_zero_of_forall_ge_five {bs : List (List ℕ)}
    (h : ∀ b ∈ bs, 5 ≤ blockValue b) :
    smallFactorialSum bs = 0 := by
  have hfilter :
      bs.filter (fun b => decide (blockValue b < 5)) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    intro b hb
    have : ¬ blockValue b < 5 := Nat.not_lt.mpr (h b hb)
    simp [this]
  unfold smallFactorialSum
  rw [hfilter]
  simp

theorem last_digit_zero_of_forall_blockValue_ge_five {n : ℕ}
    {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (hG : ∀ b ∈ bs, 5 ≤ blockValue b) :
    n % 10 = 0 :=
  last_digit_eq_zero_of_block_lower_bound_five hS hG

/-- A nonzero last digit requires a block of value less than `5`. -/
theorem exists_blockValue_lt_five_of_last_digit_ne_zero {n : ℕ}
    {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (hne : n % 10 ≠ 0) :
    ∃ b ∈ bs, blockValue b < 5 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ b ∈ bs, 5 ≤ blockValue b := hnone
  exact hne (last_digit_zero_of_forall_blockValue_ge_five hS hall)

/-- A last digit of `0` means the values less than `5` contribute a multiple
of `10`. This does not by itself force such a block to occur. -/
theorem smallFactorialSum_mod10_eq_zero_of_last_digit_zero {n : ℕ}
    {bs : List (List ℕ)}
    (hS : truncationSum bs = n)
    (h0 : n % 10 = 0) :
    smallFactorialSum bs % 10 = 0 := by
  have hctrl := last_digit_controlled_by_values_lt_five hS
  omega

/-- Number of blocks whose value equals `v`. -/
def countBlockValue (bs : List (List ℕ)) (v : ℕ) : ℕ :=
  (bs.filter fun b => decide (blockValue b = v)).length

/-- Number of blocks whose value is `0` or `1`. -/
def countBlockValueLeOne (bs : List (List ℕ)) : ℕ :=
  countBlockValue bs 0 + countBlockValue bs 1

/-- Sum of the factorials of blocks whose value is less than `m`. -/
def valueLtFactorialSum (bs : List (List ℕ)) (m : ℕ) : ℕ :=
  ((bs.filter fun b => decide (blockValue b < m)).map blockFactorial).sum

theorem blockFactorial_mod_eq_zero_of_le_value {m : ℕ} {b : List ℕ}
    (hm : 0 < m) (hle : m ≤ blockValue b) :
    blockFactorial b % m = 0 :=
  Nat.mod_eq_zero_of_dvd
    (by simpa [blockFactorial] using dvd_factorial_of_pos_le hm hle)

theorem sum_mod_eq_valueLtFactorialSum (bs : List (List ℕ)) {m : ℕ}
    (hm : 0 < m) :
    (bs.map blockFactorial).sum % m = valueLtFactorialSum bs m % m := by
  induction bs with
  | nil =>
    simp [valueLtFactorialSum]
  | cons b rest ih =>
    by_cases hsmall : blockValue b < m
    · simp [valueLtFactorialSum, hsmall]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
      simp [valueLtFactorialSum]
    · have hge : m ≤ blockValue b := Nat.le_of_not_gt hsmall
      have hzero : blockFactorial b % m = 0 :=
        blockFactorial_mod_eq_zero_of_le_value hm hge
      simp [valueLtFactorialSum, hsmall]
      rw [Nat.add_mod, hzero, ih]
      simp [valueLtFactorialSum]

/-- The member is congruent modulo `m` to the factorials of blocks whose
value is less than `m`. -/
theorem member_mod_eq_valueLtFactorialSum {n m : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) (hm : 0 < m) :
    n % m = valueLtFactorialSum bs m % m := by
  have hsum := sum_mod_eq_valueLtFactorialSum bs hm
  have htrunc : truncationSum bs % m = valueLtFactorialSum bs m % m := by
    simpa [truncationSum] using hsum
  simpa [hS] using htrunc

theorem countBlockValue_cons_eq (b : List ℕ) (rest : List (List ℕ)) (v : ℕ)
    (h : blockValue b = v) :
    countBlockValue (b :: rest) v = countBlockValue rest v + 1 := by
  simp [countBlockValue, h]

theorem countBlockValue_cons_ne (b : List ℕ) (rest : List (List ℕ)) (v : ℕ)
    (h : blockValue b ≠ v) :
    countBlockValue (b :: rest) v = countBlockValue rest v := by
  simp [countBlockValue, h]

theorem countBlockValueLeOne_cons_le (b : List ℕ) (rest : List (List ℕ))
    (h : blockValue b ≤ 1) :
    countBlockValueLeOne (b :: rest) = countBlockValueLeOne rest + 1 := by
  have hcases : blockValue b = 0 ∨ blockValue b = 1 := by omega
  rcases hcases with h0 | h1
  · have hne : blockValue b ≠ 1 := by omega
    simp [countBlockValueLeOne, countBlockValue, h0]
    omega
  · have hne : blockValue b ≠ 0 := by omega
    simp [countBlockValueLeOne, countBlockValue, h1]
    omega

theorem countBlockValueLeOne_cons_gt (b : List ℕ) (rest : List (List ℕ))
    (h : ¬ blockValue b ≤ 1) :
    countBlockValueLeOne (b :: rest) = countBlockValueLeOne rest := by
  have h0 : blockValue b ≠ 0 := by omega
  have h1 : blockValue b ≠ 1 := by omega
  simp [countBlockValueLeOne, countBlockValue, h0, h1]

theorem smallFactorialSum_cons (b : List ℕ) (rest : List (List ℕ)) :
    smallFactorialSum (b :: rest) =
      (if blockValue b < 5 then blockFactorial b else 0) +
        smallFactorialSum rest := by
  by_cases h : blockValue b < 5
  · simp [smallFactorialSum, h]
  · simp [smallFactorialSum, h]

theorem valueLtFactorialSum_cons (b : List ℕ) (rest : List (List ℕ)) (m : ℕ) :
    valueLtFactorialSum (b :: rest) m =
      (if blockValue b < m then blockFactorial b else 0) +
        valueLtFactorialSum rest m := by
  by_cases h : blockValue b < m
  · simp [valueLtFactorialSum, h]
  · simp [valueLtFactorialSum, h]

theorem factorial_zero_eq : Nat.factorial 0 = 1 := by decide
theorem factorial_one_eq : Nat.factorial 1 = 1 := by decide
theorem factorial_two_eq : Nat.factorial 2 = 2 := by decide
theorem factorial_three_eq : Nat.factorial 3 = 6 := by decide
theorem factorial_four_eq : Nat.factorial 4 = 24 := by decide
theorem factorial_five_eq : Nat.factorial 5 = 120 := by decide

theorem smallFactorialSum_eq_counts (bs : List (List ℕ)) :
    smallFactorialSum bs =
      countBlockValueLeOne bs +
        countBlockValue bs 2 * 2 +
        countBlockValue bs 3 * 6 +
        countBlockValue bs 4 * 24 := by
  induction bs with
  | nil =>
    simp [smallFactorialSum, countBlockValueLeOne, countBlockValue]
  | cons b rest ih =>
    rw [smallFactorialSum_cons, ih]
    by_cases hsmall : blockValue b < 5
    · have hle : blockValue b ≤ 4 := Nat.le_of_lt_succ hsmall
      interval_cases hval : blockValue b
      · have h01 : blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_le b rest h01,
          countBlockValue_cons_ne b rest 2 (by omega),
          countBlockValue_cons_ne b rest 3 (by omega),
          countBlockValue_cons_ne b rest 4 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have h01 : blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_le b rest h01,
          countBlockValue_cons_ne b rest 2 (by omega),
          countBlockValue_cons_ne b rest 3 (by omega),
          countBlockValue_cons_ne b rest 4 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have hgt : ¬ blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_gt b rest hgt,
          countBlockValue_cons_eq b rest 2 hval,
          countBlockValue_cons_ne b rest 3 (by omega),
          countBlockValue_cons_ne b rest 4 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have hgt : ¬ blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_gt b rest hgt,
          countBlockValue_cons_ne b rest 2 (by omega),
          countBlockValue_cons_eq b rest 3 hval,
          countBlockValue_cons_ne b rest 4 (by omega)]
        simp [blockFactorial, hval, factorial_three_eq]
        omega
      · have hgt : ¬ blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_gt b rest hgt,
          countBlockValue_cons_ne b rest 2 (by omega),
          countBlockValue_cons_ne b rest 3 (by omega),
          countBlockValue_cons_eq b rest 4 hval]
        simp [blockFactorial, hval, factorial_four_eq]
        omega
    · have hge : 5 ≤ blockValue b := Nat.le_of_not_gt hsmall
      have hgt : ¬ blockValue b ≤ 1 := by omega
      rw [if_neg hsmall, countBlockValueLeOne_cons_gt b rest hgt,
        countBlockValue_cons_ne b rest 2 (by omega),
        countBlockValue_cons_ne b rest 3 (by omega),
        countBlockValue_cons_ne b rest 4 (by omega)]
      omega

theorem valueLtFactorialSum_two_eq (bs : List (List ℕ)) :
    valueLtFactorialSum bs 2 = countBlockValueLeOne bs := by
  induction bs with
  | nil =>
    simp [valueLtFactorialSum, countBlockValueLeOne, countBlockValue]
  | cons b rest ih =>
    rw [valueLtFactorialSum_cons, ih]
    by_cases hsmall : blockValue b < 2
    · have h01 : blockValue b ≤ 1 := Nat.le_of_lt_succ hsmall
      rw [if_pos hsmall, countBlockValueLeOne_cons_le b rest h01]
      have hfac : blockFactorial b = 1 := by
        have hc : blockValue b = 0 ∨ blockValue b = 1 := by omega
        rcases hc with h0 | h1
        · simp [blockFactorial, h0]
        · simp [blockFactorial, h1]
      omega
    · have hgt : ¬ blockValue b ≤ 1 := by
        have : 2 ≤ blockValue b := Nat.le_of_not_gt hsmall
        omega
      rw [if_neg hsmall, countBlockValueLeOne_cons_gt b rest hgt]
      omega

theorem valueLtFactorialSum_three_eq (bs : List (List ℕ)) :
    valueLtFactorialSum bs 3 =
      countBlockValueLeOne bs + countBlockValue bs 2 * 2 := by
  induction bs with
  | nil =>
    simp [valueLtFactorialSum, countBlockValueLeOne, countBlockValue]
  | cons b rest ih =>
    rw [valueLtFactorialSum_cons, ih]
    by_cases hsmall : blockValue b < 3
    · have hle : blockValue b ≤ 2 := Nat.le_of_lt_succ hsmall
      interval_cases hval : blockValue b
      · have h01 : blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_le b rest h01,
          countBlockValue_cons_ne b rest 2 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have h01 : blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_le b rest h01,
          countBlockValue_cons_ne b rest 2 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have hgt : ¬ blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_gt b rest hgt,
          countBlockValue_cons_eq b rest 2 hval]
        simp [blockFactorial, hval]
        omega
    · have hge : 3 ≤ blockValue b := Nat.le_of_not_gt hsmall
      have hgt : ¬ blockValue b ≤ 1 := by omega
      rw [if_neg hsmall, countBlockValueLeOne_cons_gt b rest hgt,
        countBlockValue_cons_ne b rest 2 (by omega)]
      omega

theorem valueLtFactorialSum_four_eq (bs : List (List ℕ)) :
    valueLtFactorialSum bs 4 =
      countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 * 6 := by
  induction bs with
  | nil =>
    simp [valueLtFactorialSum, countBlockValueLeOne, countBlockValue]
  | cons b rest ih =>
    rw [valueLtFactorialSum_cons, ih]
    by_cases hsmall : blockValue b < 4
    · have hle : blockValue b ≤ 3 := Nat.le_of_lt_succ hsmall
      interval_cases hval : blockValue b
      · have h01 : blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_le b rest h01,
          countBlockValue_cons_ne b rest 2 (by omega),
          countBlockValue_cons_ne b rest 3 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have h01 : blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_le b rest h01,
          countBlockValue_cons_ne b rest 2 (by omega),
          countBlockValue_cons_ne b rest 3 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have hgt : ¬ blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_gt b rest hgt,
          countBlockValue_cons_eq b rest 2 hval,
          countBlockValue_cons_ne b rest 3 (by omega)]
        simp [blockFactorial, hval]
        omega
      · have hgt : ¬ blockValue b ≤ 1 := by omega
        rw [if_pos hsmall, countBlockValueLeOne_cons_gt b rest hgt,
          countBlockValue_cons_ne b rest 2 (by omega),
          countBlockValue_cons_eq b rest 3 hval]
        simp [blockFactorial, hval, factorial_three_eq]
        omega
    · have hge : 4 ≤ blockValue b := Nat.le_of_not_gt hsmall
      have hgt : ¬ blockValue b ≤ 1 := by omega
      rw [if_neg hsmall, countBlockValueLeOne_cons_gt b rest hgt,
        countBlockValue_cons_ne b rest 2 (by omega),
        countBlockValue_cons_ne b rest 3 (by omega)]
      omega

theorem valueLtFactorialSum_five_eq (bs : List (List ℕ)) :
    valueLtFactorialSum bs 5 = smallFactorialSum bs := by
  simp [valueLtFactorialSum, smallFactorialSum]

theorem valueLtFactorialSum_six_eq (bs : List (List ℕ)) :
    valueLtFactorialSum bs 6 =
      smallFactorialSum bs + countBlockValue bs 5 * 120 := by
  induction bs with
  | nil =>
    simp [valueLtFactorialSum, smallFactorialSum, countBlockValue]
  | cons b rest ih =>
    rw [valueLtFactorialSum_cons, smallFactorialSum_cons, ih]
    by_cases h6 : blockValue b < 6
    · by_cases h5 : blockValue b < 5
      · rw [if_pos h6, if_pos h5, countBlockValue_cons_ne b rest 5 (by omega)]
        omega
      · have heq : blockValue b = 5 := by
          have : 5 ≤ blockValue b := Nat.le_of_not_gt h5
          omega
        rw [if_pos h6, if_neg h5, countBlockValue_cons_eq b rest 5 heq]
        simp [blockFactorial, heq, factorial_five_eq]
        omega
    · have hge : 6 ≤ blockValue b := Nat.le_of_not_gt h6
      have h5 : ¬ blockValue b < 5 := by omega
      rw [if_neg h6, if_neg h5, countBlockValue_cons_ne b rest 5 (by omega)]
      omega

theorem valueLtFactorialSum_nine_eq (bs : List (List ℕ)) :
    valueLtFactorialSum bs 9 =
      smallFactorialSum bs + countBlockValue bs 5 * 120 +
        countBlockValue bs 6 * Nat.factorial 6 +
        countBlockValue bs 7 * Nat.factorial 7 +
        countBlockValue bs 8 * Nat.factorial 8 := by
  induction bs with
  | nil =>
    simp [valueLtFactorialSum, smallFactorialSum, countBlockValue]
  | cons b rest ih =>
    rw [valueLtFactorialSum_cons, smallFactorialSum_cons, ih]
    by_cases h9 : blockValue b < 9
    · by_cases h5 : blockValue b < 5
      · rw [if_pos h9, if_pos h5,
          countBlockValue_cons_ne b rest 5 (by omega),
          countBlockValue_cons_ne b rest 6 (by omega),
          countBlockValue_cons_ne b rest 7 (by omega),
          countBlockValue_cons_ne b rest 8 (by omega)]
        omega
      · have hle : blockValue b ≤ 8 := Nat.le_of_lt_succ h9
        have hge : 5 ≤ blockValue b := Nat.le_of_not_gt h5
        interval_cases hval : blockValue b
        · rw [if_pos h9, if_neg h5,
            countBlockValue_cons_eq b rest 5 hval,
            countBlockValue_cons_ne b rest 6 (by omega),
            countBlockValue_cons_ne b rest 7 (by omega),
            countBlockValue_cons_ne b rest 8 (by omega)]
          simp [blockFactorial, hval, factorial_five_eq]
          omega
        · rw [if_pos h9, if_neg h5,
            countBlockValue_cons_ne b rest 5 (by omega),
            countBlockValue_cons_eq b rest 6 hval,
            countBlockValue_cons_ne b rest 7 (by omega),
            countBlockValue_cons_ne b rest 8 (by omega)]
          simp [blockFactorial, hval]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · rw [if_pos h9, if_neg h5,
            countBlockValue_cons_ne b rest 5 (by omega),
            countBlockValue_cons_ne b rest 6 (by omega),
            countBlockValue_cons_eq b rest 7 hval,
            countBlockValue_cons_ne b rest 8 (by omega)]
          simp [blockFactorial, hval]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · rw [if_pos h9, if_neg h5,
            countBlockValue_cons_ne b rest 5 (by omega),
            countBlockValue_cons_ne b rest 6 (by omega),
            countBlockValue_cons_ne b rest 7 (by omega),
            countBlockValue_cons_eq b rest 8 hval]
          simp [blockFactorial, hval]
          rw [Nat.add_mul, Nat.one_mul]
          omega
    · have hge : 9 ≤ blockValue b := Nat.le_of_not_gt h9
      have h5 : ¬ blockValue b < 5 := by omega
      rw [if_neg h9, if_neg h5,
        countBlockValue_cons_ne b rest 5 (by omega),
        countBlockValue_cons_ne b rest 6 (by omega),
        countBlockValue_cons_ne b rest 7 (by omega),
        countBlockValue_cons_ne b rest 8 (by omega)]
      omega

theorem dvd_factorial_six_eight : 8 ∣ Nat.factorial 6 := by decide
theorem dvd_factorial_seven_eight : 8 ∣ Nat.factorial 7 := by decide
theorem dvd_factorial_six_nine : 9 ∣ Nat.factorial 6 := by decide
theorem dvd_factorial_seven_nine : 9 ∣ Nat.factorial 7 := by decide
theorem dvd_factorial_eight_nine : 9 ∣ Nat.factorial 8 := by decide
theorem dvd_factorial_four_eight : 8 ∣ Nat.factorial 4 := by decide
theorem dvd_factorial_five_eight : 8 ∣ Nat.factorial 5 := by decide

theorem valueLtFactorialSum_eight_mod (bs : List (List ℕ)) :
    valueLtFactorialSum bs 8 % 8 = valueLtFactorialSum bs 4 % 8 := by
  induction bs with
  | nil =>
    simp [valueLtFactorialSum]
  | cons b rest ih =>
    rw [valueLtFactorialSum_cons, valueLtFactorialSum_cons]
    by_cases h4 : blockValue b < 4
    · have h8 : blockValue b < 8 := lt_trans h4 (by decide)
      rw [if_pos h8, if_pos h4]
      calc
        (blockFactorial b + valueLtFactorialSum rest 8) % 8
            = (blockFactorial b % 8 + valueLtFactorialSum rest 8 % 8) % 8 := by
              rw [Nat.add_mod]
        _ = (blockFactorial b % 8 + valueLtFactorialSum rest 4 % 8) % 8 := by
              rw [ih]
        _ = (blockFactorial b + valueLtFactorialSum rest 4) % 8 := by
              rw [← Nat.add_mod]
    · rw [if_neg h4]
      by_cases h8 : blockValue b < 8
      · rw [if_pos h8]
        have hge : 4 ≤ blockValue b := Nat.le_of_not_gt h4
        have hle : blockValue b ≤ 7 := Nat.le_of_lt_succ h8
        have hdvd : 8 ∣ blockFactorial b := by
          interval_cases hval : blockValue b
          · simpa [blockFactorial, hval] using dvd_factorial_four_eight
          · simpa [blockFactorial, hval] using dvd_factorial_five_eight
          · simpa [blockFactorial, hval] using dvd_factorial_six_eight
          · simpa [blockFactorial, hval] using dvd_factorial_seven_eight
        have hzero : blockFactorial b % 8 = 0 := Nat.mod_eq_zero_of_dvd hdvd
        calc
          (blockFactorial b + valueLtFactorialSum rest 8) % 8
              = (blockFactorial b % 8 + valueLtFactorialSum rest 8 % 8) % 8 := by
                rw [Nat.add_mod]
          _ = (0 + valueLtFactorialSum rest 4 % 8) % 8 := by rw [hzero, ih]
          _ = valueLtFactorialSum rest 4 % 8 := by simp
          _ = (0 + valueLtFactorialSum rest 4) % 8 := by simp
      · rw [if_neg h8]
        simpa using ih

theorem mod_add_of_dvd {a b m : ℕ} (h : m ∣ b) : (a + b) % m = a % m := by
  have hb : b % m = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, hb]
  simp

theorem member_mod_two_eq_count {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 2 = countBlockValueLeOne bs % 2 := by
  have h := member_mod_eq_valueLtFactorialSum hS (by decide : 0 < 2)
  simpa [valueLtFactorialSum_two_eq] using h

theorem member_mod_three_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 3 = (countBlockValueLeOne bs + countBlockValue bs 2 * 2) % 3 := by
  have h := member_mod_eq_valueLtFactorialSum hS (by decide : 0 < 3)
  simpa [valueLtFactorialSum_three_eq] using h

theorem member_mod_four_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 4 =
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 * 6) % 4 := by
  have h := member_mod_eq_valueLtFactorialSum hS (by decide : 0 < 4)
  simpa [valueLtFactorialSum_four_eq] using h

theorem member_mod_five_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 5 =
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 * 6 + countBlockValue bs 4 * 24) % 5 := by
  have h := member_mod_eq_valueLtFactorialSum hS (by decide : 0 < 5)
  rw [h, valueLtFactorialSum_five_eq, smallFactorialSum_eq_counts]

theorem member_mod_six_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 6 = (countBlockValueLeOne bs + countBlockValue bs 2 * 2) % 6 := by
  have h := member_mod_eq_valueLtFactorialSum hS (by decide : 0 < 6)
  rw [h, valueLtFactorialSum_six_eq, smallFactorialSum_eq_counts]
  have hdvd3 : 6 ∣ countBlockValue bs 3 * 6 := dvd_mul_left 6 _
  have hdvd4 : 6 ∣ countBlockValue bs 4 * 24 :=
    dvd_mul_of_dvd_right (by decide : 6 ∣ 24) _
  have hdvd5 : 6 ∣ countBlockValue bs 5 * 120 :=
    dvd_mul_of_dvd_right (by decide : 6 ∣ 120) _
  rw [mod_add_of_dvd hdvd5, mod_add_of_dvd hdvd4, mod_add_of_dvd hdvd3]

theorem member_mod_eight_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 8 =
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 * 6) % 8 := by
  have h := member_mod_eq_valueLtFactorialSum hS (by decide : 0 < 8)
  rw [h, valueLtFactorialSum_eight_mod, valueLtFactorialSum_four_eq]

theorem member_mod_nine_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 9 =
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 * 6 + countBlockValue bs 4 * 24 +
        countBlockValue bs 5 * 120) % 9 := by
  have h := member_mod_eq_valueLtFactorialSum hS (by decide : 0 < 9)
  rw [h, valueLtFactorialSum_nine_eq, smallFactorialSum_eq_counts]
  have hdvd6 : 9 ∣ countBlockValue bs 6 * Nat.factorial 6 :=
    dvd_mul_of_dvd_right dvd_factorial_six_nine _
  have hdvd7 : 9 ∣ countBlockValue bs 7 * Nat.factorial 7 :=
    dvd_mul_of_dvd_right dvd_factorial_seven_nine _
  have hdvd8 : 9 ∣ countBlockValue bs 8 * Nat.factorial 8 :=
    dvd_mul_of_dvd_right dvd_factorial_eight_nine _
  rw [mod_add_of_dvd hdvd8, mod_add_of_dvd hdvd7, mod_add_of_dvd hdvd6]

theorem member_mod_ten_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 10 =
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 * 6 + countBlockValue bs 4 * 24) % 10 := by
  have h := last_digit_controlled_by_values_lt_five hS
  rw [h, smallFactorialSum_eq_counts]

/-- The last-digit class modulo `10` is the small factorial sum modulo `10`. -/
theorem last_digit_class_mod10 {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 10 = smallFactorialSum bs % 10 :=
  last_digit_controlled_by_values_lt_five hS

/-- The last-digit class modulo `5` is the small factorial sum modulo `5`. -/
theorem last_digit_class_mod5 {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 5 = smallFactorialSum bs % 5 := by
  have h10 := last_digit_class_mod10 hS
  have hdvd : 5 ∣ 10 := by decide
  have hn : n % 10 % 5 = n % 5 := Nat.mod_mod_of_dvd n hdvd
  have hs : smallFactorialSum bs % 10 % 5 = smallFactorialSum bs % 5 :=
    Nat.mod_mod_of_dvd _ hdvd
  rw [← hn, h10, hs]

theorem last_digit_class_mod2 {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 2 = countBlockValueLeOne bs % 2 :=
  member_mod_two_eq_count hS

theorem last_digit_class_mod5_eq_counts {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 5 =
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 + countBlockValue bs 4 * 4) % 5 := by
  have h := member_mod_five_eq_counts hS
  rw [h]
  have hmod :
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
          countBlockValue bs 3 * 6 + countBlockValue bs 4 * 24) % 5 =
        (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
          countBlockValue bs 3 + countBlockValue bs 4 * 4) % 5 := by
    have h6 : 6 = 5 + 1 := by decide
    have h24 : 24 = 4 * 5 + 4 := by decide
    rw [h6, h24]
    simp [Nat.add_mod, Nat.mul_mod, Nat.mul_comm]
  exact hmod

/-- The last digit determines the class modulo `2`. -/
theorem last_digit_mod2_eq {n : ℕ} : n % 10 % 2 = n % 2 :=
  Nat.mod_mod_of_dvd n (by decide : 2 ∣ 10)

/-- The last digit determines the class modulo `5`. -/
theorem last_digit_mod5_eq {n : ℕ} : n % 10 % 5 = n % 5 :=
  Nat.mod_mod_of_dvd n (by decide : 5 ∣ 10)

theorem last_digit_class_mod2_of_last_digit {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 10 % 2 = countBlockValueLeOne bs % 2 := by
  rw [last_digit_mod2_eq, last_digit_class_mod2 hS]

theorem last_digit_class_mod5_of_last_digit {n : ℕ} {bs : List (List ℕ)}
    (hS : truncationSum bs = n) :
    n % 10 % 5 =
      (countBlockValueLeOne bs + countBlockValue bs 2 * 2 +
        countBlockValue bs 3 + countBlockValue bs 4 * 4) % 5 := by
  rw [last_digit_mod5_eq, last_digit_class_mod5_eq_counts hS]

end A182478
