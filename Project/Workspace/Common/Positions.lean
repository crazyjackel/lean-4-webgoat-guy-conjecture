import Project.Workspace.Common.Hierarchy
import Project.Workspace.MiddlePivot.Ranking
import Project.Workspace.Common.Digits
import Project.Workspace.Common.Bounds
import Project.Workspace.Common.FactorialCompare
import Project.Workspace.LeadingLargest.Basic
import Project.Workspace.LeadingLargest.Value

/-!
# Digit cost, padding, leftover sums, and side placement

Recovered multiplicities consume a minimum number of digits. Padding zeros
spend extra digits without changing the block value. A dominated remainder is
the leftover `n % M!`, and a middle pivot splits each recovered multiplicity
across the pivot block and its two sides.

These statements constrain digit cost and side distribution. They do not
determine the digit positions of the recovered blocks.
-/

namespace A182478

/-! ## Digit cost -/

/-- Minimum number of digits occupied by a block of value `v`. -/
def minDigitCost (v : ℕ) : ℕ :=
  if v = 0 then 1 else digitLength v

theorem minDigitCost_zero : minDigitCost 0 = 1 := by
  simp [minDigitCost]

theorem minDigitCost_of_ne_zero {v : ℕ} (hv : v ≠ 0) :
    minDigitCost v = digitLength v := by
  simp [minDigitCost, hv]

theorem minDigitCost_le_length {b : List ℕ} (hb : IsBlock b) :
    minDigitCost (blockValue b) ≤ b.length := by
  by_cases hv : blockValue b = 0
  · have hlen : 1 ≤ b.length := List.length_pos_iff.mpr hb.1
    simpa [minDigitCost, hv] using hlen
  · have := block_length_ge_digitLength hb.2 hv
    simpa [minDigitCost, hv] using this

/-- Blocks of value `v` occupy at least their multiplicity times the minimum cost. -/
theorem value_digit_cost_le_budget {bs : List (List ℕ)} {v : ℕ}
    (hblocks : ∀ b ∈ bs, IsBlock b) :
    maxBlockCount bs v * minDigitCost v ≤
      digitBudget (bs.filter fun b => decide (blockValue b = v)) := by
  have hlen :
      ∀ c ∈ bs.filter fun b => decide (blockValue b = v),
        minDigitCost v ≤ c.length := by
    intro c hc
    have hval : blockValue c = v := of_decide_eq_true (List.mem_filter.mp hc).2
    have hblock : IsBlock c := hblocks c (List.mem_filter.mp hc).1
    simpa [hval] using minDigitCost_le_length hblock
  have hmul := length_mul_le_sum_lengths hlen
  have hsum :
      ((bs.filter fun b => decide (blockValue b = v)).map List.length).sum =
        digitBudget (bs.filter fun b => decide (blockValue b = v)) := by
    simp [digitBudget, List.length_flatten]
  simpa [maxBlockCount, hsum] using hmul

/-- Sum of the minimum digit costs of the occurring values. -/
def totalMinDigitCost (bs : List (List ℕ)) : ℕ :=
  ∑ v ∈ occurringValues bs, maxBlockCount bs v * minDigitCost v

theorem totalMinDigitCost_nil : totalMinDigitCost [] = 0 := by
  simp [totalMinDigitCost, occurringValues]

theorem totalMinDigitCost_cons (b : List ℕ) (rest : List (List ℕ)) :
    totalMinDigitCost (b :: rest) =
      minDigitCost (blockValue b) + totalMinDigitCost rest := by
  unfold totalMinDigitCost
  rw [occurringValues_cons]
  by_cases hmem : blockValue b ∈ occurringValues rest
  · rw [Finset.insert_eq_of_mem hmem]
    have hsplit :
        ∑ v ∈ occurringValues rest, maxBlockCount (b :: rest) v * minDigitCost v =
          maxBlockCount (b :: rest) (blockValue b) * minDigitCost (blockValue b) +
            ∑ v ∈ (occurringValues rest).erase (blockValue b),
              maxBlockCount (b :: rest) v * minDigitCost v := by
      rw [← Finset.add_sum_erase _ _ hmem]
    have hrest :
        ∑ v ∈ occurringValues rest, maxBlockCount rest v * minDigitCost v =
          maxBlockCount rest (blockValue b) * minDigitCost (blockValue b) +
            ∑ v ∈ (occurringValues rest).erase (blockValue b),
              maxBlockCount rest v * minDigitCost v := by
      rw [← Finset.add_sum_erase _ _ hmem]
    have herase :
        ∑ v ∈ (occurringValues rest).erase (blockValue b),
            maxBlockCount (b :: rest) v * minDigitCost v =
          ∑ v ∈ (occurringValues rest).erase (blockValue b),
            maxBlockCount rest v * minDigitCost v := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      have hne : blockValue b ≠ v := by
        intro heq
        exact (Finset.mem_erase.mp hv).1 heq.symm
      rw [ranking_maxBlockCount_cons_ne hne]
    rw [hsplit, hrest, herase, ranking_maxBlockCount_cons_eq (v := blockValue b) rfl]
    ring
  · rw [Finset.sum_insert hmem, ranking_maxBlockCount_cons_eq (v := blockValue b) rfl]
    have hzero : maxBlockCount rest (blockValue b) = 0 :=
      maxBlockCount_eq_zero_of_not_mem hmem
    have hsame :
        ∑ v ∈ occurringValues rest, maxBlockCount (b :: rest) v * minDigitCost v =
          ∑ v ∈ occurringValues rest, maxBlockCount rest v * minDigitCost v := by
      refine Finset.sum_congr rfl ?_
      intro v hv
      have hne : blockValue b ≠ v := by
        intro heq
        exact hmem (heq ▸ hv)
      rw [ranking_maxBlockCount_cons_ne hne]
    rw [hsame, hzero]
    ring

theorem totalMinDigitCost_le_digitBudget {bs : List (List ℕ)}
    (hblocks : ∀ b ∈ bs, IsBlock b) :
    totalMinDigitCost bs ≤ digitBudget bs := by
  induction bs with
  | nil => simp [totalMinDigitCost_nil, digitBudget]
  | cons b rest ih =>
    have hb : IsBlock b := hblocks b (by simp)
    have hrest : ∀ c ∈ rest, IsBlock c := fun c hc => hblocks c (by simp [hc])
    have hcost := minDigitCost_le_length hb
    have ih' := ih hrest
    rw [totalMinDigitCost_cons, digitBudget_cons]
    exact Nat.add_le_add hcost ih'

theorem totalMinDigitCost_le_digitLength {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) :
    totalMinDigitCost bs ≤ digitLength n := by
  have := totalMinDigitCost_le_digitBudget hT.2.1
  simpa [digitBudget_eq_digitLength_of_truncation hT] using this

/-- A dominated value `M ≥ 1` occupies at least `(n / M!) * digitLength M` digits. -/
theorem recovered_value_digit_cost {bs : List (List ℕ)} {n M : ℕ}
    (hM : 1 ≤ M)
    (hblocks : ∀ b ∈ bs, IsBlock b)
    (hS : truncationSum bs = n)
    (hR : remainderSum bs M < Nat.factorial M) :
    (n / Nat.factorial M) * digitLength M ≤
      digitBudget (bs.filter fun b => decide (blockValue b = M)) := by
  have hcount := maxBlockCount_eq_div_of_remainder_lt hS hR
  have hcost := value_digit_cost_le_budget (bs := bs) (v := M) hblocks
  have hmin : minDigitCost M = digitLength M :=
    minDigitCost_of_ne_zero (by omega)
  simpa [hcount, hmin] using hcost

theorem remaining_digitBudget_le_sub_cost {n : ℕ} {bs : List (List ℕ)} {M : ℕ}
    (hM : 1 ≤ M)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hR : remainderSum bs M < Nat.factorial M) :
    digitBudget (remainingBlocks bs M) ≤
      digitLength n - (n / Nat.factorial M) * digitLength M := by
  have hcost := recovered_value_digit_cost hM hT.2.1 hS hR
  have hsplit :
      digitBudget (bs.filter fun b => decide (blockValue b = M)) +
          digitBudget (remainingBlocks bs M) =
        digitBudget bs := by
    have := digitBudget_filter_add_filter bs (fun b => decide (blockValue b = M))
    have hneg :
        (bs.filter fun b => !(decide (blockValue b = M))) =
          remainingBlocks bs M := by
      refine List.filter_congr ?_
      intro b _
      by_cases h : blockValue b = M <;> simp [h]
    simpa [hneg] using this
  have hbudget : digitBudget bs = digitLength n :=
    digitBudget_eq_digitLength_of_truncation hT
  omega

/-! ## Padding -/

/-- Digits of a block beyond the minimum length of its value. -/
def blockPadding (b : List ℕ) : ℕ :=
  if blockValue b = 0 then b.length - 1
  else b.length - digitLength (blockValue b)

theorem blockPadding_zero_value {b : List ℕ} (hv : blockValue b = 0) :
    blockPadding b = b.length - 1 := by
  simp [blockPadding, hv]

theorem blockPadding_nonzero {b : List ℕ} (hv : blockValue b ≠ 0) :
    blockPadding b = b.length - digitLength (blockValue b) := by
  simp [blockPadding, hv]

theorem one_le_length_of_zero_value {b : List ℕ} (hb : IsBlock b)
    (_hv : blockValue b = 0) : 1 ≤ b.length :=
  List.length_pos_iff.mpr hb.1

theorem digitLength_le_length_of_nonzero {b : List ℕ} (hb : IsBlock b)
    (hv : blockValue b ≠ 0) : digitLength (blockValue b) ≤ b.length :=
  block_length_ge_digitLength hb.2 hv

theorem block_length_eq_min_add_padding {b : List ℕ} (hb : IsBlock b) :
    b.length = minDigitCost (blockValue b) + blockPadding b := by
  by_cases hv : blockValue b = 0
  · have hlen : 1 ≤ b.length := one_le_length_of_zero_value hb hv
    simp [minDigitCost, blockPadding, hv]
    omega
  · have hge : digitLength (blockValue b) ≤ b.length :=
      digitLength_le_length_of_nonzero hb hv
    simp [minDigitCost, blockPadding, hv]
    omega

/-- Total padding of the blocks whose value equals `v`. -/
def valuePadding (bs : List (List ℕ)) (v : ℕ) : ℕ :=
  ((bs.filter fun b => decide (blockValue b = v)).map blockPadding).sum

theorem valuePadding_nil (v : ℕ) : valuePadding [] v = 0 := by
  simp [valuePadding]

theorem value_budget_eq_cost_add_padding {bs : List (List ℕ)} {v : ℕ}
    (hblocks : ∀ b ∈ bs, IsBlock b) :
    digitBudget (bs.filter fun b => decide (blockValue b = v)) =
      maxBlockCount bs v * minDigitCost v + valuePadding bs v := by
  induction bs with
  | nil => simp [digitBudget, maxBlockCount, valuePadding]
  | cons b rest ih =>
    have hb : IsBlock b := hblocks b (by simp)
    have hrest : ∀ c ∈ rest, IsBlock c := fun c hc => hblocks c (by simp [hc])
    have ih' := ih hrest
    by_cases hval : blockValue b = v
    · have hlen := block_length_eq_min_add_padding hb
      simp [List.filter, hval, digitBudget_cons, maxBlockCount, valuePadding]
      rw [hlen, hval, ih']
      simp [maxBlockCount, valuePadding]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      omega
    · simp [List.filter, hval, digitBudget, maxBlockCount, valuePadding]
      simpa [digitBudget, maxBlockCount, valuePadding] using ih'

theorem padding_preserves_value (b : List ℕ) :
    blockFactorial b = Nat.factorial (blockValue b) :=
  rfl

/-- Padding digits are part of the digit budget of the blocks of value `v`. -/
theorem valuePadding_le_budget {bs : List (List ℕ)} {v : ℕ}
    (hblocks : ∀ b ∈ bs, IsBlock b) :
    valuePadding bs v ≤
      digitBudget (bs.filter fun b => decide (blockValue b = v)) := by
  rw [value_budget_eq_cost_add_padding hblocks]
  exact Nat.le_add_left _ _

theorem padding_02 : blockValue [0, 2] = 2 ∧ blockPadding [0, 2] = 1 := by
  constructor
  · decide
  · decide

/-! ## Leftover sum -/

theorem remainderSum_eq_mod_of_lt {bs : List (List ℕ)} {n M : ℕ}
    (hS : truncationSum bs = n)
    (hR : remainderSum bs M < Nat.factorial M) :
    remainderSum bs M = n % Nat.factorial M := by
  have hsplit := truncationSum_eq_count_add_remainder bs M
  have hn : n = remainderSum bs M + Nat.factorial M * maxBlockCount bs M := by
    rw [← hS, hsplit, Nat.add_comm, Nat.mul_comm]
  rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]

theorem remainderSum_eq_remaining_sum (bs : List (List ℕ)) (M : ℕ) :
    remainderSum bs M = truncationSum (remainingBlocks bs M) := by
  simp [remainderSum, remainingBlocks, truncationSum]

theorem remainderSum_eq_sub_div_mul {bs : List (List ℕ)} {n M : ℕ}
    (hS : truncationSum bs = n)
    (hR : remainderSum bs M < Nat.factorial M) :
    remainderSum bs M = n - (n / Nat.factorial M) * Nat.factorial M := by
  have hm := maxBlockCount_eq_div_of_remainder_lt hS hR
  rw [remainderSum_eq_sub_mul hS, hm]

theorem remainingBlocks_length_le_digitBudget {bs : List (List ℕ)} {M : ℕ}
    (hblocks : ∀ b ∈ bs, IsBlock b) :
    (remainingBlocks bs M).length ≤ digitBudget (remainingBlocks bs M) := by
  have hne : ∀ c ∈ remainingBlocks bs M, c ≠ [] :=
    fun c hc => (hblocks c (List.mem_filter.mp hc).1).1
  have hlen := length_le_sum_lengths hne
  have hsum :
      ((remainingBlocks bs M).map List.length).sum =
        digitBudget (remainingBlocks bs M) := by
    simp [digitBudget, List.length_flatten]
  exact le_trans hlen (le_of_eq hsum)

theorem remainderSum_le_remaining_count_mul {bs : List (List ℕ)} {M B : ℕ}
    (hvals : ∀ b ∈ remainingBlocks bs M, blockValue b ≤ B) :
    remainderSum bs M ≤ (remainingBlocks bs M).length * Nat.factorial B := by
  have hle : ∀ b ∈ remainingBlocks bs M, blockFactorial b ≤ Nat.factorial B := by
    intro b hb
    exact Nat.factorial_le (hvals b hb)
  have := sum_map_le_length_mul (remainingBlocks bs M) blockFactorial (Nat.factorial B) hle
  simpa [remainderSum_eq_remaining_sum, truncationSum] using this

theorem remainderSum_le_digitBudget_mul {bs : List (List ℕ)} {M B : ℕ}
    (hblocks : ∀ b ∈ bs, IsBlock b)
    (hvals : ∀ b ∈ remainingBlocks bs M, blockValue b ≤ B) :
    remainderSum bs M ≤ digitBudget (remainingBlocks bs M) * Nat.factorial B := by
  have hcount := remainderSum_le_remaining_count_mul hvals
  have hlen := remainingBlocks_length_le_digitBudget (M := M) hblocks
  exact le_trans hcount (Nat.mul_le_mul_right _ hlen)

theorem next_remainderSum_eq_mod {bs : List (List ℕ)} {M : ℕ}
    (hnext : remainderSum (remainingBlocks bs M) (nextMaximalValue bs M) <
      Nat.factorial (nextMaximalValue bs M)) :
    remainderSum (remainingBlocks bs M) (nextMaximalValue bs M) =
      remainderSum bs M % Nat.factorial (nextMaximalValue bs M) := by
  have hsum : truncationSum (remainingBlocks bs M) = remainderSum bs M :=
    (remainderSum_eq_remaining_sum bs M).symm
  exact remainderSum_eq_mod_of_lt hsum hnext

/-! ## Side placement -/

theorem maxBlockCount_append (A B : List (List ℕ)) (v : ℕ) :
    maxBlockCount (A ++ B) v = maxBlockCount A v + maxBlockCount B v := by
  simp [maxBlockCount, List.filter_append]

theorem maxBlockCount_split_at {bs : List (List ℕ)} {i v : ℕ} (hi : i < bs.length) :
    maxBlockCount bs v =
      maxBlockCount (leftBlocks bs i) v +
        (if blockValue bs[i] = v then 1 else 0) +
        maxBlockCount (rightBlocks bs i) v := by
  have hdrop : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hsplit : bs = leftBlocks bs i ++ bs[i] :: rightBlocks bs i := by
    calc
      bs = bs.take i ++ bs.drop i := (List.take_append_drop i bs).symm
      _ = leftBlocks bs i ++ bs[i] :: rightBlocks bs i := by
        rw [leftBlocks, rightBlocks, hdrop]
  have hcount :
      maxBlockCount (leftBlocks bs i ++ bs[i] :: rightBlocks bs i) v =
        maxBlockCount (leftBlocks bs i) v +
          (if blockValue bs[i] = v then 1 else 0) +
          maxBlockCount (rightBlocks bs i) v := by
    rw [maxBlockCount_append]
    by_cases hval : blockValue bs[i] = v
    · rw [ranking_maxBlockCount_cons_eq hval]
      simp [hval]
      omega
    · rw [ranking_maxBlockCount_cons_ne hval]
      simp [hval]
  calc
    maxBlockCount bs v =
        maxBlockCount (leftBlocks bs i ++ bs[i] :: rightBlocks bs i) v := by
      rw [← hsplit]
    _ = maxBlockCount (leftBlocks bs i) v +
          (if blockValue bs[i] = v then 1 else 0) +
          maxBlockCount (rightBlocks bs i) v := hcount

theorem sides_miss_unique_max {bs : List (List ℕ)} {i M : ℕ}
    (hi : i < bs.length)
    (huniq : maxBlockCount bs M = 1)
    (hpivot : blockValue bs[i] = M) :
    maxBlockCount (leftBlocks bs i) M = 0 ∧
      maxBlockCount (rightBlocks bs i) M = 0 := by
  have hsplit := maxBlockCount_split_at (bs := bs) (i := i) (v := M) hi
  simp [hpivot] at hsplit
  omega

theorem maxBlockCount_sides_of_ne_pivot {bs : List (List ℕ)} {i v : ℕ}
    (hi : i < bs.length) (hne : blockValue bs[i] ≠ v) :
    maxBlockCount bs v =
      maxBlockCount (leftBlocks bs i) v + maxBlockCount (rightBlocks bs i) v := by
  have hsplit := maxBlockCount_split_at (bs := bs) (i := i) (v := v) hi
  simpa [hne] using hsplit

theorem side_multiplicity_eq_div_of_remainder_lt {side : List (List ℕ)} {s M : ℕ}
    (hS : truncationSum side = s)
    (hR : remainderSum side M < Nat.factorial M) :
    maxBlockCount side M = s / Nat.factorial M :=
  maxBlockCount_eq_div_of_remainder_lt hS hR

theorem side_split_and_subtraction {bs : List (List ℕ)} {i : ℕ} {U : Finset ℕ}
    (hi : i < bs.length)
    (h : AgreeOutside (leftBlocks bs i) (rightBlocks bs i) U) :
    (∀ v, maxBlockCount bs v =
        maxBlockCount (leftBlocks bs i) v +
          (if blockValue bs[i] = v then 1 else 0) +
          maxBlockCount (rightBlocks bs i) v) ∧
      (truncationSum (leftBlocks bs i) : ℤ) - truncationSum (rightBlocks bs i) =
        ∑ v ∈ U,
          ((maxBlockCount (leftBlocks bs i) v : ℤ) -
            maxBlockCount (rightBlocks bs i) v) * Nat.factorial v :=
  ⟨fun _ => maxBlockCount_split_at hi, middlePivot_sideSum_sub_eq_unmatched h⟩

/-! ## Witness checks -/

theorem digit_cost_145 :
    maxBlockCount [[1], [4], [5]] 5 * minDigitCost 5 ≤
      digitBudget ([[1], [4], [5]].filter fun b => decide (blockValue b = 5)) := by
  have hblocks : ∀ b ∈ ([[1], [4], [5]] : List (List ℕ)), IsBlock b := by
    intro b hb
    simp at hb
    rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  exact value_digit_cost_le_budget hblocks

theorem multiplicity_145 : maxBlockCount [[1], [4], [5]] 5 = 1 := by
  decide

theorem leftover_145 :
    remainderSum [[1], [4], [5]] 5 = Nat.factorial 1 + Nat.factorial 4 ∧
      remainderSum [[1], [4], [5]] 5 = 145 % Nat.factorial 5 ∧
      remainderSum [[1], [4], [5]] 5 =
        truncationSum (remainingBlocks [[1], [4], [5]] 5) ∧
      remainderSum [[1], [4], [5]] 5 =
        145 - (145 / Nat.factorial 5) * Nat.factorial 5 := by
  have hR : remainderSum [[1], [4], [5]] 5 < Nat.factorial 5 := by decide
  refine ⟨by decide, remainderSum_eq_mod_of_lt (n := 145) (by decide) hR,
    remainderSum_eq_remaining_sum _ _, ?_⟩
  exact remainderSum_eq_sub_div_mul (n := 145) (by decide) hR

theorem leftover_bound_145 :
    remainderSum [[1], [4], [5]] 5 ≤
      digitBudget (remainingBlocks [[1], [4], [5]] 5) * Nat.factorial 4 := by
  have hblocks : ∀ b ∈ ([[1], [4], [5]] : List (List ℕ)), IsBlock b := by
    intro b hb
    simp at hb
    rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hvals : ∀ b ∈ remainingBlocks [[1], [4], [5]] 5, blockValue b ≤ 4 := by
    intro b hb
    have hb' : b ∈ ([[1], [4], [5]] : List (List ℕ)) := (List.mem_filter.mp hb).1
    have hne : blockValue b ≠ 5 := of_decide_eq_true (List.mem_filter.mp hb).2
    simp at hb'
    rcases hb' with rfl | rfl | rfl
    · decide
    · decide
    · exact (hne (by decide)).elim
  exact remainderSum_le_digitBudget_mul hblocks hvals

theorem multiplicity_40585 : maxBlockCount exampleBlocks40585 8 = 1 := by
  decide

theorem multiplicity_A5 : maxBlockCount exampleBlocksA5 18 = 1 := by
  decide

theorem padding_budget_A5 :
    valuePadding exampleBlocksA5 2 ≤
      digitBudget (exampleBlocksA5.filter fun b => decide (blockValue b = 2)) := by
  have hblocks : ∀ b ∈ exampleBlocksA5, IsBlock b := by
    intro b hb
    simp [exampleBlocksA5] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide⟩
  exact valuePadding_le_budget hblocks

theorem leftover_40585 :
    remainderSum exampleBlocks40585 8 = 40585 % Nat.factorial 8 := by
  have hR : remainderSum exampleBlocks40585 8 < Nat.factorial 8 := by decide
  exact remainderSum_eq_mod_of_lt (n := 40585) (by decide) hR

theorem leftover_A5 :
    remainderSum exampleBlocksA5 18 =
      6402374184741226 % Nat.factorial 18 := by
  have hR : remainderSum exampleBlocksA5 18 < Nat.factorial 18 := by native_decide
  exact remainderSum_eq_mod_of_lt (n := 6402374184741226) (by native_decide) hR

theorem recovered_cost_145 :
    (145 / Nat.factorial 5) * digitLength 5 ≤
      digitBudget ([[1], [4], [5]].filter fun b => decide (blockValue b = 5)) := by
  have hblocks : ∀ b ∈ ([[1], [4], [5]] : List (List ℕ)), IsBlock b := by
    intro b hb
    simp at hb
    rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hR : remainderSum [[1], [4], [5]] 5 < Nat.factorial 5 := by decide
  exact recovered_value_digit_cost (by decide) hblocks (by decide) hR

theorem recovered_cost_40585 :
    (40585 / Nat.factorial 8) * digitLength 8 ≤
      digitBudget (exampleBlocks40585.filter fun b => decide (blockValue b = 8)) := by
  have hblocks : ∀ b ∈ exampleBlocks40585, IsBlock b := by
    intro b hb
    simp [exampleBlocks40585] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hR : remainderSum exampleBlocks40585 8 < Nat.factorial 8 := by decide
  exact recovered_value_digit_cost (by decide) hblocks (by decide) hR

theorem recovered_cost_A5 :
    (6402374184741226 / Nat.factorial 18) * digitLength 18 ≤
      digitBudget (exampleBlocksA5.filter fun b => decide (blockValue b = 18)) := by
  have hblocks : ∀ b ∈ exampleBlocksA5, IsBlock b := by
    intro b hb
    simp [exampleBlocksA5] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, by decide⟩
  have hR : remainderSum exampleBlocksA5 18 < Nat.factorial 18 := by native_decide
  exact recovered_value_digit_cost (by decide) hblocks (by native_decide) hR

theorem side_split_40585_value_5 :
    maxBlockCount exampleBlocks40585 5 =
      maxBlockCount (leftBlocks exampleBlocks40585 3) 5 +
        maxBlockCount (rightBlocks exampleBlocks40585 3) 5 := by
  refine maxBlockCount_sides_of_ne_pivot (bs := exampleBlocks40585) (i := 3) (v := 5) ?_ ?_
  · decide
  · decide

theorem side_split_40585_counts :
    maxBlockCount (leftBlocks exampleBlocks40585 3) 5 = 1 ∧
      maxBlockCount (rightBlocks exampleBlocks40585 3) 5 = 1 ∧
      maxBlockCount exampleBlocks40585 8 = 1 := by
  decide

theorem unique_max_sides_40585 :
    maxBlockCount (leftBlocks exampleBlocks40585 3) 8 = 0 ∧
      maxBlockCount (rightBlocks exampleBlocks40585 3) 8 = 0 := by
  refine sides_miss_unique_max (bs := exampleBlocks40585) (i := 3) (M := 8) ?_ ?_ ?_
  · decide
  · decide
  · decide

theorem side_split_A5_value_4 :
    maxBlockCount exampleBlocksA5 4 =
      maxBlockCount (leftBlocks exampleBlocksA5 6) 4 +
        maxBlockCount (rightBlocks exampleBlocksA5 6) 4 := by
  refine maxBlockCount_sides_of_ne_pivot (bs := exampleBlocksA5) (i := 6) (v := 4) ?_ ?_
  · decide
  · decide

theorem side_split_A5_shared :
    maxBlockCount (leftBlocks exampleBlocksA5 6) 6 = 1 ∧
      maxBlockCount (rightBlocks exampleBlocksA5 6) 6 = 1 ∧
      maxBlockCount (leftBlocks exampleBlocksA5 6) 4 = 2 ∧
      maxBlockCount (rightBlocks exampleBlocksA5 6) 4 = 2 ∧
      maxBlockCount (leftBlocks exampleBlocksA5 6) 7 = 1 ∧
      maxBlockCount (rightBlocks exampleBlocksA5 6) 7 = 1 ∧
      maxBlockCount (leftBlocks exampleBlocksA5 6) 2 = 1 ∧
      maxBlockCount (rightBlocks exampleBlocksA5 6) 2 = 1 := by
  decide

theorem unique_max_sides_A5 :
    maxBlockCount (leftBlocks exampleBlocksA5 6) 18 = 0 ∧
      maxBlockCount (rightBlocks exampleBlocksA5 6) 18 = 0 := by
  refine sides_miss_unique_max (bs := exampleBlocksA5) (i := 6) (M := 18) ?_ ?_ ?_
  · decide
  · decide
  · decide

theorem padding_A5_block :
    exampleBlocksA5[2]'(by decide) = [0, 2] ∧
      blockPadding (exampleBlocksA5[2]'(by decide)) = 1 := by
  constructor
  · decide
  · decide

/-! ## Leading-largest witnesses -/

theorem maxBlockCount_leading_split (b : List ℕ) (rest : List (List ℕ)) (v : ℕ) :
    maxBlockCount (b :: rest) v =
      (if blockValue b = v then 1 else 0) + maxBlockCount rest v := by
  by_cases h : blockValue b = v
  · rw [ranking_maxBlockCount_cons_eq h]
    simp [h]
    omega
  · rw [ranking_maxBlockCount_cons_ne h]
    simp [h]

theorem maxBlockCount_leading_value {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hval : blockValue b = M) :
    maxBlockCount (b :: rest) M = maxBlockCount rest M + 1 := by
  rw [maxBlockCount_leading_split, hval]
  simp
  omega

theorem forall_ne_of_maxBlockCount_zero {bs : List (List ℕ)} {M : ℕ}
    (h : maxBlockCount bs M = 0) : ∀ c ∈ bs, blockValue c ≠ M := by
  intro c hc heq
  have hmem : c ∈ bs.filter fun b => decide (blockValue b = M) := by
    simp [hc, heq]
  have hpos : 0 < (bs.filter fun b => decide (blockValue b = M)).length :=
    List.length_pos_of_mem hmem
  have hlen : (bs.filter fun b => decide (blockValue b = M)).length = 0 := by
    simpa [maxBlockCount] using h
  omega

theorem tail_misses_unique_leading_value {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hval : blockValue b = M)
    (huniq : maxBlockCount (b :: rest) M = 1) :
    maxBlockCount rest M = 0 ∧ ∀ c ∈ rest, blockValue c ≠ M := by
  have hcount := maxBlockCount_leading_value (rest := rest) hval
  have hzero : maxBlockCount rest M = 0 := by omega
  exact ⟨hzero, forall_ne_of_maxBlockCount_zero hzero⟩

theorem leading_block_padding_zero {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0)
    (hval : blockValue b = M) (hM : 1 ≤ M) :
    blockPadding b = 0 := by
  have hlen := leading_block_length_eq_digitLength hT hn hval
  have hne : blockValue b ≠ 0 := by omega
  rw [blockPadding_nonzero hne, hlen, hval, Nat.sub_self]

theorem valuePadding_cons_eq {b : List ℕ} {rest : List (List ℕ)} {v : ℕ}
    (hval : blockValue b = v) :
    valuePadding (b :: rest) v = blockPadding b + valuePadding rest v := by
  simp [valuePadding, hval]

theorem leading_valuePadding_eq_tail {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0)
    (hval : blockValue b = M) (hM : 1 ≤ M) :
    valuePadding (b :: rest) M = valuePadding rest M := by
  rw [valuePadding_cons_eq hval, leading_block_padding_zero hT hn hval hM, Nat.zero_add]

theorem leading_value_budget_eq_cost_add_padding {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0)
    (hval : blockValue b = M) (hM : 1 ≤ M) :
    digitBudget ((b :: rest).filter fun c => decide (blockValue c = M)) =
        maxBlockCount (b :: rest) M * minDigitCost M + valuePadding rest M ∧
      blockPadding b = 0 := by
  have hblocks : ∀ c ∈ b :: rest, IsBlock c := hT.2.1
  have hbudget := value_budget_eq_cost_add_padding (bs := b :: rest) (v := M) hblocks
  have hpad := leading_block_padding_zero hT hn hval hM
  have htail := leading_valuePadding_eq_tail hT hn hval hM
  refine ⟨?_, hpad⟩
  simpa [htail] using hbudget

theorem tail_copies_digit_cost {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest)) (hn : n ≠ 0)
    (hval : blockValue b = M) (hM : 1 ≤ M) :
    maxBlockCount rest M * digitLength M ≤ digitLength n - digitLength M := by
  have hblocks : ∀ c ∈ rest, IsBlock c := fun c hc => hT.2.1 c (by simp [hc])
  have hcost := value_digit_cost_le_budget (bs := rest) (v := M) hblocks
  have hmin : minDigitCost M = digitLength M := minDigitCost_of_ne_zero (by omega)
  have hbudget :
      digitBudget (rest.filter fun c => decide (blockValue c = M)) ≤ digitBudget rest :=
    digitBudget_filter_le rest _
  have htail : digitBudget rest = digitLength n - digitLength M := by
    simpa [digitBudget] using trailing_flatten_length hT hn hval
  have hle := le_trans (by simpa [hmin] using hcost) hbudget
  simpa [htail] using hle

theorem leading_multiplicity_digit_cost {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M)
    (hM : 1 ≤ M) :
    maxBlockCount (b :: rest) M * digitLength M ≤ digitLength n ∧
      digitLength n ≤ 2 * M ^ 2 + 2 ∧
      maxBlockCount (b :: rest) M * digitLength M ≤ 2 * M ^ 2 + 2 := by
  have hcost := value_digit_cost_le_budget (bs := b :: rest) (v := M) hT.2.1
  have hmin : minDigitCost M = digitLength M := minDigitCost_of_ne_zero (by omega)
  have hbudget :
      digitBudget ((b :: rest).filter fun c => decide (blockValue c = M)) ≤
        digitBudget (b :: rest) :=
    digitBudget_filter_le _ _
  have hlen : digitBudget (b :: rest) = digitLength n :=
    digitBudget_eq_digitLength_of_truncation hT
  have hle : maxBlockCount (b :: rest) M * digitLength M ≤ digitLength n := by
    have := le_trans (by simpa [hmin] using hcost) hbudget
    simpa [hlen] using this
  have hmem : n ∈ LeadingLargestWithValue M := ⟨b, rest, hT, hS, hL, hval⟩
  have hquad := digitLength_le_two_mul_sq hmem hM
  exact ⟨hle, hquad, le_trans hle hquad⟩

theorem leading_recovered_digit_cost {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 1 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hS : truncationSum (b :: rest) = n)
    (hR : remainderSum (b :: rest) M < Nat.factorial M) :
    (n / Nat.factorial M) * digitLength M ≤
        digitBudget ((b :: rest).filter fun c => decide (blockValue c = M)) ∧
      digitBudget (remainingBlocks (b :: rest) M) ≤
        digitLength n - (n / Nat.factorial M) * digitLength M :=
  ⟨recovered_value_digit_cost hM hT.2.1 hS hR,
    remaining_digitBudget_le_sub_cost hM hT hS hR⟩

theorem leading_remainderSum_eq_mod {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hS : truncationSum (b :: rest) = n)
    (hR : remainderSum (b :: rest) M < Nat.factorial M) :
    remainderSum (b :: rest) M = n % Nat.factorial M ∧
      remainderSum (b :: rest) M = truncationSum (remainingBlocks (b :: rest) M) ∧
      remainderSum (b :: rest) M = n - (n / Nat.factorial M) * Nat.factorial M :=
  ⟨remainderSum_eq_mod_of_lt hS hR, remainderSum_eq_remaining_sum _ _,
    remainderSum_eq_sub_div_mul hS hR⟩

theorem leading_remainder_le_pred_budget {n M : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hM : 2 ≤ M)
    (hT : IsTruncation n (b :: rest))
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    remainderSum (b :: rest) M ≤
      digitBudget (remainingBlocks (b :: rest) M) * Nat.factorial (M - 1) := by
  have hvals : ∀ c ∈ remainingBlocks (b :: rest) M, blockValue c ≤ M - 1 := by
    intro c hc
    have hcmem : c ∈ b :: rest := (List.mem_filter.mp hc).1
    have hne : blockValue c ≠ M := of_decide_eq_true (List.mem_filter.mp hc).2
    have hle : blockValue c ≤ M := by
      have := blockValue_le_of_leading_largest hL (by simpa [hval] using hM) hcmem
      simpa [hval] using this
    exact Nat.le_pred_of_lt (lt_of_le_of_ne hle hne)
  exact remainderSum_le_digitBudget_mul hT.2.1 hvals

theorem leading_nextMaximalValue_le_pred {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hM : 2 ≤ M)
    (hL : LeadingIsLargest (b :: rest))
    (hval : blockValue b = M) :
    nextMaximalValue (b :: rest) M ≤ M - 1 := by
  have hvals : ∀ c ∈ b :: rest, blockValue c ≤ M := by
    intro c hc
    have := blockValue_le_of_leading_largest hL (by simpa [hval] using hM) hc
    simpa [hval] using this
  by_cases hne : remainingBlocks (b :: rest) M = []
  · simp [nextMaximalValue, hne]
  · have := nextMaximalValue_lt_of_max hM hvals hne
    omega

theorem leading_next_remainderSum_eq_mod {b : List ℕ} {rest : List (List ℕ)} {M : ℕ}
    (hnext : remainderSum (remainingBlocks (b :: rest) M)
        (nextMaximalValue (b :: rest) M) <
      Nat.factorial (nextMaximalValue (b :: rest) M)) :
    remainderSum (remainingBlocks (b :: rest) M) (nextMaximalValue (b :: rest) M) =
      remainderSum (b :: rest) M % Nat.factorial (nextMaximalValue (b :: rest) M) :=
  next_remainderSum_eq_mod hnext

theorem isTruncation_one : IsTruncation 1 [[1]] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro b hb
    simp at hb
    subst hb
    exact ⟨by decide, by decide⟩
  · decide

theorem isTruncation_two : IsTruncation 2 [[2]] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro b hb
    simp at hb
    subst hb
    exact ⟨by decide, by decide⟩
  · decide

theorem leading_witness_one :
    LeadingIsLargest [[1]] ∧
      blockValue [1] = 1 ∧
      maxBlockCount [[1]] 1 = 1 ∧
      maxBlockCount ([] : List (List ℕ)) 1 = 0 ∧
      remainderSum [[1]] 1 = 0 ∧
      remainderSum [[1]] 1 = 1 % Nat.factorial 1 ∧
      blockPadding [1] = 0 ∧
      maxBlockCount [[1]] 1 * digitLength 1 ≤ digitLength 1 := by
  have hL : LeadingIsLargest [[1]] := by
    intro c hc
    simp at hc
  have hS : truncationSum [[1]] = 1 := by decide
  have hR : remainderSum [[1]] 1 < Nat.factorial 1 := by decide
  have hcost :=
    leading_multiplicity_digit_cost (M := 1) isTruncation_one hS hL (by decide) (by decide)
  refine ⟨hL, by decide, by decide, by decide, by decide,
    (leading_remainderSum_eq_mod hS hR).1, ?_, hcost.1⟩
  exact leading_block_padding_zero (M := 1) isTruncation_one (by decide) (by decide) (by decide)

theorem leading_witness_two :
    LeadingIsLargest [[2]] ∧
      blockValue [2] = 2 ∧
      maxBlockCount [[2]] 2 = 1 ∧
      maxBlockCount ([] : List (List ℕ)) 2 = 0 ∧
      remainderSum [[2]] 2 = 0 ∧
      remainderSum [[2]] 2 = 2 % Nat.factorial 2 ∧
      blockPadding [2] = 0 ∧
      maxBlockCount [[2]] 2 * digitLength 2 ≤ digitLength 2 := by
  have hL : LeadingIsLargest [[2]] := by
    intro c hc
    simp at hc
  have hS : truncationSum [[2]] = 2 := by decide
  have hR : remainderSum [[2]] 2 < Nat.factorial 2 := by decide
  have hcost :=
    leading_multiplicity_digit_cost (M := 2) isTruncation_two hS hL (by decide) (by decide)
  refine ⟨hL, by decide, by decide, by decide, by decide,
    (leading_remainderSum_eq_mod hS hR).1, ?_, hcost.1⟩
  exact leading_block_padding_zero (M := 2) isTruncation_two (by decide) (by decide) (by decide)

theorem leading_unique_one :
    maxBlockCount ([] : List (List ℕ)) 1 = 0 ∧
      ∀ c ∈ ([] : List (List ℕ)), blockValue c ≠ 1 :=
  tail_misses_unique_leading_value (b := [1]) (rest := []) (by decide) (by decide)

theorem leading_unique_two :
    maxBlockCount ([] : List (List ℕ)) 2 = 0 ∧
      ∀ c ∈ ([] : List (List ℕ)), blockValue c ≠ 2 :=
  tail_misses_unique_leading_value (b := [2]) (rest := []) (by decide) (by decide)

theorem leading_padding_one :
    digitBudget ([[1]].filter fun c => decide (blockValue c = 1)) =
        maxBlockCount [[1]] 1 * minDigitCost 1 + valuePadding [] 1 ∧
      blockPadding [1] = 0 :=
  leading_value_budget_eq_cost_add_padding isTruncation_one (by decide) (by decide) (by decide)

theorem leading_padding_two :
    digitBudget ([[2]].filter fun c => decide (blockValue c = 2)) =
        maxBlockCount [[2]] 2 * minDigitCost 2 + valuePadding [] 2 ∧
      blockPadding [2] = 0 :=
  leading_value_budget_eq_cost_add_padding isTruncation_two (by decide) (by decide) (by decide)

theorem leading_tail_cost_one :
    maxBlockCount ([] : List (List ℕ)) 1 * digitLength 1 ≤ digitLength 1 - digitLength 1 :=
  tail_copies_digit_cost isTruncation_one (by decide) (by decide) (by decide)

theorem leading_tail_cost_two :
    maxBlockCount ([] : List (List ℕ)) 2 * digitLength 2 ≤ digitLength 2 - digitLength 2 :=
  tail_copies_digit_cost isTruncation_two (by decide) (by decide) (by decide)

theorem leading_recovered_one :
    (1 / Nat.factorial 1) * digitLength 1 ≤
        digitBudget ([[1]].filter fun c => decide (blockValue c = 1)) ∧
      digitBudget (remainingBlocks [[1]] 1) ≤
        digitLength 1 - (1 / Nat.factorial 1) * digitLength 1 :=
  leading_recovered_digit_cost (by decide) isTruncation_one (by decide) (by decide)

theorem leading_recovered_two :
    (2 / Nat.factorial 2) * digitLength 2 ≤
        digitBudget ([[2]].filter fun c => decide (blockValue c = 2)) ∧
      digitBudget (remainingBlocks [[2]] 2) ≤
        digitLength 2 - (2 / Nat.factorial 2) * digitLength 2 :=
  leading_recovered_digit_cost (by decide) isTruncation_two (by decide) (by decide)

theorem leading_leftover_bound_one :
    remainderSum [[1]] 1 ≤
      digitBudget (remainingBlocks [[1]] 1) * Nat.factorial (1 - 1) := by
  have hblocks : ∀ c ∈ ([[1]] : List (List ℕ)), IsBlock c := isTruncation_one.2.1
  have hvals : ∀ c ∈ remainingBlocks [[1]] 1, blockValue c ≤ 0 := by
    intro c hc
    have hnil : remainingBlocks [[1]] 1 = [] := by decide
    simp [hnil] at hc
  exact remainderSum_le_digitBudget_mul hblocks hvals

theorem leading_leftover_bound_two :
    remainderSum [[2]] 2 ≤
      digitBudget (remainingBlocks [[2]] 2) * Nat.factorial (2 - 1) :=
  leading_remainder_le_pred_budget (by decide) isTruncation_two
    (by
      intro c hc
      simp at hc) (by decide)

theorem leading_next_leftover_one :
    remainderSum (remainingBlocks [[1]] 1) (nextMaximalValue [[1]] 1) =
      remainderSum [[1]] 1 % Nat.factorial (nextMaximalValue [[1]] 1) := by
  have hnext :
      remainderSum (remainingBlocks [[1]] 1) (nextMaximalValue [[1]] 1) <
        Nat.factorial (nextMaximalValue [[1]] 1) := by
    decide
  exact leading_next_remainderSum_eq_mod hnext

theorem leading_next_leftover_two :
    remainderSum (remainingBlocks [[2]] 2) (nextMaximalValue [[2]] 2) =
      remainderSum [[2]] 2 % Nat.factorial (nextMaximalValue [[2]] 2) := by
  have hnext :
      remainderSum (remainingBlocks [[2]] 2) (nextMaximalValue [[2]] 2) <
        Nat.factorial (nextMaximalValue [[2]] 2) := by
    decide
  exact leading_next_remainderSum_eq_mod hnext

end A182478
