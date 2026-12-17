import Project.Workspace.LeadingLargest.Remainder
import Project.Workspace.MiddlePivot.Tree
import Project.Workspace.CenteredPivot.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union

/-!
# Side-sum subtraction and factorial ranking

Common block values cancel in the difference of two factorial sums. After that
cancellation, a largest remaining value dominates the opposing sum when the
opposing digit budget is small enough for the packed factorial bound to stay
below that value's factorial.
-/

namespace A182478

theorem maxBlockCount_nil (v : ℕ) : maxBlockCount [] v = 0 := by
  simp [maxBlockCount]

theorem ranking_maxBlockCount_cons_eq {b : List ℕ} {rest : List (List ℕ)} {v : ℕ}
    (h : blockValue b = v) : maxBlockCount (b :: rest) v = maxBlockCount rest v + 1 := by
  simp [maxBlockCount, h]

theorem ranking_maxBlockCount_cons_ne {b : List ℕ} {rest : List (List ℕ)} {v : ℕ}
    (h : blockValue b ≠ v) : maxBlockCount (b :: rest) v = maxBlockCount rest v := by
  simp [maxBlockCount, h]

/-- Values that occur in a block list. -/
def occurringValues (bs : List (List ℕ)) : Finset ℕ :=
  (bs.map blockValue).toFinset

theorem mem_occurringValues {bs : List (List ℕ)} {v : ℕ} :
    v ∈ occurringValues bs ↔ ∃ b ∈ bs, blockValue b = v := by
  simp [occurringValues, List.mem_toFinset, List.mem_map]

theorem maxBlockCount_eq_zero_of_not_mem {bs : List (List ℕ)} {v : ℕ}
    (h : v ∉ occurringValues bs) : maxBlockCount bs v = 0 := by
  induction bs with
  | nil => simp [maxBlockCount_nil]
  | cons b rest ih =>
    have hb : blockValue b ≠ v := by
      intro heq
      exact h (mem_occurringValues.mpr ⟨b, by simp, heq⟩)
    have hrest : v ∉ occurringValues rest := by
      intro hv
      obtain ⟨c, hc, hcv⟩ := mem_occurringValues.mp hv
      exact h (mem_occurringValues.mpr ⟨c, by simp [hc], hcv⟩)
    rw [ranking_maxBlockCount_cons_ne hb, ih hrest]

theorem occurringValues_cons (b : List ℕ) (rest : List (List ℕ)) :
    occurringValues (b :: rest) = insert (blockValue b) (occurringValues rest) := by
  simp [occurringValues, List.map_cons, List.toFinset_cons]

/-- The factorial contribution of one value is a multiple of that value's factorial. -/
theorem value_contribution_mul (bs : List (List ℕ)) (v : ℕ) :
    maxBlockCount bs v * Nat.factorial v =
      ((bs.filter fun b => decide (blockValue b = v)).map blockFactorial).sum := by
  induction bs with
  | nil => simp [maxBlockCount_nil]
  | cons b rest ih =>
    by_cases h : blockValue b = v
    · simp [ranking_maxBlockCount_cons_eq h, h, blockFactorial, ih, Nat.succ_mul, Nat.add_comm]
    · simp [ranking_maxBlockCount_cons_ne h, h, ih]

theorem value_contribution_le_sum (bs : List (List ℕ)) (v : ℕ) :
    maxBlockCount bs v * Nat.factorial v ≤ truncationSum bs := by
  induction bs with
  | nil => simp [maxBlockCount_nil, truncationSum]
  | cons b rest ih =>
    by_cases h : blockValue b = v
    · have : truncationSum (b :: rest) = Nat.factorial v + truncationSum rest := by
        simp [truncationSum, blockFactorial, h]
      rw [ranking_maxBlockCount_cons_eq h, this, Nat.succ_mul]
      have := Nat.add_le_add_right ih (Nat.factorial v)
      simpa [Nat.add_comm] using this
    · have : truncationSum (b :: rest) = blockFactorial b + truncationSum rest := by
        simp [truncationSum]
      rw [ranking_maxBlockCount_cons_ne h, this]
      exact le_trans ih (Nat.le_add_left _ _)

/-- A repeated value contributes a multiple of its factorial. -/
theorem factorial_dvd_value_contribution (bs : List (List ℕ)) (v : ℕ) :
    Nat.factorial v ∣ maxBlockCount bs v * Nat.factorial v :=
  Nat.dvd_mul_left _ _

theorem truncationSum_eq_sum_occurring (bs : List (List ℕ)) :
    truncationSum bs =
      ∑ v ∈ occurringValues bs, maxBlockCount bs v * Nat.factorial v := by
  induction bs with
  | nil => simp [truncationSum, occurringValues, maxBlockCount_nil]
  | cons b rest ih =>
    have hsum : truncationSum (b :: rest) = blockFactorial b + truncationSum rest := by
      simp [truncationSum]
    rw [hsum, ih, occurringValues_cons]
    by_cases hmem : blockValue b ∈ occurringValues rest
    · rw [Finset.insert_eq_of_mem hmem]
      have hsplit :
          ∑ v ∈ occurringValues rest, maxBlockCount (b :: rest) v * Nat.factorial v =
            maxBlockCount (b :: rest) (blockValue b) * Nat.factorial (blockValue b) +
              ∑ v ∈ (occurringValues rest).erase (blockValue b),
                maxBlockCount (b :: rest) v * Nat.factorial v := by
        rw [← Finset.add_sum_erase _ _ hmem]
      have hrest :
          ∑ v ∈ occurringValues rest, maxBlockCount rest v * Nat.factorial v =
            maxBlockCount rest (blockValue b) * Nat.factorial (blockValue b) +
              ∑ v ∈ (occurringValues rest).erase (blockValue b),
                maxBlockCount rest v * Nat.factorial v := by
        rw [← Finset.add_sum_erase _ _ hmem]
      have herase :
          ∑ v ∈ (occurringValues rest).erase (blockValue b),
              maxBlockCount (b :: rest) v * Nat.factorial v =
            ∑ v ∈ (occurringValues rest).erase (blockValue b),
              maxBlockCount rest v * Nat.factorial v := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        have hne : blockValue b ≠ v := by
          intro heq
          exact (Finset.mem_erase.mp hv).1 heq.symm
        rw [ranking_maxBlockCount_cons_ne hne]
      rw [hsplit, hrest, herase, ranking_maxBlockCount_cons_eq (v := blockValue b) rfl]
      simp [blockFactorial, Nat.succ_mul]
      omega
    · rw [Finset.sum_insert hmem, ranking_maxBlockCount_cons_eq (v := blockValue b) rfl]
      have hzero : maxBlockCount rest (blockValue b) = 0 :=
        maxBlockCount_eq_zero_of_not_mem hmem
      have hsame :
          ∑ v ∈ occurringValues rest, maxBlockCount (b :: rest) v * Nat.factorial v =
            ∑ v ∈ occurringValues rest, maxBlockCount rest v * Nat.factorial v := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        have hne : blockValue b ≠ v := by
          intro heq
          exact hmem (heq ▸ hv)
        rw [ranking_maxBlockCount_cons_ne hne]
      rw [hsame, hzero]
      simp [blockFactorial]

theorem occurringValues_subset_union_left (A B : List (List ℕ)) :
    occurringValues A ⊆ occurringValues A ∪ occurringValues B :=
  Finset.subset_union_left

theorem occurringValues_subset_union_right (A B : List (List ℕ)) :
    occurringValues B ⊆ occurringValues A ∪ occurringValues B :=
  Finset.subset_union_right

theorem sum_occurring_eq_sum_union_left (A B : List (List ℕ)) :
    ∑ v ∈ occurringValues A, maxBlockCount A v * Nat.factorial v =
      ∑ v ∈ occurringValues A ∪ occurringValues B, maxBlockCount A v * Nat.factorial v := by
  refine Finset.sum_subset (occurringValues_subset_union_left A B) ?_
  intro v _ hv
  have : maxBlockCount A v = 0 := maxBlockCount_eq_zero_of_not_mem hv
  simp [this]

theorem sum_occurring_eq_sum_union_right (A B : List (List ℕ)) :
    ∑ v ∈ occurringValues B, maxBlockCount B v * Nat.factorial v =
      ∑ v ∈ occurringValues A ∪ occurringValues B, maxBlockCount B v * Nat.factorial v := by
  refine Finset.sum_subset (occurringValues_subset_union_right A B) ?_
  intro v _ hv
  have : maxBlockCount B v = 0 := maxBlockCount_eq_zero_of_not_mem hv
  simp [this]

/-- The difference of two factorial sums is the signed count difference, weighted by factorials. -/
theorem truncationSum_sub_eq_count_diff (A B : List (List ℕ)) :
    (truncationSum A : ℤ) - truncationSum B =
      ∑ v ∈ occurringValues A ∪ occurringValues B,
        ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v := by
  have hA := truncationSum_eq_sum_occurring A
  have hB := truncationSum_eq_sum_occurring B
  rw [hA, hB, sum_occurring_eq_sum_union_left A B, sum_occurring_eq_sum_union_right A B]
  have cast_sum_nat (s : Finset ℕ) (f : ℕ → ℕ) :
      ((∑ x ∈ s, f x : ℕ) : ℤ) = ∑ x ∈ s, (f x : ℤ) := by
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      simp [Finset.sum_insert ha, ih]
  rw [cast_sum_nat, cast_sum_nat, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [Nat.cast_mul, Nat.cast_mul]
  ring

/-- Two lists agree on every value outside `U`. -/
def AgreeOutside (A B : List (List ℕ)) (U : Finset ℕ) : Prop :=
  ∀ v, v ∉ U → maxBlockCount A v = maxBlockCount B v

theorem count_diff_eq_zero_of_agree {A B : List (List ℕ)} {U : Finset ℕ} {v : ℕ}
    (h : AgreeOutside A B U) (hv : v ∉ U) :
    ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v = 0 := by
  simp [h v hv]

/-- Common values cancel: the difference is determined by the unmatched values. -/
theorem sideSum_sub_eq_unmatched {A B : List (List ℕ)} {U : Finset ℕ}
    (h : AgreeOutside A B U) :
    (truncationSum A : ℤ) - truncationSum B =
      ∑ v ∈ U, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v := by
  rw [truncationSum_sub_eq_count_diff]
  let S := occurringValues A ∪ occurringValues B
  have hsplit :
      ∑ v ∈ S, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v =
        ∑ v ∈ S ∩ U, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v +
          ∑ v ∈ S \ U, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v := by
    rw [← Finset.sum_union]
    · congr 1
      ext v
      simp [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
      tauto
    · exact Finset.disjoint_left.mpr (by
        intro v hv hv'
        exact (Finset.mem_sdiff.mp hv').2 (Finset.mem_inter.mp hv).2)
  have hzero :
      ∑ v ∈ S \ U, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v = 0 := by
    refine Finset.sum_eq_zero ?_
    intro v hv
    exact count_diff_eq_zero_of_agree h (Finset.mem_sdiff.mp hv).2
  have hU :
      ∑ v ∈ S ∩ U, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v =
        ∑ v ∈ U, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v := by
    refine (Finset.sum_subset (s₁ := S ∩ U) (s₂ := U)
      (f := fun v => ((maxBlockCount A v : ℤ) - maxBlockCount B v) * Nat.factorial v)
      Finset.inter_subset_right ?_)
    intro v hvU hvnot
    have hvS : v ∉ S := by
      intro hv
      exact hvnot (Finset.mem_inter.mpr ⟨hv, hvU⟩)
    have hA : maxBlockCount A v = 0 :=
      maxBlockCount_eq_zero_of_not_mem (fun hA => hvS (Finset.mem_union_left _ hA))
    have hB : maxBlockCount B v = 0 :=
      maxBlockCount_eq_zero_of_not_mem (fun hB => hvS (Finset.mem_union_right _ hB))
    simp [hA, hB]
  rw [hsplit, hzero, add_zero, hU]

/-- If the unmatched values are exactly the listed ones, the sums differ by those factorials. -/
theorem sideSum_sub_eq_of_unmatched_counts {A B : List (List ℕ)} {U : Finset ℕ}
    (h : AgreeOutside A B U) :
    (truncationSum A : ℤ) - truncationSum B =
      ∑ v ∈ U, ((maxBlockCount A v : ℤ) - maxBlockCount B v) * (Nat.factorial v : ℤ) := by
  simpa using sideSum_sub_eq_unmatched h

theorem truncationSum_eq_of_agree_all {A B : List (List ℕ)}
    (h : ∀ v, maxBlockCount A v = maxBlockCount B v) :
    truncationSum A = truncationSum B := by
  have hdiff : (truncationSum A : ℤ) - truncationSum B = 0 := by
    rw [truncationSum_sub_eq_count_diff]
    refine Finset.sum_eq_zero ?_
    intro v _
    simp [h v]
  have : (truncationSum A : ℤ) = truncationSum B := sub_eq_zero.mp hdiff
  exact Int.ofNat_inj.mp this

/-! ### Packed factorial bound -/

/-- Digit budget of a block collection. -/
def digitBudget (bs : List (List ℕ)) : ℕ :=
  bs.flatten.length

theorem digitBudget_nil : digitBudget [] = 0 := by
  simp [digitBudget]

theorem digitBudget_cons (b : List ℕ) (rest : List (List ℕ)) :
    digitBudget (b :: rest) = b.length + digitBudget rest := by
  simp [digitBudget, List.flatten_cons]

theorem digitBudget_filter_le (bs : List (List ℕ)) (p : List ℕ → Bool) :
    digitBudget (bs.filter p) ≤ digitBudget bs := by
  induction bs with
  | nil => simp [digitBudget]
  | cons b rest ih =>
    by_cases hp : p b = true
    · rw [List.filter_cons_of_pos hp, digitBudget_cons, digitBudget_cons]
      exact Nat.add_le_add_left ih _
    · have hf : p b = false := by
        cases hpb : p b
        · rfl
        · exact (hp hpb).elim
      simp [List.filter, hf, digitBudget_cons]
      exact le_trans ih (Nat.le_add_left _ _)

theorem digitBudget_filter_add_filter (bs : List (List ℕ)) (p : List ℕ → Bool) :
    digitBudget (bs.filter p) + digitBudget (bs.filter fun b => !p b) = digitBudget bs := by
  induction bs with
  | nil => simp [digitBudget]
  | cons b rest ih =>
    by_cases hp : p b = true
    · simp [List.filter, hp, digitBudget_cons]
      omega
    · have hf : p b = false := by
        cases hpb : p b
        · rfl
        · exact (hp hpb).elim
      simp [List.filter, hf, digitBudget_cons]
      omega

/-- Packed upper bound for a collection whose block values are at most `K`. -/
def packedFactorialBound (K L : ℕ) : ℕ :=
  if K = 0 then L
  else (L / digitLength K) * Nat.factorial K + (L % digitLength K) * Nat.factorial (K - 1)

theorem digitLength_pos_of_one_le {K : ℕ} (hK : 1 ≤ K) : 0 < digitLength K :=
  digitLength_pos_of_ne_zero (by omega)

theorem packedFactorialBound_zero (L : ℕ) : packedFactorialBound 0 L = L := by
  simp [packedFactorialBound]

theorem packedFactorialBound_of_ne_zero {K L : ℕ} (hK : K ≠ 0) :
    packedFactorialBound K L =
      (L / digitLength K) * Nat.factorial K + (L % digitLength K) * Nat.factorial (K - 1) := by
  simp [packedFactorialBound, hK]

theorem blocks_nonempty_of_forall_isBlock {bs : List (List ℕ)}
    (h : ∀ b ∈ bs, IsBlock b) : ∀ b ∈ bs, b ≠ [] :=
  fun b hb => (h b hb).1

theorem block_length_ge_one_of_isBlock {b : List ℕ} (h : IsBlock b) : 1 ≤ b.length :=
  List.length_pos_iff.mpr h.1

theorem filter_isBlock {bs : List (List ℕ)} {p : List ℕ → Bool}
    (h : ∀ b ∈ bs, IsBlock b) : ∀ b ∈ bs.filter p, IsBlock b :=
  fun b hb => h b (List.mem_filter.mp hb).1

theorem count_mul_digitLength_le_budget {bs : List (List ℕ)} {K : ℕ}
    (hK : 1 ≤ K) (hblocks : ∀ b ∈ bs, IsBlock b) :
    maxBlockCount bs K * digitLength K ≤ digitBudget (bs.filter fun b => decide (blockValue b = K)) := by
  have hlen :
      ∀ c ∈ bs.filter fun b => decide (blockValue b = K), digitLength K ≤ c.length := by
    intro c hc
    have hval : blockValue c = K := of_decide_eq_true (List.mem_filter.mp hc).2
    have hblock : IsBlock c := hblocks c (List.mem_filter.mp hc).1
    have hne : blockValue c ≠ 0 := by
      intro hz
      have : K = 0 := hval.symm.trans hz
      omega
    have := block_length_ge_digitLength hblock.2 hne
    simpa [hval] using this
  have hmul := length_mul_le_sum_lengths hlen
  have hsum :
      ((bs.filter fun b => decide (blockValue b = K)).map List.length).sum =
        digitBudget (bs.filter fun b => decide (blockValue b = K)) := by
    simp [digitBudget, List.length_flatten]
  simpa [maxBlockCount, maxBlockCount, hsum] using hmul

theorem smaller_count_le_budget {bs : List (List ℕ)} {K : ℕ}
    (hblocks : ∀ b ∈ bs, IsBlock b) :
    (bs.filter fun b => decide (blockValue b ≠ K)).length ≤
      digitBudget (bs.filter fun b => decide (blockValue b ≠ K)) := by
  have hne : ∀ c ∈ bs.filter fun b => decide (blockValue b ≠ K), c ≠ [] :=
    fun c hc => (hblocks c (List.mem_filter.mp hc).1).1
  have hlen := length_le_sum_lengths hne
  have hsum :
      ((bs.filter fun b => decide (blockValue b ≠ K)).map List.length).sum =
        digitBudget (bs.filter fun b => decide (blockValue b ≠ K)) := by
    simp [digitBudget, List.length_flatten]
  exact le_trans hlen (le_of_eq hsum)

theorem smaller_sum_le {bs : List (List ℕ)} {K : ℕ} (_hK : 1 ≤ K)
    (hvals : ∀ b ∈ bs, blockValue b ≤ K) :
    ((bs.filter fun b => decide (blockValue b ≠ K)).map blockFactorial).sum ≤
      (bs.filter fun b => decide (blockValue b ≠ K)).length * Nat.factorial (K - 1) := by
  have hle :
      ∀ c ∈ bs.filter fun b => decide (blockValue b ≠ K),
        blockFactorial c ≤ Nat.factorial (K - 1) := by
    intro c hc
    have hcmem : c ∈ bs := (List.mem_filter.mp hc).1
    have hne : blockValue c ≠ K := of_decide_eq_true (List.mem_filter.mp hc).2
    have hleK : blockValue c ≤ K := hvals c hcmem
    have hpred : blockValue c ≤ K - 1 := Nat.le_pred_of_lt (lt_of_le_of_ne hleK hne)
    exact Nat.factorial_le hpred
  exact sum_map_le_length_mul _ blockFactorial (Nat.factorial (K - 1)) hle

theorem truncationSum_split_value (bs : List (List ℕ)) (K : ℕ) :
    truncationSum bs =
      maxBlockCount bs K * Nat.factorial K +
        ((bs.filter fun b => decide (blockValue b ≠ K)).map blockFactorial).sum := by
  have := truncationSum_eq_count_add_remainder bs K
  simpa [maxBlockCount, remainderSum] using this

theorem packed_mono {K L r : ℕ} (hK : 1 ≤ K) (hr : r ≤ L / digitLength K) :
    r * Nat.factorial K + (L - r * digitLength K) * Nat.factorial (K - 1) ≤
      packedFactorialBound K L := by
  let d := digitLength K
  let F1 := Nat.factorial K
  let F2 := Nat.factorial (K - 1)
  have hdpos : 0 < d := digitLength_pos_of_one_le hK
  have hkd : (L / d) * d ≤ L := Nat.div_mul_le_self L d
  have hrd : r * d ≤ (L / d) * d := Nat.mul_le_mul_right d hr
  have hsplit : L - r * d = L % d + (L / d - r) * d := by
    have ht : L = (L / d) * d + L % d := by
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod L d).symm
    have h1 : L - r * d = ((L / d) * d + L % d) - r * d := by
      conv_lhs => rw [ht]
    have h2 : ((L / d) * d + L % d) - r * d = (L % d + (L / d) * d) - r * d := by
      rw [Nat.add_comm]
    have h3 : (L % d + (L / d) * d) - r * d = L % d + ((L / d) * d - r * d) :=
      Nat.add_sub_assoc hrd _
    have hdiv : (L / d) * d = r * d + (L / d - r) * d := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hr]
    have h4 : L % d + ((L / d) * d - r * d) = L % d + (L / d - r) * d := by
      rw [hdiv, Nat.add_sub_cancel_left]
    exact h1.trans (h2.trans (h3.trans h4))
  have hdle : d ≤ K := digitLength_le_self hK
  have hF : d * F2 ≤ F1 := by
    have hne : K ≠ 0 := by omega
    have hpred : F1 = K * F2 := (Nat.mul_factorial_pred hne).symm
    rw [hpred]
    exact Nat.mul_le_mul_right F2 hdle
  have hleft :
      r * F1 + (L - r * d) * F2 =
        r * F1 + (L % d) * F2 + (L / d - r) * (d * F2) := by
    rw [hsplit, Nat.add_mul, Nat.mul_assoc]
    ac_rfl
  have hright :
      (L / d) * F1 + (L % d) * F2 =
        r * F1 + (L / d - r) * F1 + (L % d) * F2 := by
    have hq : L / d = r + (L / d - r) := (Nat.add_sub_of_le hr).symm
    rw [hq, Nat.add_mul, Nat.add_sub_cancel_left]
  have hcmp : (L / d - r) * (d * F2) ≤ (L / d - r) * F1 :=
    Nat.mul_le_mul_left _ hF
  have hK0 : K ≠ 0 := by omega
  rw [packedFactorialBound_of_ne_zero hK0]
  change r * F1 + (L - r * d) * F2 ≤ (L / d) * F1 + (L % d) * F2
  rw [hleft, hright]
  omega

theorem truncationSum_le_length_mul {bs : List (List ℕ)} {K : ℕ}
    (hvals : ∀ b ∈ bs, blockValue b ≤ K) :
    truncationSum bs ≤ bs.length * Nat.factorial K := by
  have hle : ∀ b ∈ bs, blockFactorial b ≤ Nat.factorial K := by
    intro b hb
    exact Nat.factorial_le (hvals b hb)
  exact sum_map_le_length_mul bs blockFactorial (Nat.factorial K) hle

theorem length_le_digitBudget {bs : List (List ℕ)}
    (hblocks : ∀ b ∈ bs, IsBlock b) : bs.length ≤ digitBudget bs :=
  length_le_flatten_length (blocks_nonempty_of_forall_isBlock hblocks)

/-- A collection of valid blocks with values at most `K` and digit budget at most `L`
has factorial sum at most the packed bound. -/
theorem truncationSum_le_packedFactorialBound {bs : List (List ℕ)} {K L : ℕ}
    (hblocks : ∀ b ∈ bs, IsBlock b)
    (hvals : ∀ b ∈ bs, blockValue b ≤ K)
    (hL : digitBudget bs ≤ L) :
    truncationSum bs ≤ packedFactorialBound K L := by
  by_cases hK0 : K = 0
  · subst hK0
    have hle : truncationSum bs ≤ bs.length * Nat.factorial 0 :=
      truncationSum_le_length_mul hvals
    have hlen : bs.length ≤ digitBudget bs := length_le_digitBudget hblocks
    have : truncationSum bs ≤ digitBudget bs := by
      simpa using le_trans hle (by simpa using hlen)
    rw [packedFactorialBound_zero]
    exact le_trans this hL
  · have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hK0)
    let r := maxBlockCount bs K
    let s := (bs.filter fun b => decide (blockValue b ≠ K)).length
    let d := digitLength K
    have hsplit := truncationSum_split_value bs K
    have hsmall := smaller_sum_le hK hvals
    have hcount : r * d ≤ digitBudget (bs.filter fun b => decide (blockValue b = K)) :=
      count_mul_digitLength_le_budget hK hblocks
    have hbudget :
        digitBudget (bs.filter fun b => decide (blockValue b = K)) +
            digitBudget (bs.filter fun b => decide (blockValue b ≠ K)) =
          digitBudget bs := by
      have := digitBudget_filter_add_filter bs (fun b => decide (blockValue b = K))
      have hneg :
          (bs.filter fun b => !(decide (blockValue b = K))) =
            bs.filter fun b => decide (blockValue b ≠ K) := by
        refine List.filter_congr ?_
        intro b _
        by_cases h : blockValue b = K <;> simp [h]
      simpa [hneg] using this
    have hrd_le : r * d ≤ digitBudget bs :=
      le_trans hcount (digitBudget_filter_le _ _)
    have hrd_leL : r * d ≤ L := le_trans hrd_le hL
    have hdpos : 0 < d := digitLength_pos_of_one_le hK
    have hr : r ≤ L / d := (Nat.le_div_iff_mul_le hdpos).mpr hrd_leL
    have hs : s ≤ digitBudget (bs.filter fun b => decide (blockValue b ≠ K)) :=
      smaller_count_le_budget hblocks
    have hsmallBudget :
        digitBudget (bs.filter fun b => decide (blockValue b ≠ K)) ≤
          digitBudget bs - r * d := by
      have hsum := hbudget
      have : digitBudget (bs.filter fun b => decide (blockValue b ≠ K)) =
          digitBudget bs - digitBudget (bs.filter fun b => decide (blockValue b = K)) := by
        omega
      have hleK := hcount
      omega
    have hsL : s ≤ L - r * d := by
      have : digitBudget bs - r * d ≤ L - r * d := Nat.sub_le_sub_right hL _
      exact le_trans hs (le_trans hsmallBudget this)
    have hsum :
        truncationSum bs ≤ r * Nat.factorial K + s * Nat.factorial (K - 1) := by
      rw [hsplit]
      exact Nat.add_le_add_left hsmall _
    have hsum' :
        r * Nat.factorial K + s * Nat.factorial (K - 1) ≤
          r * Nat.factorial K + (L - r * d) * Nat.factorial (K - 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hsL) _
    exact le_trans hsum (le_trans hsum' (packed_mono hK hr))

/-! ### Ranking comparison -/

theorem factorial_pos' (n : ℕ) : 0 < Nat.factorial n := Nat.factorial_pos n

theorem truncationSum_ge_of_value {bs : List (List ℕ)} {j : ℕ}
    (h : ∃ b ∈ bs, blockValue b = j) : Nat.factorial j ≤ truncationSum bs := by
  obtain ⟨b, hb, hval⟩ := h
  have hcount : 1 ≤ maxBlockCount bs j := by
    have : b ∈ bs.filter fun c => decide (blockValue c = j) := by
      simp [hb, hval]
    have hpos : 0 < (bs.filter fun c => decide (blockValue c = j)).length :=
      List.length_pos_iff.mpr (List.ne_nil_of_mem this)
    simpa [maxBlockCount, maxBlockCount] using Nat.succ_le_of_lt hpos
  have hmul : Nat.factorial j ≤ maxBlockCount bs j * Nat.factorial j :=
    Nat.le_mul_of_pos_left _ hcount
  exact le_trans hmul (value_contribution_le_sum bs j)

theorem packedFactorialBound_lt_succ_factorial {K L : ℕ} (hK : 1 ≤ K)
    (hL : L < (K + 1) * digitLength K) :
    packedFactorialBound K L < Nat.factorial (K + 1) := by
  let d := digitLength K
  have hdpos : 0 < d := digitLength_pos_of_one_le hK
  have hdiv : L / d ≤ K := by
    have : L / d < K + 1 := Nat.div_lt_of_lt_mul (by
      simpa [d, Nat.mul_comm] using hL)
    exact Nat.le_of_lt_succ this
  have hK0 : K ≠ 0 := by omega
  rw [packedFactorialBound_of_ne_zero hK0]
  have hfac : Nat.factorial (K + 1) = (K + 1) * Nat.factorial K := Nat.factorial_succ K
  have hpred : Nat.factorial K = K * Nat.factorial (K - 1) :=
    (Nat.mul_factorial_pred hK0).symm
  have hmod : L % d ≤ d - 1 := Nat.le_pred_of_lt (Nat.mod_lt L hdpos)
  have hdle : d ≤ K := digitLength_le_self hK
  by_cases hq : L / d ≤ K - 1
  · have hbound :
        (L / d) * Nat.factorial K + (L % d) * Nat.factorial (K - 1) ≤
          (K - 1) * Nat.factorial K + (d - 1) * Nat.factorial (K - 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hq) (Nat.mul_le_mul_right _ hmod)
    have hlt :
        (K - 1) * Nat.factorial K + (d - 1) * Nat.factorial (K - 1) <
          (K + 1) * Nat.factorial K := by
      have hgap : (K + 1) * Nat.factorial K - (K - 1) * Nat.factorial K =
          2 * Nat.factorial K := by
        have : (K + 1) - (K - 1) = 2 := by omega
        rw [← Nat.sub_mul, this]
      have hsmall : (d - 1) * Nat.factorial (K - 1) < 2 * Nat.factorial K := by
        have hd1 : d - 1 ≤ K - 1 := Nat.sub_le_sub_right hdle 1
        have hle : (d - 1) * Nat.factorial (K - 1) ≤
            (K - 1) * Nat.factorial (K - 1) :=
          Nat.mul_le_mul_right _ hd1
        have hKpred : (K - 1) * Nat.factorial (K - 1) ≤ Nat.factorial K := by
          by_cases hK1 : K = 1
          · subst hK1
            simp
          · have : K - 1 ≤ K := Nat.sub_le _ _
            have hmul : (K - 1) * Nat.factorial (K - 1) = Nat.factorial (K - 1) * (K - 1) :=
              Nat.mul_comm _ _
            have : Nat.factorial K = K * Nat.factorial (K - 1) := hpred
            have hltK : K - 1 < K := Nat.sub_lt (by omega) (by decide)
            have : (K - 1) * Nat.factorial (K - 1) < K * Nat.factorial (K - 1) :=
              Nat.mul_lt_mul_of_pos_right hltK (Nat.factorial_pos _)
            exact Nat.le_of_lt (by simpa [hpred] using this)
        have hpos : 0 < Nat.factorial K := Nat.factorial_pos _
        have : (d - 1) * Nat.factorial (K - 1) ≤ Nat.factorial K :=
          le_trans hle hKpred
        have htwo : Nat.factorial K < 2 * Nat.factorial K := by
          have : 1 * Nat.factorial K < 2 * Nat.factorial K :=
            Nat.mul_lt_mul_of_pos_right (by decide : 1 < 2) hpos
          simpa using this
        exact lt_of_le_of_lt this htwo
      have hleft :
          (K - 1) * Nat.factorial K + (d - 1) * Nat.factorial (K - 1) <
            (K - 1) * Nat.factorial K + 2 * Nat.factorial K :=
        Nat.add_lt_add_left hsmall _
      have heq : (K - 1) * Nat.factorial K + 2 * Nat.factorial K =
          (K + 1) * Nat.factorial K := by
        rw [← Nat.add_mul]
        congr 1
        omega
      exact lt_of_lt_of_eq hleft heq
    exact lt_of_le_of_lt hbound (by simpa [hfac] using hlt)
  · have hqK : L / d = K := by omega
    have hmodlt : L % d < K := by
      have : L % d ≤ K - 1 := le_trans hmod (Nat.sub_le_sub_right hdle 1)
      omega
    have hbound :
        (L / d) * Nat.factorial K + (L % d) * Nat.factorial (K - 1) =
          K * Nat.factorial K + (L % d) * Nat.factorial (K - 1) := by
      rw [hqK]
    have hsmall : (L % d) * Nat.factorial (K - 1) < Nat.factorial K := by
      have : (L % d) * Nat.factorial (K - 1) < K * Nat.factorial (K - 1) :=
        Nat.mul_lt_mul_of_pos_right hmodlt (Nat.factorial_pos _)
      simpa [hpred] using this
    have hlt :
        K * Nat.factorial K + (L % d) * Nat.factorial (K - 1) <
          K * Nat.factorial K + Nat.factorial K :=
      Nat.add_lt_add_left hsmall _
    have heq : K * Nat.factorial K + Nat.factorial K = (K + 1) * Nat.factorial K := by
      rw [← Nat.succ_mul]
    rw [hbound, hfac]
    exact lt_of_lt_of_eq hlt heq

/-- If `A` contains the value `j ≥ 2`, every value of `B` is at most `j - 1`,
and the digit budget of `B` is below `j * digitLength (j - 1)`, then the
factorial sum of `A` is strictly larger. -/
theorem factorial_ranking_gt {A B : List (List ℕ)} {j L : ℕ}
    (hj : 2 ≤ j)
    (hA : ∃ b ∈ A, blockValue b = j)
    (hblocks : ∀ b ∈ B, IsBlock b)
    (hvals : ∀ b ∈ B, blockValue b ≤ j - 1)
    (hbudget : digitBudget B ≤ L)
    (hL : L < j * digitLength (j - 1)) :
    truncationSum B < truncationSum A := by
  have hK : 1 ≤ j - 1 := by omega
  have hL' : L < ((j - 1) + 1) * digitLength (j - 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hL
  have hbound := truncationSum_le_packedFactorialBound hblocks hvals hbudget
  have hlt := packedFactorialBound_lt_succ_factorial hK hL'
  have hB : truncationSum B < Nat.factorial j := by
    have : Nat.factorial ((j - 1) + 1) = Nat.factorial j := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact lt_of_le_of_lt hbound (by simpa [this] using hlt)
  have hAge : Nat.factorial j ≤ truncationSum A := truncationSum_ge_of_value hA
  exact lt_of_lt_of_le hB hAge

/-- Ranking after cancelling common values: the largest remaining value dominates
when it occurs in `A` and the opposing remaining values are at most one less. -/
theorem factorial_ranking_after_cancel {A B : List (List ℕ)} {j L : ℕ}
    (hj : 2 ≤ j)
    (hA : ∃ b ∈ A, blockValue b = j)
    (hblocks : ∀ b ∈ B, IsBlock b)
    (hvals : ∀ b ∈ B, blockValue b ≤ j - 1)
    (hbudget : digitBudget B ≤ L)
    (hL : L < j * digitLength (j - 1)) :
    truncationSum B < truncationSum A :=
  factorial_ranking_gt hj hA hblocks hvals hbudget hL

/-! ### Known examples -/

theorem leftBlocks_A5_values :
    (leftBlocks exampleBlocksA5 6).map blockValue = [6, 4, 2, 3, 7, 4] := by
  rw [leftBlocks_A5]
  decide

theorem rightBlocks_A5_values :
    (rightBlocks exampleBlocksA5 6).map blockValue = [4, 7, 4, 12, 2, 6] := by
  rw [rightBlocks_A5]
  decide

theorem left_sum_A5 : truncationSum (leftBlocks exampleBlocksA5 6) = 5816 := by
  rw [leftBlocks_A5]
  decide

theorem right_sum_A5 : truncationSum (rightBlocks exampleBlocksA5 6) = 479007410 := by
  rw [rightBlocks_A5]
  native_decide

/-- On the centered witness, the side sums agree after `3!` is removed from the
left and `12!` is removed from the right. -/
theorem sideSum_subtraction_A5 :
    truncationSum (leftBlocks exampleBlocksA5 6) - Nat.factorial 3 =
      truncationSum (rightBlocks exampleBlocksA5 6) - Nat.factorial 12 := by
  rw [left_sum_A5, right_sum_A5]
  decide

theorem sideSum_diff_A5 :
    (truncationSum (rightBlocks exampleBlocksA5 6) : ℤ) -
        truncationSum (leftBlocks exampleBlocksA5 6) =
      (Nat.factorial 12 : ℤ) - Nat.factorial 3 := by
  rw [left_sum_A5, right_sum_A5]
  decide

theorem left_sum_40585 :
    truncationSum (leftBlocks exampleBlocks40585 3) = 145 := by
  rw [leftBlocks_40585]
  decide

theorem right_sum_40585 :
    truncationSum (rightBlocks exampleBlocks40585 3) = 120 := by
  rw [rightBlocks_40585]
  decide

/-- On `40585`, removing `4!` and `0!` from the left side leaves the right-side sum. -/
theorem sideSum_subtraction_40585 :
    truncationSum (leftBlocks exampleBlocks40585 3) - Nat.factorial 4 - Nat.factorial 0 =
      truncationSum (rightBlocks exampleBlocks40585 3) := by
  rw [left_sum_40585, right_sum_40585]
  decide

end A182478
