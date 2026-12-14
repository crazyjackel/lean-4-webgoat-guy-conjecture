import Project.A182478.FactorialRanking
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Multiplicity recovery and the factorial hierarchy

If the factorial sum of the blocks whose value is not `M` stays below `M!`,
the multiplicity of `M` is the quotient of the member by `M!`. Factorial
ranking supplies that remainder bound when the digit budget is small, and the
same extraction can be repeated on the remaining blocks.
-/

namespace A182478

/-! ## Multiplicity recovery -/

theorem maxBlockCount_eq_div_of_remainder_lt {bs : List (List ℕ)} {n M : ℕ}
    (hS : truncationSum bs = n)
    (hR : remainderSum bs M < Nat.factorial M) :
    maxBlockCount bs M = n / Nat.factorial M := by
  have hsplit := truncationSum_eq_count_add_remainder bs M
  have hFpos : 0 < Nat.factorial M := Nat.factorial_pos M
  have hn : n = remainderSum bs M + Nat.factorial M * maxBlockCount bs M := by
    rw [← hS, hsplit, Nat.add_comm, Nat.mul_comm]
  rw [hn, Nat.add_mul_div_left _ _ hFpos, Nat.div_eq_of_lt hR, Nat.zero_add]

theorem remainderSum_eq_truncationSum_filter (bs : List (List ℕ)) (M : ℕ) :
    remainderSum bs M =
      truncationSum (bs.filter fun b => decide (blockValue b ≠ M)) := by
  simp [remainderSum, truncationSum]

theorem filter_isBlock_of_truncation {n : ℕ} {bs : List (List ℕ)} {p : List ℕ → Bool}
    (hT : IsTruncation n bs) :
    ∀ b ∈ bs.filter p, IsBlock b :=
  fun b hb => hT.2.1 b (List.mem_filter.mp hb).1

theorem digitBudget_eq_digitLength_of_truncation {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) : digitBudget bs = digitLength n := by
  simp [digitBudget, digitLength, hT.2.2]

theorem remainder_digitBudget_le {n : ℕ} {bs : List (List ℕ)} {M : ℕ}
    (hT : IsTruncation n bs) :
    digitBudget (bs.filter fun b => decide (blockValue b ≠ M)) ≤ digitLength n := by
  have := digitBudget_filter_le bs (fun b => decide (blockValue b ≠ M))
  simpa [digitBudget_eq_digitLength_of_truncation hT] using this

theorem remainder_values_le_pred {bs : List (List ℕ)} {M : ℕ}
    (_hM : 1 ≤ M) (hvals : ∀ b ∈ bs, blockValue b ≤ M) :
    ∀ b ∈ bs.filter fun c => decide (blockValue c ≠ M), blockValue b ≤ M - 1 := by
  intro b hb
  have hbmem : b ∈ bs := (List.mem_filter.mp hb).1
  have hne : blockValue b ≠ M := of_decide_eq_true (List.mem_filter.mp hb).2
  have hle : blockValue b ≤ M := hvals b hbmem
  exact Nat.le_pred_of_lt (lt_of_le_of_ne hle hne)

theorem blockValue_le_of_factorial_max {bs : List (List ℕ)} {M : ℕ}
    (hM : 2 ≤ M) (hmax : ∀ b ∈ bs, blockFactorial b ≤ Nat.factorial M) :
    ∀ b ∈ bs, blockValue b ≤ M := by
  intro b hb
  exact le_of_factorial_le hM (hmax b hb)

/-- Ranking supplies a remainder below `M!` when the digit budget is below
`M * digitLength (M - 1)`. -/
theorem remainderSum_lt_factorial_of_ranking {n : ℕ} {bs : List (List ℕ)} {M L : ℕ}
    (hM : 2 ≤ M)
    (hT : IsTruncation n bs)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M)
    (hbudget : digitBudget (bs.filter fun b => decide (blockValue b ≠ M)) ≤ L)
    (hL : L < M * digitLength (M - 1)) :
    remainderSum bs M < Nat.factorial M := by
  let rest := bs.filter fun b => decide (blockValue b ≠ M)
  have hblocks : ∀ b ∈ rest, IsBlock b := filter_isBlock_of_truncation hT
  have hrestvals : ∀ b ∈ rest, blockValue b ≤ M - 1 :=
    remainder_values_le_pred (by omega) hvals
  by_cases hnil : rest = []
  · have hz : remainderSum bs M = 0 := by
      rw [remainderSum_eq_truncationSum_filter]
      change truncationSum rest = 0
      simp [hnil, truncationSum]
    rw [hz]
    exact Nat.factorial_pos M
  · have hK : 1 ≤ M - 1 := by omega
    have hbound :=
      truncationSum_le_packedFactorialBound (bs := rest) (K := M - 1) (L := L)
        hblocks hrestvals hbudget
    have hL' : L < ((M - 1) + 1) * digitLength (M - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using hL
    have hlt := packedFactorialBound_lt_succ_factorial hK hL'
    have hfac : Nat.factorial ((M - 1) + 1) = Nat.factorial M := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have : truncationSum rest < Nat.factorial M :=
      lt_of_le_of_lt hbound (by simpa [hfac] using hlt)
    simpa [remainderSum_eq_truncationSum_filter, rest] using this

theorem maxBlockCount_eq_div_of_ranking {n : ℕ} {bs : List (List ℕ)} {M L : ℕ}
    (hM : 2 ≤ M)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M)
    (hbudget : digitBudget (bs.filter fun b => decide (blockValue b ≠ M)) ≤ L)
    (hL : L < M * digitLength (M - 1)) :
    maxBlockCount bs M = n / Nat.factorial M :=
  maxBlockCount_eq_div_of_remainder_lt hS
    (remainderSum_lt_factorial_of_ranking hM hT hvals hbudget hL)

theorem maxBlockCount_eq_div_of_digitLength {n : ℕ} {bs : List (List ℕ)} {M : ℕ}
    (hM : 2 ≤ M)
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M)
    (hD : digitLength n < M * digitLength (M - 1)) :
    maxBlockCount bs M = n / Nat.factorial M :=
  maxBlockCount_eq_div_of_ranking hM hT hS hvals (remainder_digitBudget_le hT) hD

theorem truncationSum_pos_of_ne_nil {bs : List (List ℕ)} (hne : bs ≠ []) :
    0 < truncationSum bs := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b rest =>
    have : 0 < blockFactorial b := Nat.factorial_pos _
    simp [truncationSum]
    omega

theorem member_ne_zero_of_truncation {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n) : n ≠ 0 := by
  have hpos := truncationSum_pos_of_ne_nil hT.1
  omega

theorem truncationSum_le_digitLength_mul {n : ℕ} {bs : List (List ℕ)} {M : ℕ}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M) :
    n ≤ digitLength n * Nat.factorial M := by
  have hle := truncationSum_le_length_mul hvals
  have hlen : bs.length ≤ digitLength n := blocks_length_le_digits hT
  have : truncationSum bs ≤ digitLength n * Nat.factorial M :=
    le_trans hle (Nat.mul_le_mul_right _ hlen)
  simpa [hS] using this

/-! ## Digit-length bounds for a maximal value -/

theorem digitLength_lt_digitBound_of_max_value {n M : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M) (hn : n ≠ 0) :
    digitLength n < digitBound (Nat.factorial M) := by
  have hle := truncationSum_le_digitLength_mul hT hS hvals
  have hpow : 10 ^ (digitLength n - 1) ≤ n := pow_digitLength_le hn
  by_contra hge
  have hge' : digitBound (Nat.factorial M) ≤ digitLength n := Nat.le_of_not_gt hge
  have hlt : digitLength n * Nat.factorial M < 10 ^ (digitLength n - 1) :=
    linear_lt_ten_pow_of_ge (Nat.factorial M) _ hge'
  exact (Nat.not_lt_of_ge (le_trans hpow hle)) hlt

theorem digitLength_le_two_mul_factorial_digits {n M : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M) (_hM : 1 ≤ M) :
    digitLength n ≤ 2 * digitLength (Nat.factorial M) + 1 := by
  have hn : n ≠ 0 := member_ne_zero_of_truncation hT hS
  have hle := truncationSum_le_digitLength_mul hT hS hvals
  have hDpos : 0 < digitLength n := digitLength_pos_of_ne_zero hn
  have hDlt : digitLength n < digitBound (Nat.factorial M) :=
    digitLength_lt_digitBound_of_max_value hT hS hvals hn
  have hDle : digitLength n ≤ Nat.factorial M + 1 := by
    have : digitLength n < Nat.factorial M + 2 := by
      simpa [digitBound] using hDlt
    omega
  have hmono : digitLength n ≤ digitLength (digitLength n * Nat.factorial M) :=
    digitLength_mono hle
  have hfacne : Nat.factorial M ≠ 0 := Nat.factorial_ne_zero M
  have hDne : digitLength n ≠ 0 := Nat.ne_of_gt hDpos
  have hmul : digitLength (digitLength n * Nat.factorial M) ≤
      digitLength (digitLength n) + digitLength (Nat.factorial M) :=
    digitLength_mul_le hDne hfacne
  have hDlen : digitLength (digitLength n) ≤ digitLength (Nat.factorial M) + 1 :=
    digitLength_of_le_succ_factorial hDle
  have h1 : digitLength n ≤ digitLength (digitLength n) + digitLength (Nat.factorial M) :=
    le_trans hmono hmul
  have h2 : digitLength (digitLength n) + digitLength (Nat.factorial M) ≤
      digitLength (Nat.factorial M) + 1 + digitLength (Nat.factorial M) :=
    Nat.add_le_add_right hDlen _
  have h3 : digitLength (Nat.factorial M) + 1 + digitLength (Nat.factorial M) =
      2 * digitLength (Nat.factorial M) + 1 := by
    omega
  exact le_trans h1 (le_trans h2 (le_of_eq h3))

theorem two_pow_mul_factorial_le : ∀ M : ℕ, 2 ^ M * Nat.factorial M ≤ (M + 1) ^ M
  | 0 => by simp
  | M + 1 => by
    have ih := two_pow_mul_factorial_le M
    have hbin : 2 * (M + 1) ^ (M + 1) ≤ (M + 2) ^ (M + 1) := by
      have hpow : (M + 2) ^ (M + 1) = ((M + 1) + 1) ^ (M + 1) := by ring
      have hexp :
          ((M + 1) + 1) ^ (M + 1) =
            ∑ k ∈ Finset.range (M + 2), (M + 1) ^ k * Nat.choose (M + 1) k := by
        simpa using add_pow (M + 1) 1 (M + 1)
      have htop : (M + 1) ^ (M + 1) * Nat.choose (M + 1) (M + 1) =
          (M + 1) ^ (M + 1) := by simp
      have hpred : (M + 1) ^ M * Nat.choose (M + 1) M = (M + 1) ^ (M + 1) := by
        have hchoose : Nat.choose (M + 1) M = M + 1 := by
          simp [Nat.choose_succ_self_right]
        rw [hchoose, Nat.pow_succ, Nat.mul_comm]
      have hsum :
          (M + 1) ^ (M + 1) + (M + 1) ^ (M + 1) ≤
            ∑ k ∈ Finset.range (M + 2), (M + 1) ^ k * Nat.choose (M + 1) k := by
        have hsub : ({M, M + 1} : Finset ℕ) ⊆ Finset.range (M + 2) := by
          intro k hk
          simp at hk
          rcases hk with rfl | rfl <;> simp
        have hle := Finset.sum_le_sum_of_subset (f := fun k =>
          (M + 1) ^ k * Nat.choose (M + 1) k) hsub
        have hne : M ≠ M + 1 := by omega
        have hpair :
            ∑ k ∈ ({M, M + 1} : Finset ℕ), (M + 1) ^ k * Nat.choose (M + 1) k =
              (M + 1) ^ (M + 1) + (M + 1) ^ (M + 1) := by
          rw [Finset.sum_pair hne, hpred, htop]
        exact le_trans (le_of_eq hpair.symm) hle
      have : 2 * (M + 1) ^ (M + 1) =
          (M + 1) ^ (M + 1) + (M + 1) ^ (M + 1) := by ring
      rw [this, hpow, hexp]
      exact hsum
    calc
      2 ^ (M + 1) * Nat.factorial (M + 1)
          = 2 * (M + 1) * (2 ^ M * Nat.factorial M) := by
            rw [Nat.pow_succ, Nat.factorial_succ]
            ring
      _ ≤ 2 * (M + 1) * (M + 1) ^ M := Nat.mul_le_mul_left _ ih
      _ = 2 * (M + 1) ^ (M + 1) := by
            rw [Nat.pow_succ]
            ring
      _ ≤ (M + 2) ^ (M + 1) := hbin
      _ = (M + 1 + 1) ^ (M + 1) := rfl

theorem factorial_le_succ_pow (M : ℕ) : Nat.factorial M ≤ (M + 1) ^ M := by
  have h := two_pow_mul_factorial_le M
  have hpow : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by decide)
  have : Nat.factorial M ≤ 2 ^ M * Nat.factorial M :=
    Nat.le_mul_of_pos_left _ hpow
  exact le_trans this h

theorem digitLength_pow_le (a k : ℕ) (_ha : 1 ≤ a) :
    digitLength (a ^ k) ≤ k * digitLength a + 1 := by
  have hlt : a ^ k < 10 ^ (k * digitLength a + 1) := by
    by_cases hk : k = 0
    · subst hk
      simp
    · have ha_lt : a < 10 ^ digitLength a := lt_pow_digitLength a
      have hpow : a ^ k < (10 ^ digitLength a) ^ k :=
        Nat.pow_lt_pow_left ha_lt hk
      have hbase : (10 ^ digitLength a) ^ k = 10 ^ (digitLength a * k) :=
        (Nat.pow_mul 10 (digitLength a) k).symm
      have hlt' : a ^ k < 10 ^ (digitLength a * k) := by simpa [hbase] using hpow
      have hle : 10 ^ (digitLength a * k) ≤ 10 ^ (k * digitLength a + 1) :=
        Nat.pow_le_pow_right (by decide) (by
          have : digitLength a * k = k * digitLength a := Nat.mul_comm _ _
          omega)
      exact lt_of_lt_of_le hlt' hle
  have : (Nat.digits 10 (a ^ k)).length ≤ k * digitLength a + 1 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) (a ^ k)).mpr hlt
  simpa [digitLength_eq_digits_length] using this

theorem digitLength_factorial_le_mul {M : ℕ} (hM : 1 ≤ M) :
    digitLength (Nat.factorial M) ≤ M * (M + 1) + 1 := by
  have hle := factorial_le_succ_pow M
  have hmono := digitLength_mono hle
  have hpow := digitLength_pow_le (M + 1) M (by omega)
  have hlen : digitLength (M + 1) ≤ M + 1 := digitLength_le_self (by omega)
  have : digitLength ((M + 1) ^ M) ≤ M * (M + 1) + 1 := by
    have := le_trans hpow (Nat.add_le_add_right (Nat.mul_le_mul_left M hlen) 1)
    exact this
  exact le_trans hmono this

theorem digitLength_le_quadratic_of_max_value {n M : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M) (hM : 1 ≤ M) :
    digitLength n ≤ 2 * (M * (M + 1) + 1) + 1 := by
  have hD := digitLength_le_two_mul_factorial_digits hT hS hvals hM
  have hF := digitLength_factorial_le_mul hM
  have : 2 * digitLength (Nat.factorial M) + 1 ≤ 2 * (M * (M + 1) + 1) + 1 := by
    omega
  exact le_trans hD this

/-! ## Large maximal values -/

theorem digitLength_eq_log_add_one {n : ℕ} (hn : n ≠ 0) :
    digitLength n = Nat.log 10 n + 1 := by
  rw [digitLength_eq_digits_length, Nat.length_digits 10 n (by decide) hn]

theorem natLog_le_log_div {n : ℕ} (hn : n ≠ 0) :
    (Nat.log 10 n : ℝ) ≤ Real.log n / Real.log 10 := by
  have hpow : (10 : ℕ) ^ Nat.log 10 n ≤ n := Nat.pow_log_le_self 10 hn
  have hpos : (0 : ℝ) < 10 ^ Nat.log 10 n := by positivity
  have hle : ((10 : ℕ) ^ Nat.log 10 n : ℝ) ≤ n := by exact_mod_cast hpow
  have hlog : Real.log ((10 : ℝ) ^ Nat.log 10 n) ≤ Real.log n :=
    Real.log_le_log hpos hle
  have hlogpow : Real.log ((10 : ℝ) ^ Nat.log 10 n) =
      (Nat.log 10 n : ℝ) * Real.log 10 := by
    rw [Real.log_pow]
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have : (Nat.log 10 n : ℝ) * Real.log 10 ≤ Real.log n := by
    simpa [hlogpow] using hlog
  exact (le_div_iff₀ hlog10).mpr this

theorem digitLength_le_log_add_one {n : ℕ} (hn : n ≠ 0) :
    (digitLength n : ℝ) ≤ Real.log n / Real.log 10 + 1 := by
  have h := natLog_le_log_div hn
  have heq : (digitLength n : ℝ) = (Nat.log 10 n : ℝ) + 1 := by
    exact_mod_cast digitLength_eq_log_add_one hn
  linarith

theorem log_factorial_le {M : ℕ} (_hM : 1 ≤ M) :
    Real.log (Nat.factorial M) ≤
      (M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2 := by
  have hnat := two_pow_mul_factorial_le M
  have hpos : (0 : ℝ) < (2 : ℝ) ^ M * Nat.factorial M := by positivity
  have hle : ((2 : ℝ) ^ M * Nat.factorial M) ≤ ((M + 1 : ℕ) : ℝ) ^ M := by
    exact_mod_cast hnat
  have hlog := Real.log_le_log hpos hle
  have hleft : Real.log ((2 : ℝ) ^ M * Nat.factorial M) =
      (M : ℝ) * Real.log 2 + Real.log (Nat.factorial M) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hright : Real.log (((M + 1 : ℕ) : ℝ) ^ M) =
      (M : ℝ) * Real.log (M + 1) := by
    rw [Real.log_pow]
    simp
  linarith

theorem digitLength_real_le_of_max_value {n M : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M) (_hM : 1 ≤ M) :
    (digitLength n : ℝ) ≤
      (Real.log (digitLength n) + Real.log (Nat.factorial M)) / Real.log 10 + 1 := by
  have hn : n ≠ 0 := member_ne_zero_of_truncation hT hS
  have hle := truncationSum_le_digitLength_mul hT hS hvals
  have hDpos : 0 < digitLength n := digitLength_pos_of_ne_zero hn
  have hprod : digitLength n * Nat.factorial M ≠ 0 := by
    have : 0 < digitLength n * Nat.factorial M :=
      Nat.mul_pos hDpos (Nat.factorial_pos M)
    omega
  have hmono : digitLength n ≤ digitLength (digitLength n * Nat.factorial M) :=
    digitLength_mono hle
  have hlog := digitLength_le_log_add_one hprod
  have hDne : (digitLength n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hDpos)
  have hlogmul : Real.log ((digitLength n * Nat.factorial M : ℕ) : ℝ) =
      Real.log (digitLength n) + Real.log (Nat.factorial M) := by
    rw [Nat.cast_mul, Real.log_mul]
    · exact_mod_cast (Nat.ne_of_gt hDpos)
    · exact_mod_cast (Nat.factorial_ne_zero M)
  have hcast : (digitLength n : ℝ) ≤
      (digitLength (digitLength n * Nat.factorial M) : ℝ) := by
    exact_mod_cast hmono
  have hbound : (digitLength n : ℝ) ≤
      Real.log ((digitLength n * Nat.factorial M : ℕ) : ℝ) / Real.log 10 + 1 :=
    le_trans hcast hlog
  rw [hlogmul] at hbound
  exact hbound

theorem log_digitLength_le_of_max_value {n M : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hS : truncationSum bs = n)
    (hvals : ∀ b ∈ bs, blockValue b ≤ M) (hM : 1 ≤ M) :
    Real.log (digitLength n) ≤ Real.log (2 * (M * (M + 1) + 1) + 1) := by
  have hn : n ≠ 0 := member_ne_zero_of_truncation hT hS
  have hDpos : 0 < digitLength n := digitLength_pos_of_ne_zero hn
  have hle := digitLength_le_quadratic_of_max_value hT hS hvals hM
  exact Real.log_le_log (by exact_mod_cast hDpos) (by exact_mod_cast hle)

theorem log_quadratic_bound_le {M : ℕ} (hM : 1 ≤ M) :
    Real.log (2 * (M * (M + 1) + 1) + 1) ≤ Real.log 8 + 2 * Real.log M := by
  have hle : 2 * (M * (M + 1) + 1) + 1 ≤ 8 * M * M := by
    have hstep : M * (M + 1) ≤ M * (2 * M) := Nat.mul_le_mul_left M (by omega)
    have hleft : 2 * (M * (M + 1) + 1) + 1 ≤ 2 * (M * (2 * M) + 1) + 1 := by
      have := Nat.add_le_add_right hstep 1
      have := Nat.mul_le_mul_left 2 this
      omega
    have hsimp : 2 * (M * (2 * M) + 1) + 1 = 4 * (M * M) + 3 := by ring
    have hsq : 1 ≤ M * M := Nat.mul_le_mul hM hM
    have hthree : 3 ≤ 4 * (M * M) := by
      have : 4 ≤ 4 * (M * M) := Nat.le_mul_of_pos_right 4 (Nat.mul_pos hM hM)
      omega
    have hsum : 4 * (M * M) + 3 ≤ 4 * (M * M) + 4 * (M * M) :=
      Nat.add_le_add_left hthree _
    have heq : 4 * (M * M) + 4 * (M * M) = 8 * M * M := by ring
    calc
      2 * (M * (M + 1) + 1) + 1 ≤ 2 * (M * (2 * M) + 1) + 1 := hleft
      _ = 4 * (M * M) + 3 := hsimp
      _ ≤ 4 * (M * M) + 4 * (M * M) := hsum
      _ = 8 * M * M := heq
  have hpos : (0 : ℝ) < ((2 * (M * (M + 1) + 1) + 1 : ℕ) : ℝ) := by positivity
  have hleR :
      ((2 * (M * (M + 1) + 1) + 1 : ℕ) : ℝ) ≤ ((8 * M * M : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hlog := Real.log_le_log hpos hleR
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hprod : Real.log ((8 * M * M : ℕ) : ℝ) =
      Real.log 8 + Real.log M + Real.log M := by
    have : ((8 * M * M : ℕ) : ℝ) = 8 * (M : ℝ) * M := by simp
    rw [this, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hMpos.ne']
  have hlog' :
      Real.log ((2 * (M * (M + 1) + 1) + 1 : ℕ) : ℝ) ≤
        Real.log 8 + Real.log M + Real.log M :=
    le_trans hlog (by rw [hprod])
  have hcast :
      Real.log (2 * ((M : ℝ) * ((M : ℝ) + 1) + 1) + 1) =
        Real.log ((2 * (M * (M + 1) + 1) + 1 : ℕ) : ℝ) := by
    norm_cast
  rw [hcast]
  linarith

theorem log_succ_sub_log_pred_le {M : ℕ} (hM : 2 ≤ M) :
    Real.log (M + 1) - Real.log (M - 1) ≤ 2 / ((M : ℝ) - 1) := by
  have hpred : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hratio : Real.log (M + 1) - Real.log (M - 1) =
      Real.log (((M : ℝ) + 1) / ((M : ℝ) - 1)) := by
    have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (M : ℝ) - 1 := hpred
    have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hMpred : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
      have : 0 < M - 1 := by omega
      exact_mod_cast this
    rw [show (M : ℝ) + 1 = ((M + 1 : ℕ) : ℝ) by simp,
      show (M : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp]
    rw [← Real.log_div hM1.ne' hMpred.ne']
  have hfrac : ((M : ℝ) + 1) / ((M : ℝ) - 1) = 1 + 2 / ((M : ℝ) - 1) := by
    field_simp
    ring
  have hpos : (0 : ℝ) < 1 + 2 / ((M : ℝ) - 1) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [hratio, hfrac]
  linarith

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have := Real.log_sqrt (le_of_lt hx)
    linarith
  have hle : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    have := Real.log_le_sub_one_of_pos hs
    linarith
  linarith

theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  have hexp : Real.exp (1 / 2) < 2 := by
    by_contra hge
    have hge' : (2 : ℝ) ≤ Real.exp (1 / 2) := le_of_not_gt hge
    have hmul : (4 : ℝ) ≤ Real.exp 1 := by
      have := mul_le_mul hge' hge' (by norm_num) (le_of_lt hpos)
      nlinarith
    have : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  have := Real.log_lt_log hpos hexp
  simpa using this

theorem log_eight_lt_three : Real.log 8 < 3 := by
  have h8 : (8 : ℝ) < Real.exp 3 := by
    have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hpow : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ h2 (by norm_num) (by decide)
    have hexp : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have : (8 : ℝ) = 2 ^ 3 := by norm_num
    linarith
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 8) h8
  simpa using this

theorem log_ten_lt_three : Real.log 10 < 3 := by
  have h10 : (10 : ℝ) < Real.exp 3 := by
    have hgt : (2.7 : ℝ) < Real.exp 1 :=
      lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    have hexp : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have : (10 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
    linarith
  have := Real.log_lt_log (by norm_num : (0 : ℝ) < 10) h10
  simpa using this

theorem exists_large_maxValue_ranking :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M →
      ∀ n bs,
        IsTruncation n bs →
        truncationSum bs = n →
        (∀ b ∈ bs, blockValue b ≤ M) →
        2 ≤ M →
          digitLength n < M * digitLength (M - 1) := by
  refine ⟨4096, ?_⟩
  intro M hM0 n bs hT hS hvals _hM2
  have hM : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMreal : (4096 : ℝ) ≤ M := by exact_mod_cast hM0
  have hMpos : (0 : ℝ) < M := by linarith
  have hD := digitLength_real_le_of_max_value hT hS hvals hM
  have hlogD := log_digitLength_le_of_max_value hT hS hvals hM
  have hquad := log_quadratic_bound_le hM
  have hlogfac := log_factorial_le hM
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hupper :
      (digitLength n : ℝ) ≤
        (Real.log 8 + 2 * Real.log M +
            ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2)) /
          Real.log 10 + 1 := by
    have hnum :
        Real.log (digitLength n) + Real.log (Nat.factorial M) ≤
          Real.log 8 + 2 * Real.log M +
            ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2) := by
      have := add_le_add (le_trans hlogD hquad) hlogfac
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hlog10)
    linarith
  have htarget :
      (M : ℝ) * Real.log ((M : ℝ) - 1) / Real.log 10 ≤
        (M : ℝ) * digitLength (M - 1) := by
    have hlt : ((M - 1 : ℕ) : ℝ) < (10 : ℝ) ^ digitLength (M - 1) := by
      exact_mod_cast lt_pow_digitLength (M - 1)
    have hpospred : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
      have : 0 < M - 1 := by omega
      exact_mod_cast this
    have hloglt : Real.log ((M - 1 : ℕ) : ℝ) <
        (digitLength (M - 1) : ℝ) * Real.log 10 := by
      have := Real.log_lt_log hpospred hlt
      have hpow : Real.log ((10 : ℝ) ^ digitLength (M - 1)) =
          (digitLength (M - 1) : ℝ) * Real.log 10 := by
        rw [Real.log_pow]
      simpa [hpow] using this
    have hdiv : Real.log ((M - 1 : ℕ) : ℝ) / Real.log 10 <
        (digitLength (M - 1) : ℝ) :=
      (div_lt_iff₀ hlog10).mpr hloglt
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      simp
    have hMnonneg : (0 : ℝ) ≤ M := by positivity
    have : (M : ℝ) * (Real.log ((M - 1 : ℕ) : ℝ) / Real.log 10) ≤
        (M : ℝ) * digitLength (M - 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt hdiv) hMnonneg
    simpa [hcast, mul_div_assoc] using this
  have hgap := log_succ_sub_log_pred_le hM2
  have hdiff :
      (M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log ((M : ℝ) - 1) ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℝ) ≤ M)
    have hden : (0 : ℝ) < (M : ℝ) - 1 := by linarith
    have hratio : (M : ℝ) / ((M : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hden]
      linarith
    have : (M : ℝ) * (2 / ((M : ℝ) - 1)) = 2 * ((M : ℝ) / ((M : ℝ) - 1)) := by
      field_simp
    have : (M : ℝ) * (2 / ((M : ℝ) - 1)) ≤ 4 := by
      nlinarith
    linarith
  have hlogM : Real.log M ≤ 2 * Real.sqrt M := log_le_two_sqrt hMpos
  have hsqrt : (64 : ℝ) ≤ Real.sqrt M := by
    have hsq : (64 : ℝ) ^ 2 ≤ M := by
      have : (64 : ℝ) ^ 2 = 4096 := by norm_num
      rw [this]
      exact hMreal
    exact (Real.le_sqrt (by positivity) (le_of_lt hMpos)).mpr hsq
  have hsqrtle : Real.sqrt M ≤ (M : ℝ) / 64 := by
    have hsq : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (le_of_lt hMpos)
    have hmul : Real.sqrt M * 64 ≤ Real.sqrt M * Real.sqrt M :=
      mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    have : Real.sqrt M * 64 ≤ M := by linarith
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr this
  have hlogbound : 2 * Real.log M ≤ (M : ℝ) / 16 := by
    have h1 : 2 * Real.log M ≤ 4 * Real.sqrt M := by linarith
    have h2 : 4 * Real.sqrt M ≤ (M : ℝ) / 16 := by
      have : 4 * Real.sqrt M ≤ 4 * ((M : ℝ) / 64) :=
        mul_le_mul_of_nonneg_left hsqrtle (by norm_num)
      have : 4 * ((M : ℝ) / 64) = (M : ℝ) / 16 := by ring
      linarith
    linarith
  have hlog2 := half_lt_log_two
  have hlog8 : Real.log 8 < 3 := log_eight_lt_three
  have hlog10lt : Real.log 10 < 3 := log_ten_lt_three
  have hconst :
      Real.log 8 + Real.log 10 + 4 + 2 * Real.log M < (M : ℝ) * Real.log 2 := by
    have hleft : Real.log 8 + Real.log 10 + 4 + 2 * Real.log M <
        10 + (M : ℝ) / 16 := by
      linarith
    have hright : 10 + (M : ℝ) / 16 < (M : ℝ) * Real.log 2 := by
      have hhalf : (M : ℝ) / 2 < (M : ℝ) * Real.log 2 := by
        have := mul_lt_mul_of_pos_left hlog2 hMpos
        linarith
      have hgap : 10 + (M : ℝ) / 16 < (M : ℝ) / 2 := by
        nlinarith
      linarith
    linarith
  have hmain :
      Real.log 8 + 2 * Real.log M +
          ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2) + Real.log 10 <
        (M : ℝ) * Real.log ((M : ℝ) - 1) := by
    have hbound :
        Real.log 8 + 2 * Real.log M +
            ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2) + Real.log 10 ≤
          Real.log 8 + Real.log 10 + 2 * Real.log M + 4 -
            (M : ℝ) * Real.log 2 +
            (M : ℝ) * Real.log ((M : ℝ) - 1) := by
      linarith
    have hlt :
        Real.log 8 + Real.log 10 + 2 * Real.log M + 4 -
            (M : ℝ) * Real.log 2 +
            (M : ℝ) * Real.log ((M : ℝ) - 1) <
          (M : ℝ) * Real.log ((M : ℝ) - 1) := by
      linarith
    exact lt_of_le_of_lt hbound hlt
  have hneed :
      (Real.log 8 + 2 * Real.log M +
          ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2)) /
        Real.log 10 + 1 <
          (M : ℝ) * Real.log ((M : ℝ) - 1) / Real.log 10 := by
    have hdiv :
        (Real.log 8 + 2 * Real.log M +
            ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2) + Real.log 10) /
          Real.log 10 <
            (M : ℝ) * Real.log ((M : ℝ) - 1) / Real.log 10 :=
      div_lt_div_of_pos_right hmain hlog10
    have hre :
        (Real.log 8 + 2 * Real.log M +
            ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2)) /
          Real.log 10 + 1 =
        (Real.log 8 + 2 * Real.log M +
            ((M : ℝ) * Real.log (M + 1) - (M : ℝ) * Real.log 2) + Real.log 10) /
          Real.log 10 := by
      field_simp [hlog10.ne']
    rw [hre]
    exact hdiv
  have hltReal : (digitLength n : ℝ) < ((M * digitLength (M - 1) : ℕ) : ℝ) := by
    have : (digitLength n : ℝ) < (M : ℝ) * digitLength (M - 1) :=
      lt_of_le_of_lt hupper (lt_of_lt_of_le hneed htarget)
    simpa [Nat.cast_mul] using this
  exact_mod_cast hltReal

theorem maxBlockCount_eq_div_of_large_maxValue :
    ∃ M0 : ℕ, ∀ M, M0 ≤ M →
      ∀ n bs,
        IsTruncation n bs →
        truncationSum bs = n →
        (∀ b ∈ bs, blockValue b ≤ M) →
        (∃ b ∈ bs, blockValue b = M) →
        2 ≤ M →
          maxBlockCount bs M = n / Nat.factorial M := by
  obtain ⟨M0, hM0⟩ := exists_large_maxValue_ranking
  refine ⟨M0, ?_⟩
  intro M hM n bs hT hS hvals _hocc hM2
  exact maxBlockCount_eq_div_of_digitLength hM2 hT hS hvals (hM0 M hM n bs hT hS hvals hM2)

/-! ## Hierarchy -/

/-- Blocks whose value is not `M`. -/
def remainingBlocks (bs : List (List ℕ)) (M : ℕ) : List (List ℕ) :=
  bs.filter fun b => decide (blockValue b ≠ M)

/-- Largest remaining block value, or `0` if none remain. -/
def nextMaximalValue (bs : List (List ℕ)) (M : ℕ) : ℕ :=
  ((remainingBlocks bs M).map blockValue).foldl max 0

theorem nextMaximalValue_lt_of_max {bs : List (List ℕ)} {M : ℕ}
    (hM : 2 ≤ M) (hvals : ∀ b ∈ bs, blockValue b ≤ M)
    (_hne : remainingBlocks bs M ≠ []) :
    nextMaximalValue bs M < M := by
  have hle : ∀ v ∈ (remainingBlocks bs M).map blockValue, v ≤ M - 1 := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    exact remainder_values_le_pred (by omega) hvals b hb
  have hfold : ∀ (xs : List ℕ) (a : ℕ),
      (∀ x ∈ xs, x ≤ M - 1) → a ≤ M - 1 → xs.foldl max a ≤ M - 1 := by
    intro xs
    induction xs with
    | nil =>
      intro a _ ha
      simpa using ha
    | cons x xs ih =>
      intro a hx ha
      have hxle : x ≤ M - 1 := hx x (by simp)
      have : max a x ≤ M - 1 := max_le ha hxle
      exact ih (max a x) (fun y hy => hx y (by simp [hy])) this
  have hstart : 0 ≤ M - 1 := Nat.zero_le _
  have := hfold ((remainingBlocks bs M).map blockValue) 0 hle hstart
  have : nextMaximalValue bs M ≤ M - 1 := this
  omega

theorem remainderSum_eq_sub_mul {bs : List (List ℕ)} {n M : ℕ}
    (hS : truncationSum bs = n) :
    remainderSum bs M = n - maxBlockCount bs M * Nat.factorial M := by
  have hsplit := truncationSum_eq_count_add_remainder bs M
  omega

/-- One hierarchy step: recover the multiplicity of `M`, then expose the
remaining factorial sum. -/
theorem hierarchy_step {bs : List (List ℕ)} {n M : ℕ}
    (hS : truncationSum bs = n)
    (hR : remainderSum bs M < Nat.factorial M) :
    maxBlockCount bs M = n / Nat.factorial M ∧
      remainderSum bs M = n - (n / Nat.factorial M) * Nat.factorial M ∧
      remainderSum bs M = truncationSum (remainingBlocks bs M) := by
  have hm := maxBlockCount_eq_div_of_remainder_lt hS hR
  refine ⟨hm, ?_, ?_⟩
  · rw [remainderSum_eq_sub_mul hS, hm]
  · simp [remainderSum, remainingBlocks, truncationSum]

theorem hierarchy_next_multiplicity {bs : List (List ℕ)} {n M : ℕ}
    (_hS : truncationSum bs = n)
    (_hR : remainderSum bs M < Nat.factorial M)
    (hnext : remainderSum (remainingBlocks bs M) (nextMaximalValue bs M) <
      Nat.factorial (nextMaximalValue bs M)) :
    maxBlockCount (remainingBlocks bs M) (nextMaximalValue bs M) =
      remainderSum bs M / Nat.factorial (nextMaximalValue bs M) := by
  have hsum : truncationSum (remainingBlocks bs M) = remainderSum bs M := by
    simp [remainderSum, remainingBlocks, truncationSum]
  have := maxBlockCount_eq_div_of_remainder_lt (bs := remainingBlocks bs M)
    (n := remainderSum bs M) (M := nextMaximalValue bs M) hsum hnext
  simpa [maxBlockCount] using this

/-- Largest block value in a list, or `0` for the empty list. -/
def maximalBlockValue (bs : List (List ℕ)) : ℕ :=
  (bs.map blockValue).foldl max 0

/-- Extract multiplicities while the current maximal value stays at least `2`
and its remainder is dominated. Fuel is the current block count, which drops
when the maximal value is removed. -/
def hierarchyExtract : ℕ → List (List ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | _fuel + 1, [] => []
  | fuel + 1, bs =>
    let M := maximalBlockValue bs
    if 2 ≤ M ∧ remainderSum bs M < Nat.factorial M then
      (M, maxBlockCount bs M) :: hierarchyExtract fuel (remainingBlocks bs M)
    else
      []

theorem hierarchyExtract_zero (bs : List (List ℕ)) :
    hierarchyExtract 0 bs = [] :=
  rfl

theorem le_foldl_max_start (xs : List ℕ) (a : ℕ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    exact le_trans (le_max_left a x) (ih (max a x))

theorem le_foldl_max_of_mem {xs : List ℕ} {a x : ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max_start ys (max a x))
    · exact ih hx

theorem foldl_max_le {xs : List ℕ} {a M : ℕ}
    (hx : ∀ x ∈ xs, x ≤ M) (ha : a ≤ M) : xs.foldl max a ≤ M := by
  induction xs generalizing a with
  | nil => simpa using ha
  | cons x xs ih =>
    have hxle : x ≤ M := hx x (by simp)
    exact ih (fun y hy => hx y (by simp [hy])) (max_le ha hxle)

theorem blockValue_le_maximalBlockValue {bs : List (List ℕ)} {b : List ℕ}
    (hb : b ∈ bs) : blockValue b ≤ maximalBlockValue bs :=
  le_foldl_max_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)

theorem blockValue_le_maximal (bs : List (List ℕ)) :
    ∀ b ∈ bs, blockValue b ≤ maximalBlockValue bs :=
  fun _ hb => blockValue_le_maximalBlockValue hb

theorem maximalBlockValue_le_of_forall {bs : List (List ℕ)} {M : ℕ}
    (h : ∀ b ∈ bs, blockValue b ≤ M) : maximalBlockValue bs ≤ M := by
  apply foldl_max_le
  · intro v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    exact h b hb
  · exact Nat.zero_le _

theorem maximalBlockValue_eq_of_max {bs : List (List ℕ)} {M : ℕ}
    (hvals : ∀ b ∈ bs, blockValue b ≤ M)
    (hocc : ∃ b ∈ bs, blockValue b = M) :
    maximalBlockValue bs = M := by
  refine le_antisymm (maximalBlockValue_le_of_forall hvals) ?_
  obtain ⟨b, hb, hval⟩ := hocc
  simpa [hval] using blockValue_le_maximalBlockValue hb

theorem nextMaximalValue_eq_maximal_remaining (bs : List (List ℕ)) (M : ℕ) :
    nextMaximalValue bs M = maximalBlockValue (remainingBlocks bs M) :=
  rfl

theorem remainingBlocks_length_eq (bs : List (List ℕ)) (M : ℕ) :
    (remainingBlocks bs M).length = bs.length - maxBlockCount bs M := by
  simpa [remainingBlocks] using length_filter_ne bs M

theorem maxBlockCount_pos_of_mem {bs : List (List ℕ)} {b : List ℕ} {M : ℕ}
    (hb : b ∈ bs) (hval : blockValue b = M) : 0 < maxBlockCount bs M := by
  have hmem : b ∈ bs.filter fun c => decide (blockValue c = M) := by
    simp [hb, hval]
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)

/-- Removing a value that occurs shortens the block list, so fuel equal to the
block count is enough to walk every dominated level. -/
theorem remainingBlocks_length_lt {bs : List (List ℕ)} {M : ℕ}
    (h : ∃ b ∈ bs, blockValue b = M) :
    (remainingBlocks bs M).length < bs.length := by
  obtain ⟨b, hb, hval⟩ := h
  have hpos := maxBlockCount_pos_of_mem hb hval
  have hle : maxBlockCount bs M ≤ bs.length := List.length_filter_le _ _
  rw [remainingBlocks_length_eq]
  omega

theorem hierarchyExtract_step {fuel : ℕ} {bs : List (List ℕ)} {n : ℕ}
    (hne : bs ≠ [])
    (hS : truncationSum bs = n)
    (hM : 2 ≤ maximalBlockValue bs)
    (hR : remainderSum bs (maximalBlockValue bs) <
      Nat.factorial (maximalBlockValue bs)) :
    hierarchyExtract (fuel + 1) bs =
      (maximalBlockValue bs, n / Nat.factorial (maximalBlockValue bs)) ::
        hierarchyExtract fuel (remainingBlocks bs (maximalBlockValue bs)) := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b rest =>
    simp [hierarchyExtract, hM, hR, maxBlockCount_eq_div_of_remainder_lt hS hR]

/-- Ranking form of the extraction: continue while the remaining digit budget
forces the packed bound below the current factorial. -/
def hierarchyExtractByRanking : ℕ → List (List ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | _fuel + 1, [] => []
  | fuel + 1, bs =>
    let M := maximalBlockValue bs
    if 2 ≤ M ∧
        digitBudget (remainingBlocks bs M) < M * digitLength (M - 1) then
      (M, maxBlockCount bs M) ::
        hierarchyExtractByRanking fuel (remainingBlocks bs M)
    else
      []

theorem maxBlockCount_eq_div_of_remaining_budget {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hM : 2 ≤ maximalBlockValue bs)
    (hbudget : digitBudget (remainingBlocks bs (maximalBlockValue bs)) <
      maximalBlockValue bs * digitLength (maximalBlockValue bs - 1)) :
    maxBlockCount bs (maximalBlockValue bs) =
      n / Nat.factorial (maximalBlockValue bs) :=
  maxBlockCount_eq_div_of_ranking hM hT hS (blockValue_le_maximal bs)
    (le_rfl) hbudget

theorem hierarchyExtractByRanking_step {fuel n : ℕ} {bs : List (List ℕ)}
    (hne : bs ≠ [])
    (hT : IsTruncation n bs)
    (hS : truncationSum bs = n)
    (hM : 2 ≤ maximalBlockValue bs)
    (hbudget : digitBudget (remainingBlocks bs (maximalBlockValue bs)) <
      maximalBlockValue bs * digitLength (maximalBlockValue bs - 1)) :
    hierarchyExtractByRanking (fuel + 1) bs =
      (maximalBlockValue bs, n / Nat.factorial (maximalBlockValue bs)) ::
        hierarchyExtractByRanking fuel
          (remainingBlocks bs (maximalBlockValue bs)) := by
  have hcount := maxBlockCount_eq_div_of_remaining_budget hT hS hM hbudget
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b rest =>
    simp [hierarchyExtractByRanking, hM, hbudget, hcount]

/-! ### Recovery on known witnesses -/

theorem recovery_145 :
    maxBlockCount [[1], [4], [5]] 5 = 145 / Nat.factorial 5 := by
  have hR : remainderSum [[1], [4], [5]] 5 < Nat.factorial 5 := by decide
  exact maxBlockCount_eq_div_of_remainder_lt (n := 145) (by decide) hR

theorem recovery_40585 :
    maxBlockCount exampleBlocks40585 8 = 40585 / Nat.factorial 8 := by
  have hR : remainderSum exampleBlocks40585 8 < Nat.factorial 8 := by decide
  exact maxBlockCount_eq_div_of_remainder_lt (n := 40585) (by decide) hR

theorem recovery_A5 :
    maxBlockCount exampleBlocksA5 18 =
      6402374184741226 / Nat.factorial 18 := by
  have hR : remainderSum exampleBlocksA5 18 < Nat.factorial 18 := by native_decide
  exact maxBlockCount_eq_div_of_remainder_lt (n := 6402374184741226) (by native_decide) hR

theorem sideSum_subtraction_145 :
    truncationSum [[5]] - truncationSum [[1], [4]] =
      Nat.factorial 5 - (Nat.factorial 1 + Nat.factorial 4) := by
  decide

end A182478
