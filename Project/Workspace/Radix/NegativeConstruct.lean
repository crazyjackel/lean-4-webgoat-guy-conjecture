import Project.Workspace.Radix.NegativeBuild
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring

/-!
# Negative-radix residue classes

For every base `b ≥ 2`, the negative radix `-b` has infinitely many factorial
solutions in every residue class. The constructed solution ends in the
parameter `M`, and the other blocks have length at most three.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace RadixFactorion

/-- Width multiplier for the negative-radix construction. -/
def negativeWidthFactor (b c : ℕ) : ℕ :=
  4 * (Nat.factorial (b - 1) + (c + 1) * (b + 1) + 2 * negGapBound b +
    4 * negCostBound b + 20 * b + 16)

theorem negativeWidthFactor_pos (b c : ℕ) : 1 ≤ negativeWidthFactor b c := by
  unfold negativeWidthFactor
  omega

/-- Threshold above which the negative-radix construction applies. -/
def negativeConstructionThreshold (b c : ℕ) : ℕ :=
  let k := negGapBound b
  let A := negativeWidthFactor b c
  let Cdiv := b * b * (8 + 40 * b + 48 + 2 * k + 8)
  let Cdig := 4 * negCostBound b + c + 8
  max (2 * b ^ (2 * A + 2))
    (max (c + 1)
      (max (b ^ (2 * Cdiv + 2))
        (max (Cdiv * (2 * Cdiv + 2))
          (max (b ^ (2 * Cdig + 2))
            (max (Cdig * (2 * Cdig + 2)) (max (k + 1) (b + 2)))))))

theorem negativeBlockValue_pad {b M t : ℕ} (hb : 2 ≤ b) :
    negativeBlockValue b (padNeg b M t) = M := by
  rw [negativeBlockValue_eq, blockRadixValue, padNeg_eval hb]

/-- A negative-radix partition is a radix factorion of its value. -/
theorem isRadixFactorion_of_negPartition {b n M : ℕ} {tail : List (List ℕ)} {t : ℕ}
    (hb : 2 ≤ b) (hn : 0 < n)
    (hblocks : ∀ blk ∈ tail, 0 < blk.length ∧ blk.length ≤ 3 ∧
      0 ≤ negativeBlockValue b blk)
    (hcost : negCost b (padNeg b M t :: tail) = n)
    (hdigits : signedOfDigits (-(b : ℤ)) (padNeg b M t :: tail).flatten = n)
    (hpad : 0 ≤ negativeBlockValue b (padNeg b M t))
    (hnonempty : padNeg b M t ≠ [])
    (htailDigits : ∀ blk ∈ tail, ∀ d ∈ blk, d < b) :
    IsRadixFactorion (-(b : ℤ)) n (padNeg b M t :: tail).flatten := by
  refine ⟨hn, hdigits, ?_⟩
  refine ⟨padNeg b M t :: tail, ?_, ?_⟩
  · refine ⟨by simp, ?_, rfl⟩
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | htail
    · refine ⟨hnonempty, ?_, ?_⟩
      · intro d hd
        simpa [IsRadixDigit, radixBase] using padNeg_digits_lt (t := t) hb d hd
      · simpa [blockRadixValue, negativeBlockValue_eq] using hpad
    · have hb' := hblocks blk htail
      refine ⟨List.ne_nil_of_length_pos hb'.1, ?_, ?_⟩
      · intro d hd
        simpa [IsRadixDigit, radixBase] using htailDigits blk htail d hd
      · simpa [blockRadixValue, negativeBlockValue_eq] using hb'.2.2
  · have hweight :
        partitionWeight (-(b : ℤ)) factorialWeight (padNeg b M t :: tail) =
          negCost b (padNeg b M t :: tail) := by
      unfold partitionWeight negCost factorialWeight blockWeight blockNatValue
      congr 1
      apply List.map_congr_left
      intro blk hblk
      have hval : blockNatValue (-(b : ℤ)) blk = negBlockNat b blk := by
        unfold negBlockNat blockNatValue blockRadixValue
        rw [negativeBlockValue_eq]
        rfl
      change Nat.factorial (blockNatValue (-(b : ℤ)) blk) =
        Nat.factorial (negBlockNat b blk)
      rw [hval]
    rw [hweight, hcost]

/-- Absolute value of a negative-radix evaluation is bounded by the place value. -/
theorem signedOfDigits_neg_natAbs_le {b : ℕ} (hb : 1 ≤ b) :
    ∀ ds : List ℕ, (∀ d ∈ ds, d < b) →
      (signedOfDigits (-(b : ℤ)) ds).natAbs ≤ b ^ ds.length - 1
  | [], _ => by simp [signedOfDigits]
  | d :: ds, hd => by
    have hd0 : d < b := hd d (by simp)
    have hds : ∀ e ∈ ds, e < b := fun e he => hd e (by simp [he])
    have ih := signedOfDigits_neg_natAbs_le hb ds hds
    have hval : signedOfDigits (-(b : ℤ)) (d :: ds) =
        (d : ℤ) - (b : ℤ) * signedOfDigits (-(b : ℤ)) ds := by
      simp [signedOfDigits]
      ring
    rw [hval]
    have hsub : ((d : ℤ) - (b : ℤ) * signedOfDigits (-(b : ℤ)) ds).natAbs ≤
        d + b * (signedOfDigits (-(b : ℤ)) ds).natAbs := by
      have h1 := Int.natAbs_sub_le (d : ℤ) ((b : ℤ) * signedOfDigits (-(b : ℤ)) ds)
      have h2 : ((b : ℤ) * signedOfDigits (-(b : ℤ)) ds).natAbs =
          b * (signedOfDigits (-(b : ℤ)) ds).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have h3 : ((d : ℤ)).natAbs = d := Int.natAbs_natCast d
      simpa [h2, h3] using h1
    have hbound : d + b * (signedOfDigits (-(b : ℤ)) ds).natAbs ≤
        b ^ (ds.length + 1) - 1 := by
      have hdle : d ≤ b - 1 := Nat.le_pred_of_lt hd0
      have hmul : b * (signedOfDigits (-(b : ℤ)) ds).natAbs ≤
          b * (b ^ ds.length - 1) :=
        Nat.mul_le_mul_left b ih
      have hsum : d + b * (signedOfDigits (-(b : ℤ)) ds).natAbs ≤
          (b - 1) + b * (b ^ ds.length - 1) :=
        Nat.add_le_add hdle hmul
      have hpow : b * b ^ ds.length = b ^ (ds.length + 1) := by
        rw [pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ b ^ ds.length := Nat.succ_le_of_lt (pow_pos (by omega) _)
      have hdist : b * (b ^ ds.length - 1) = b * b ^ ds.length - b := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : (b - 1) + b * (b ^ ds.length - 1) = b ^ (ds.length + 1) - 1 := by
        rw [hdist, hpow]
        have hbpos : 1 ≤ b := hb
        have hbig : b ≤ b ^ (ds.length + 1) := by
          rw [← hpow]
          exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
        omega
      exact hsum.trans_eq this
    simpa [List.length_cons] using hsub.trans hbound

/-- Canonical negative digits of `x` are at least as long as the positive digit length, up to one place. -/
theorem neg_length_ge_digits {b x : ℕ} (hb : 2 ≤ b) (hx : 0 < x) :
    (Nat.digits b x).length ≤ (negRadixDigits b x).length + 1 := by
  have hdig : ∀ d ∈ negRadixDigits b x, d < b :=
    fun d hd => negRadixDigitsFuel_lt (by omega) _ _ d hd
  have habs := signedOfDigits_neg_natAbs_le (b := b) (by omega) (negRadixDigits b x) hdig
  have heval := signedOfDigits_negRadixDigits hb x
  have hxabs : (signedOfDigits (-(b : ℤ)) (negRadixDigits b x)).natAbs = x := by
    rw [heval]
    exact Int.natAbs_natCast x
  have hxle : x ≤ b ^ (negRadixDigits b x).length - 1 := by
    simpa [hxabs] using habs
  have hxlt : x < b ^ (negRadixDigits b x).length := by
    have : 1 ≤ b ^ (negRadixDigits b x).length :=
      Nat.succ_le_of_lt (pow_pos (by omega) _)
    omega
  have := (Nat.digits_length_le_iff (by omega : 1 < b) x).mpr hxlt
  omega

/-- Even width at least the negative-radix length. -/
def negEvenWidth (b n : ℕ) : ℕ :=
  let L := (negRadixDigits b n).length
  L + L % 2

theorem negEvenWidth_even (b n : ℕ) : Even (negEvenWidth b n) := by
  change Even ((negRadixDigits b n).length + (negRadixDigits b n).length % 2)
  rw [Nat.even_iff]
  have hmod := Nat.mod_lt (negRadixDigits b n).length (by decide : 0 < 2)
  omega

theorem negEvenWidth_ge (b n : ℕ) :
    (negRadixDigits b n).length ≤ negEvenWidth b n := by
  change (negRadixDigits b n).length ≤
    (negRadixDigits b n).length + (negRadixDigits b n).length % 2
  omega

theorem negEvenWidth_le (b n : ℕ) :
    negEvenWidth b n ≤ (negRadixDigits b n).length + 1 := by
  change (negRadixDigits b n).length + (negRadixDigits b n).length % 2 ≤
    (negRadixDigits b n).length + 1
  have := Nat.mod_lt (negRadixDigits b n).length (by decide : 0 < 2)
  omega

/-- Singleton blocks of a digit string. -/
def negSingletonBlocks : List ℕ → List (List ℕ)
  | [] => []
  | d :: ds => [d] :: negSingletonBlocks ds

theorem negSingletonBlocks_flatten (ds : List ℕ) :
    (negSingletonBlocks ds).flatten = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp [negSingletonBlocks, ih]

theorem negSingletonBlocks_short (ds : List ℕ) :
    ∀ blk ∈ negSingletonBlocks ds, 0 < blk.length ∧ blk.length ≤ 3 ∧
      (∀ d ∈ blk, d ∈ ds) := by
  induction ds with
  | nil => simp [negSingletonBlocks]
  | cons d ds ih =>
    intro blk hblk
    simp [negSingletonBlocks] at hblk
    rcases hblk with rfl | htail
    · refine ⟨by simp, by simp, ?_⟩
      intro e he
      simp at he
      simp [he]
    · obtain ⟨h1, h2, h3⟩ := ih blk htail
      refine ⟨h1, h2, ?_⟩
      intro e he
      simp [h3 e he]

theorem negSingletonBlocks_cost (b : ℕ) (ds : List ℕ) :
    negCost b (negSingletonBlocks ds) = (ds.map Nat.factorial).sum := by
  induction ds with
  | nil => simp [negSingletonBlocks, negCost]
  | cons d ds ih =>
    simp [negSingletonBlocks, negCost, negBlockNat, negativeBlockValue]
    exact ih

theorem negSingletonBlocks_nonneg (b : ℕ) (ds : List ℕ) :
    ∀ blk ∈ negSingletonBlocks ds, 0 ≤ negativeBlockValue b blk := by
  induction ds with
  | nil => simp [negSingletonBlocks]
  | cons d ds ih =>
    intro blk hblk
    simp [negSingletonBlocks] at hblk
    rcases hblk with rfl | htail
    · simp [negativeBlockValue]
    · exact ih blk htail

theorem negSingletonBlocks_digits {ds : List ℕ} {bound : ℕ}
    (hd : ∀ d ∈ ds, d < bound) :
    ∀ blk ∈ negSingletonBlocks ds, ∀ d ∈ blk, d < bound := by
  intro blk hblk d hdmem
  have := negSingletonBlocks_short ds blk hblk
  exact hd d (this.2.2 d hdmem)

theorem negRadixDigits_length_pos {b n : ℕ} (hn : n ≠ 0) :
    0 < (negRadixDigits b n).length := by
  have := negRadixDigits_length_succ (b := b) hn
  omega

/-- After two negative-radix steps, the remaining expansion is the expansion of the successor. -/
theorem neg_length_eq_two_add {b n m : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0)
    (hlt : m < n) (hq : negRadixQuot b (n : ℤ) ≠ 0)
    (hm : negRadixQuot b (negRadixQuot b (n : ℤ)) = (m : ℤ)) :
    (negRadixDigits b n).length = 2 + (negRadixDigits b m).length := by
  have hlen1 := negRadixDigits_length_succ (b := b) hn
  have hfuelpos : 2 * n + b + 1 = (2 * n + b) + 1 := by omega
  have htail :
      (negRadixDigitsFuel b (2 * n + b + 1) (negRadixQuot b (n : ℤ))).length =
        1 + (negRadixDigitsFuel b (2 * n + b)
          (negRadixQuot b (negRadixQuot b (n : ℤ)))).length := by
    rw [hfuelpos, negRadixDigitsFuel_cons hq]
    simp
    omega
  have hmterm := expansionTerminates_nat hb m
  have hfuelm : 2 * m + 2 ≤ 2 * n + b := by
    have : m + 1 ≤ n := Nat.succ_le_of_lt hlt
    omega
  have hsame :
      negRadixDigitsFuel b (2 * n + b) (m : ℤ) =
        negRadixDigitsFuel b (2 * m + 2) (m : ℤ) :=
    negRadixDigitsFuel_eq_of_le hfuelm hmterm
  have hdigits :
      negRadixDigitsFuel b (2 * m + 2) (m : ℤ) = negRadixDigits b m := by
    have hle : 2 * m + 2 ≤ 2 * m + b + 2 := by omega
    have := negRadixDigitsFuel_eq_of_le hle hmterm
    simpa [negRadixDigits] using this.symm
  rw [hlen1, htail, hm, hsame, hdigits]
  omega

/-- The two-step successor of a natural number with nonzero first quotient is positive. -/
theorem neg_two_step_pos {b n m : ℕ} (hb : 2 ≤ b) (hk : n / b ≠ 0)
    (hm : negRadixQuot b (negRadixQuot b (n : ℤ)) = (m : ℤ)) : m ≠ 0 := by
  have hneg : negRadixQuot b (n : ℤ) = -((n / b : ℕ) : ℤ) :=
    negRadixQuot_nat (by omega) n
  have hsecond := negRadixQuot_negNat (by omega : 0 < b) (n / b)
  rw [hneg, hsecond] at hm
  by_cases hmod : (n / b) % b = 0
  · simp [hmod] at hm
    have hm' : m = n / b / b := by exact_mod_cast hm.symm
    have hkpos : b ≤ n / b := by
      have : (n / b) % b = 0 := hmod
      have : b ∣ n / b := Nat.dvd_of_mod_eq_zero this
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hk) this
    have : 1 ≤ n / b / b := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr (by omega)
    omega
  · simp [hmod] at hm
    have hm1 : m = n / b / b + 1 := by exact_mod_cast hm.symm
    rw [hm1]
    exact Nat.succ_ne_zero _

theorem negRadixDigits_length_one_of_quot_zero {b n : ℕ} (hn : n ≠ 0)
    (hz : negRadixQuot b (n : ℤ) = 0) :
    (negRadixDigits b n).length = 1 := by
  have hlen := negRadixDigits_length_succ (b := b) hn
  rw [hz] at hlen
  have htail : negRadixDigitsFuel b (2 * n + b + 1) 0 = [] := by
    have : 2 * n + b + 1 = (2 * n + b) + 1 := by omega
    rw [this, negRadixDigitsFuel_zero]
  rw [htail] at hlen
  simpa using hlen

/-- A positive natural has odd negative-radix length. -/
theorem negRadixDigits_length_odd {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, n ≠ 0 → Odd (negRadixDigits b n).length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hk : n / b = 0
    · have hzero : negRadixQuot b (n : ℤ) = 0 := by
        rw [negRadixQuot_nat (by omega), hk]
        simp
      rw [negRadixDigits_length_one_of_quot_zero hn hzero]
      decide
    · have hn2 : 2 ≤ n := by
        have hbn : b ≤ n := by
          by_contra hlt
          exact hk (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
        omega
      obtain ⟨m, hm, hstep⟩ := negRadix_two_step_lt hb hn2
      rcases hstep with hz | hs
      · have hlen := negRadixDigits_length_one_of_quot_zero hn hz
        rw [hlen]
        decide
      · have hq : negRadixQuot b (n : ℤ) ≠ 0 := by
          rw [negRadixQuot_nat (by omega)]
          exact neg_ne_zero.mpr (by exact_mod_cast hk)
        have hm0 : m ≠ 0 := neg_two_step_pos hb hk hs
        have hlen := neg_length_eq_two_add hb hn hm hq hs
        have hodd := ih m hm hm0
        rw [hlen, Nat.add_comm]
        exact hodd.add_even (by decide : Even 2)

/-- Additive constant for the logarithmic negative-radix length bound. -/
def negLenAdd (b : ℕ) : ℕ :=
  2 * (b * b * b + b + 8) + b + 6

/-- Constant controlling the place value of a negative-radix expansion. -/
def negPlaceConst (b : ℕ) : ℕ :=
  2 * b ^ 4 * b ^ negLenAdd b + 4

theorem negPlaceConst_pos (b : ℕ) : 1 ≤ negPlaceConst b := by
  unfold negPlaceConst
  omega

/-- A nonzero natural smaller than the base has a one-digit negative expansion. -/
theorem negRadixDigits_length_one_of_lt {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) (hlt : n < b) :
    (negRadixDigits b n).length = 1 := by
  have hdiv : n / b = 0 := Nat.div_eq_of_lt hlt
  have hzero : negRadixQuot b (n : ℤ) = 0 := by
    rw [negRadixQuot_nat (by omega), hdiv]
    simp
  exact negRadixDigits_length_one_of_quot_zero hn hzero

theorem negRadixDigits_length_one : ∀ b : ℕ, 2 ≤ b → (negRadixDigits b 1).length = 1 := by
  intro b hb
  exact negRadixDigits_length_one_of_lt hb (by decide) (by omega)

/-- After two steps, a power of the base returns to the power two exponents lower. -/
theorem neg_pow_two_step {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    negRadixQuot b (negRadixQuot b ((b ^ k : ℕ) : ℤ)) = ((b ^ (k - 2) : ℕ) : ℤ) := by
  have hpow : b ^ k / b = b ^ (k - 1) := by
    have : b ^ k = b ^ (k - 1) * b := by
      have : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [← pow_succ, this]
    rw [this, Nat.mul_div_cancel _ (by omega)]
  have hq : negRadixQuot b ((b ^ k : ℕ) : ℤ) = -((b ^ (k - 1) : ℕ) : ℤ) := by
    rw [negRadixQuot_nat (by omega), hpow]
  rw [hq, negRadixQuot_negNat (by omega)]
  have hmod : b ^ (k - 1) % b = 0 := by
    have : b ∣ b ^ (k - 1) := dvd_pow_self b (by omega)
    exact Nat.mod_eq_zero_of_dvd this
  have hdiv : b ^ (k - 1) / b = b ^ (k - 2) := by
    have : b ^ (k - 1) = b ^ (k - 2) * b := by
      have : k - 2 + 1 = k - 1 := by omega
      rw [← pow_succ, this]
    rw [this, Nat.mul_div_cancel _ (by omega)]
  simp [hmod, hdiv]

theorem neg_pow_length {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, (negRadixDigits b (b ^ k)).length ≤ k + 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 2
    · interval_cases k
      · have hlen := negRadixDigits_length_one b hb
        simp [pow_zero, hlen]
      · have hsecond : negRadixQuot b (negRadixQuot b (b : ℤ)) = 1 := by
          have hq : negRadixQuot b (b : ℤ) = -1 := by
            rw [negRadixQuot_nat (by omega)]
            have : b / b = 1 := Nat.div_self (by omega)
            simp [this]
          rw [hq]
          change negRadixQuot b (-((1 : ℕ) : ℤ)) = 1
          rw [negRadixQuot_negNat (by omega : 0 < b) 1]
          have hmod : 1 % b = 1 := Nat.mod_eq_of_lt (by omega)
          have hne : 1 % b ≠ 0 := by omega
          simp [hne, Nat.div_eq_of_lt (by omega : 1 < b)]
        have hq : negRadixQuot b (b : ℤ) ≠ 0 := by
          rw [negRadixQuot_nat (by omega)]
          have : b / b = 1 := Nat.div_self (by omega)
          simp [this]
        have hlen := neg_length_eq_two_add (b := b) (n := b) (m := 1) hb (by omega) (by omega) hq hsecond
        have hlen1 := negRadixDigits_length_one b hb
        rw [pow_one, hlen, hlen1]
    · have hk2 : 2 ≤ k := by omega
      have hpos : b ^ k ≠ 0 := pow_ne_zero _ (by omega)
      have hlt : b ^ (k - 2) < b ^ k :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hq : negRadixQuot b ((b ^ k : ℕ) : ℤ) ≠ 0 := by
        rw [negRadixQuot_nat (by omega)]
        have hdiv : b ^ k / b = b ^ (k - 1) := by
          have : b ^ k = b ^ (k - 1) * b := by
            have : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
            rw [← pow_succ, this]
          rw [this, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv]
        exact neg_ne_zero.mpr (by exact_mod_cast pow_ne_zero _ (by omega))
      have hstep := neg_pow_two_step hb hk2
      have hlen := neg_length_eq_two_add hb hpos hlt hq hstep
      have ih' := ih (k - 2) (by omega)
      rw [hlen]
      omega

/-- `b ^ k - 1` written with remainder `b - 1`. -/
theorem pred_pow_split {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    b ^ k - 1 = (b - 1) + b * (b ^ (k - 1) - 1) := by
  have hpow : b ^ k = b * b ^ (k - 1) := by
    have : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [← pow_succ', this]
  have hpos : 1 ≤ b ^ (k - 1) := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hmul : b * (b ^ (k - 1) - 1) = b * b ^ (k - 1) - b := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hbpos : 1 ≤ b := by omega
  have hble : b ≤ b * b ^ (k - 1) := Nat.le_mul_of_pos_right _ (by omega)
  rw [hpow, hmul]
  omega

theorem pred_pow_mod {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (b ^ k - 1) % b = b - 1 := by
  rw [pred_pow_split hb hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem pred_pow_div {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (b ^ k - 1) / b = b ^ (k - 1) - 1 := by
  rw [pred_pow_split hb hk, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
    Nat.zero_add]

/-- After two steps, one less than a power returns to the power two exponents lower. -/
theorem neg_pred_pow_two_step {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    negRadixQuot b (negRadixQuot b ((b ^ k - 1 : ℕ) : ℤ)) = ((b ^ (k - 2) : ℕ) : ℤ) := by
  have hdiv := pred_pow_div hb (by omega : 1 ≤ k)
  have hq : negRadixQuot b ((b ^ k - 1 : ℕ) : ℤ) = -(((b ^ (k - 1) - 1 : ℕ) : ℤ)) := by
    rw [negRadixQuot_nat (by omega), hdiv]
  rw [hq, negRadixQuot_negNat (by omega)]
  have hmod2 := pred_pow_mod hb (by omega : 1 ≤ k - 1)
  have hne : (b ^ (k - 1) - 1) % b ≠ 0 := by
    rw [hmod2]
    omega
  have hdiv2 := pred_pow_div hb (by omega : 1 ≤ k - 1)
  simp [hne, hdiv2]
  have : 1 ≤ b ^ (k - 2) := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have hk2 : k - 1 - 1 = k - 2 := by omega
  rw [hk2]
  have hpos : 1 ≤ b ^ (k - 2) := this
  norm_cast
  omega

theorem neg_pred_pow_length {b : ℕ} (hb : 2 ≤ b) :
    ∀ k : ℕ, (negRadixDigits b (b ^ k - 1)).length ≤ k + 2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 2
    · interval_cases k
      · simp [pow_zero, negRadixDigits_zero]
      · have hlt : b ^ 1 - 1 < b := by
          simp [pow_one]
          omega
        have hne : b ^ 1 - 1 ≠ 0 := by
          simp [pow_one]
          omega
        have hlen := negRadixDigits_length_one_of_lt hb hne hlt
        omega
    · have hk2 : 2 ≤ k := by omega
      have hpos : b ^ k - 1 ≠ 0 := by
        have : 1 < b ^ k := Nat.one_lt_pow (by omega) (by omega)
        omega
      have hlt : b ^ (k - 2) < b ^ k - 1 := by
        have hpow : b ^ k = b ^ (k - 2) * (b * b) := by
          have hkadd : k - 2 + 2 = k := by omega
          calc
            b ^ k = b ^ (k - 2 + 2) := by rw [hkadd]
            _ = b ^ (k - 2) * b ^ 2 := pow_add _ _ _
            _ = b ^ (k - 2) * (b * b) := by rw [pow_two]
        have h4 : 4 ≤ b * b := by nlinarith
        have hle : b ^ (k - 2) * 4 ≤ b ^ k := by
          rw [hpow]
          exact Nat.mul_le_mul_left _ h4
        have hpowpos : 1 ≤ b ^ (k - 2) := Nat.succ_le_of_lt (pow_pos (by omega) _)
        have : b ^ (k - 2) + 1 ≤ b ^ (k - 2) * 4 := by omega
        omega
      have hq : negRadixQuot b ((b ^ k - 1 : ℕ) : ℤ) ≠ 0 := by
        rw [negRadixQuot_nat (by omega), pred_pow_div hb (by omega)]
        have : 1 < b ^ (k - 1) := Nat.one_lt_pow (by omega) (by omega)
        exact neg_ne_zero.mpr (by exact_mod_cast (by omega : b ^ (k - 1) - 1 ≠ 0))
      have hstep := neg_pred_pow_two_step hb hk2
      have hlen := neg_length_eq_two_add hb hpos hlt hq hstep
      have hpowlen := neg_pow_length hb (k - 2)
      rw [hlen]
      omega

/-- The two-step successor is the square quotient or one more. -/
theorem neg_two_step_form {b n m : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0)
    (hk : n / b ≠ 0)
    (hm : negRadixQuot b (negRadixQuot b (n : ℤ)) = (m : ℤ)) :
    m = n / (b * b) ∨ m = n / (b * b) + 1 := by
  have hneg : negRadixQuot b (n : ℤ) = -((n / b : ℕ) : ℤ) :=
    negRadixQuot_nat (by omega) n
  have hsecond := negRadixQuot_negNat (by omega : 0 < b) (n / b)
  have hdiv : n / b / b = n / (b * b) := Nat.div_div_eq_div_mul n b b
  rw [hneg, hsecond] at hm
  by_cases hmod : (n / b) % b = 0
  · simp [hmod] at hm
    left
    have : m = n / b / b := by exact_mod_cast hm.symm
    omega
  · simp [hmod] at hm
    right
    have : m = n / b / b + 1 := by exact_mod_cast hm.symm
    omega

/-- Powers of the base and their predecessors have short negative expansions. -/
theorem neg_power_or_pred_length {b m : ℕ} (hb : 2 ≤ b)
    (h : (∃ t, m = b ^ t) ∨ (∃ t, m + 1 = b ^ t)) :
    (negRadixDigits b m).length ≤ Nat.log b (m + 1) + 2 := by
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hlen := neg_pow_length hb t
    subst ht
    by_cases ht0 : t = 0
    · subst ht0
      have hlen1 := negRadixDigits_length_one b hb
      simp [pow_zero, hlen1]
    · have hlog : Nat.log b (b ^ t + 1) = t := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · exact Nat.le_succ _
        · have hpow : 1 < b ^ t := Nat.one_lt_pow ht0 (by omega)
          have hsum : b ^ t + 1 < b ^ t + b ^ t := by omega
          have htwo : b ^ t + b ^ t = 2 * b ^ t := by ring
          have hmul : 2 * b ^ t ≤ b * b ^ t := Nat.mul_le_mul_right _ hb
          have hsucc : b * b ^ t = b ^ (t + 1) := by
            rw [pow_succ, Nat.mul_comm]
          omega
      omega
  · have hlen := neg_pred_pow_length hb t
    have hm : m = b ^ t - 1 := by omega
    have hlog : Nat.log b (m + 1) = t := by
      rw [ht, Nat.log_pow (by omega)]
    subst hm
    have hsimp : b ^ t - 1 + 1 = b ^ t := by
      have : 1 ≤ b ^ t := Nat.succ_le_of_lt (pow_pos (by omega) _)
      omega
    rw [hsimp] at hlog
    rw [hsimp, hlog]
    exact hlen.trans (by omega)

/-- A successor whose logarithm fails to drop by two is a power of the base or one less. -/
theorem neg_failing_successor_form {b n m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m)
    (hform : m = n / (b * b) ∨ m = n / (b * b) + 1)
    (hfail : ¬ Nat.log b (m + 1) + 2 ≤ Nat.log b (n + 1)) :
    (∃ t, m = b ^ t) ∨ (∃ t, m + 1 = b ^ t) := by
  let L := Nat.log b (m + 1)
  let N := Nat.log b (n + 1)
  have hgap : N < L + 2 := Nat.lt_of_not_ge hfail
  have hlow : b ^ L ≤ m + 1 := Nat.pow_log_le_self b (by omega)
  have hnhigh : n + 1 < b ^ (N + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 1)
  have hPle : b ^ (N + 1) ≤ b * b * (m + 1) := by
    have hexp : N + 1 ≤ L + 2 := by omega
    have hpow : b ^ (N + 1) ≤ b ^ (L + 2) := Nat.pow_le_pow_right (by omega) hexp
    have hsplit : b ^ (L + 2) = b * b * b ^ L := by
      rw [pow_add, pow_two, Nat.mul_comm]
    have hmul : b * b * b ^ L ≤ b * b * (m + 1) := Nat.mul_le_mul_left _ hlow
    exact hpow.trans (hsplit.trans_le hmul)
  by_cases hN0 : N = 0
  · have hnlt : n + 1 < b := by
      have : n + 1 < b ^ (0 + 1) := by simpa [hN0] using hnhigh
      simpa using this
    have hq : n / (b * b) = 0 := by
      have : n < b * b := by
        have : n + 1 ≤ b := by omega
        have : b ≤ b * b := Nat.le_mul_of_pos_left _ (by omega)
        omega
      exact Nat.div_eq_of_lt this
    have hm1 : m = 1 := by
      rcases hform with h | h
      · omega
      · omega
    exact Or.inl ⟨0, by simp [hm1]⟩
  · have hNpos : 1 ≤ N := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hN0)
    have hdivP : b * b ∣ b ^ (N + 1) := by
      have : b ^ 2 ∣ b ^ (N + 1) := pow_dvd_pow b (by omega)
      simpa [pow_two] using this
    have hquot : b ^ (N + 1) / (b * b) = b ^ (N - 1) := by
      have : b ^ (N + 1) = b ^ (N - 1) * (b * b) := by
        have hexp : N - 1 + 2 = N + 1 := by omega
        calc
          b ^ (N + 1) = b ^ (N - 1 + 2) := by rw [hexp]
          _ = b ^ (N - 1) * b ^ 2 := pow_add _ _ _
          _ = b ^ (N - 1) * (b * b) := by rw [pow_two]
      rw [this, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (by omega))]
    rcases hform with hq | hq
    · have hle : b * b * m ≤ n := by
        rw [hq]
        exact Nat.mul_div_le n (b * b)
      -- `b * b * m ≤ n < n + 1 < P`, so the quotient of `P` is `m + 1`.
      have hmlt : b * b * m < b ^ (N + 1) := by
        have : n < b ^ (N + 1) := Nat.lt_of_succ_lt hnhigh
        omega
      have hdivle : m < b ^ (N + 1) / (b * b) := by
        by_contra hle'
        have hleDiv : b ^ (N + 1) / (b * b) ≤ m := Nat.le_of_not_gt hle'
        have hmul : (b * b) * (b ^ (N + 1) / (b * b)) ≤ (b * b) * m :=
          Nat.mul_le_mul_left _ hleDiv
        have hcancel : (b * b) * (b ^ (N + 1) / (b * b)) = b ^ (N + 1) :=
          Nat.mul_div_cancel' hdivP
        rw [hcancel] at hmul
        omega
      have hdivge : b ^ (N + 1) / (b * b) ≤ m + 1 := by
        have hmul : b ^ (N + 1) ≤ (b * b) * (m + 1) := by
          simpa [Nat.mul_comm] using hPle
        have hcancel : (b * b) * (b ^ (N + 1) / (b * b)) = b ^ (N + 1) :=
          Nat.mul_div_cancel' hdivP
        have : (b * b) * (b ^ (N + 1) / (b * b)) ≤ (b * b) * (m + 1) := by
          rw [hcancel]
          exact hmul
        exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos (by omega) (by omega))
      have heq : b ^ (N + 1) / (b * b) = m + 1 := by omega
      refine Or.inr ⟨N - 1, ?_⟩
      rw [← hquot, heq]
    · have hle : b * b * (m - 1) ≤ n := by
        have : m - 1 = n / (b * b) := by omega
        rw [this]
        exact Nat.mul_div_le n (b * b)
      have hmlt : b * b * (m - 1) < b ^ (N + 1) := by
        have : n < b ^ (N + 1) := Nat.lt_of_succ_lt hnhigh
        omega
      have hdivle : m - 1 < b ^ (N + 1) / (b * b) := by
        by_contra hle'
        have hleDiv : b ^ (N + 1) / (b * b) ≤ m - 1 := Nat.le_of_not_gt hle'
        have hmul : (b * b) * (b ^ (N + 1) / (b * b)) ≤ (b * b) * (m - 1) :=
          Nat.mul_le_mul_left _ hleDiv
        have hcancel : (b * b) * (b ^ (N + 1) / (b * b)) = b ^ (N + 1) :=
          Nat.mul_div_cancel' hdivP
        rw [hcancel] at hmul
        omega
      have hdivge : b ^ (N + 1) / (b * b) ≤ m + 1 := by
        have hmul : b ^ (N + 1) ≤ (b * b) * (m + 1) := by
          simpa [Nat.mul_comm] using hPle
        have hcancel : (b * b) * (b ^ (N + 1) / (b * b)) = b ^ (N + 1) :=
          Nat.mul_div_cancel' hdivP
        have : (b * b) * (b ^ (N + 1) / (b * b)) ≤ (b * b) * (m + 1) := by
          rw [hcancel]
          exact hmul
        exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos (by omega) (by omega))
      have hcases : b ^ (N + 1) / (b * b) = m ∨
          b ^ (N + 1) / (b * b) = m + 1 := by omega
      rcases hcases with heq | heq
      · refine Or.inl ⟨N - 1, ?_⟩
        rw [← hquot, heq]
      · refine Or.inr ⟨N - 1, ?_⟩
        rw [← hquot, heq]

/-- Negative-radix length is logarithmic, with an additive constant depending only on the base. -/
theorem neg_length_le_log_add {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, (negRadixDigits b n).length ≤ Nat.log b (n + 1) + negLenAdd b + 4 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let N0 := b * b * b + b + 8
    by_cases hsmall : n ≤ N0
    · have hlen := negRadixDigits_length_le_linear hb n
      have : 2 * n + b + 2 ≤ negLenAdd b := by
        unfold negLenAdd
        change n ≤ N0 at hsmall
        omega
      exact hlen.trans (this.trans (by omega))
    · have hn0 : n ≠ 0 := by
        change ¬ n ≤ N0 at hsmall
        omega
      have hn2 : 2 ≤ n := by
        change ¬ n ≤ N0 at hsmall
        omega
      by_cases hk : n / b = 0
      · have hzero : negRadixQuot b (n : ℤ) = 0 := by
          rw [negRadixQuot_nat (by omega), hk]
          simp
        have hlen := negRadixDigits_length_one_of_quot_zero hn0 hzero
        rw [hlen]
        have : 1 ≤ negLenAdd b := by
          unfold negLenAdd
          omega
        omega
      · obtain ⟨m, hm, hstep⟩ := negRadix_two_step_lt hb hn2
        rcases hstep with hz | hs
        · have hlen := negRadixDigits_length_one_of_quot_zero hn0 hz
          rw [hlen]
          have : 1 ≤ negLenAdd b := by
            unfold negLenAdd
            omega
          omega
        · have hq : negRadixQuot b (n : ℤ) ≠ 0 := by
            rw [negRadixQuot_nat (by omega)]
            exact neg_ne_zero.mpr (by exact_mod_cast hk)
          have hlen := neg_length_eq_two_add hb hn0 hm hq hs
          have ihm := ih m hm
          have hmle : m ≤ n / (b * b) + 1 := by
            have hbound := negRadix_two_step_bound hb hn2 (Or.inr hs)
            rcases hbound with hle | hzq
            · exact hle
            · exact (hq hzq).elim
          have hlog : Nat.log b (m + 1) + 2 ≤ Nat.log b (n + 1) + 1 := by
            have hm1 : m + 1 ≤ n / (b * b) + 2 := Nat.add_le_add_right hmle 1
            have hmul : b ^ 2 * (m + 1) ≤ n + 2 * (b * b) := by
              have h1 : b * b * (m + 1) ≤ b * b * (n / (b * b) + 2) :=
                Nat.mul_le_mul_left _ hm1
              have h2 : b * b * (n / (b * b)) ≤ n := Nat.mul_div_le n (b * b)
              have h3 : b * b * (n / (b * b) + 2) =
                  b * b * (n / (b * b)) + 2 * (b * b) := by ring
              have h4 : b * b * (m + 1) ≤ n + 2 * (b * b) := by
                rw [h3] at h1
                exact h1.trans (Nat.add_le_add_right h2 _)
              simpa [pow_two] using h4
            have hlogmul : Nat.log b (b ^ 2 * (m + 1)) = Nat.log b (m + 1) + 2 := by
              have h1 : Nat.log b ((m + 1) * b) = Nat.log b (m + 1) + 1 :=
                Nat.log_mul_base (by omega) (by omega)
              have hcomm : b * (m + 1) = (m + 1) * b := Nat.mul_comm _ _
              have h2 : b ^ 2 * (m + 1) = (b * (m + 1)) * b := by ring
              rw [h2, Nat.log_mul_base (by omega) (Nat.mul_ne_zero (by omega) (by omega)), hcomm, h1]
            have hmono : Nat.log b (b ^ 2 * (m + 1)) ≤ Nat.log b (n + 2 * (b * b)) :=
              Nat.log_mono_right hmul
            have hshift : Nat.log b (n + 2 * (b * b)) ≤ Nat.log b (n + 1) + 1 := by
              have hnbig : N0 < n := Nat.lt_of_not_ge hsmall
              have hle : n + 2 * (b * b) ≤ b * (n + 1) := by
                have hbb : 2 * (b * b) ≤ n := by
                  have hn' : b * b * b + b + 8 < n := hnbig
                  have h2b : 2 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
                  have hbb' : b * (b * b) = b * b * b := by ring
                  have : 2 * (b * b) ≤ b * b * b := hbb'.symm ▸ h2b
                  omega
                have hsum : n + 2 * (b * b) ≤ n + n := Nat.add_le_add_left hbb n
                have htwo : n + n = 2 * n := by ring
                have hbmul : 2 * n ≤ b * n := Nat.mul_le_mul_right n hb
                have hbnext : b * n ≤ b * (n + 1) := Nat.mul_le_mul_left b (Nat.le_succ n)
                calc
                  n + 2 * (b * b) ≤ n + n := hsum
                  _ = 2 * n := htwo
                  _ ≤ b * n := hbmul
                  _ ≤ b * (n + 1) := hbnext
              have hlogle : Nat.log b (n + 2 * (b * b)) ≤ Nat.log b (b * (n + 1)) :=
                Nat.log_mono_right hle
              have hbase : Nat.log b (b * (n + 1)) = Nat.log b (n + 1) + 1 := by
                rw [Nat.mul_comm]
                exact Nat.log_mul_base (by omega) (by omega)
              exact hlogle.trans_eq hbase
            rw [← hlogmul]
            exact hmono.trans hshift
          rw [hlen]
          by_cases hdrop : Nat.log b (m + 1) + 2 ≤ Nat.log b (n + 1)
          · have hstepLen : 2 + (negRadixDigits b m).length ≤
                2 + (Nat.log b (m + 1) + negLenAdd b + 4) :=
              Nat.add_le_add_left ihm 2
            omega
          · have hform := neg_two_step_form hb hn0 hk hs
            have hmpos : 1 ≤ m := by
              have := neg_two_step_pos hb hk hs
              omega
            have hshape := neg_failing_successor_form (n := n) hb hmpos hform hdrop
            have hshort := neg_power_or_pred_length hb hshape
            have hmono : Nat.log b (m + 1) ≤ Nat.log b (n + 1) :=
              Nat.log_mono_right (by omega)
            omega

/-- The place value of a negative-radix expansion is linear in the represented number. -/
theorem neg_pow_length_le {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    b ^ (negRadixDigits b n).length ≤ negPlaceConst b * n := by
  have hlen := neg_length_le_log_add hb n
  have hpow : b ^ (negRadixDigits b n).length ≤
      b ^ (Nat.log b (n + 1) + negLenAdd b + 4) :=
    Nat.pow_le_pow_right (by omega) hlen
  have hsplit : b ^ (Nat.log b (n + 1) + negLenAdd b + 4) =
      b ^ Nat.log b (n + 1) * b ^ (negLenAdd b + 4) := by
    rw [Nat.add_assoc, pow_add]
  have hlog : b ^ Nat.log b (n + 1) ≤ n + 1 :=
    Nat.pow_log_le_self b (by omega)
  have hbound : b ^ (negRadixDigits b n).length ≤ (n + 1) * b ^ (negLenAdd b + 4) := by
    rw [hsplit] at hpow
    exact hpow.trans (Nat.mul_le_mul_right _ hlog)
  have hnadd : n + 1 ≤ 2 * n := by omega
  have hmul : (n + 1) * b ^ (negLenAdd b + 4) ≤ 2 * n * b ^ (negLenAdd b + 4) :=
    Nat.mul_le_mul_right _ hnadd
  have heq : 2 * n * b ^ (negLenAdd b + 4) = (2 * b ^ (negLenAdd b + 4)) * n := by ring
  have hconst : 2 * b ^ (negLenAdd b + 4) ≤ negPlaceConst b := by
    have hpow : b ^ (negLenAdd b + 4) = b ^ negLenAdd b * b ^ 4 := by
      rw [pow_add]
    rw [hpow]
    unfold negPlaceConst
    have : 2 * (b ^ negLenAdd b * b ^ 4) = 2 * b ^ 4 * b ^ negLenAdd b := by ring
    omega
  have hchain := hbound.trans (hmul.trans_eq heq)
  exact hchain.trans (Nat.mul_le_mul_right _ hconst)

end RadixFactorion
