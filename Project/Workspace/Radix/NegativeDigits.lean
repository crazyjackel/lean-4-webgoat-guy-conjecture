import Project.Workspace.Radix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Digits in a negative radix

In radix `-b`, an integer has a digit expansion with digits `0, …, b - 1`.
The next value is the integer quotient determined by the nonnegative remainder
modulo `b`.
-/

namespace RadixFactorion

/-- Nonnegative digit of `m` in radix of absolute value `b`. -/
def negRadixDigit (b : ℕ) (m : ℤ) : ℕ :=
  (m % (b : ℤ)).toNat

/-- Next value after removing the least significant negative-radix digit. -/
def negRadixQuot (b : ℕ) (m : ℤ) : ℤ :=
  (m % (b : ℤ) - m) / (b : ℤ)

theorem negRadixDigit_lt {b : ℕ} (hb : 0 < b) (m : ℤ) :
    negRadixDigit b m < b := by
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  have hnonneg : 0 ≤ m % (b : ℤ) := Int.emod_nonneg m (ne_of_gt hbz)
  have hlt : m % (b : ℤ) < b := Int.emod_lt_of_pos m hbz
  have hcast : ((m % (b : ℤ)).toNat : ℤ) = m % (b : ℤ) :=
    Int.toNat_of_nonneg hnonneg
  have : ((m % (b : ℤ)).toNat : ℤ) < b := by
    rwa [hcast]
  exact_mod_cast this

theorem negRadix_step {b : ℕ} (hb : 0 < b) (m : ℤ) :
    m = (negRadixDigit b m : ℤ) + (-(b : ℤ)) * negRadixQuot b m := by
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hnonneg : 0 ≤ m % (b : ℤ) := Int.emod_nonneg m hbz
  have hdigit : (negRadixDigit b m : ℤ) = m % (b : ℤ) :=
    Int.toNat_of_nonneg hnonneg
  have hdiv : (b : ℤ) ∣ (m % (b : ℤ) - m) := by
    refine ⟨-(m / (b : ℤ)), ?_⟩
    have := Int.mul_ediv_add_emod m (b : ℤ)
    linarith
  have hmul : (b : ℤ) * negRadixQuot b m = m % (b : ℤ) - m := by
    exact Int.mul_ediv_cancel' hdiv
  rw [hdigit]
  linarith

/-- Negative-radix digits, least significant first, with bounded fuel. -/
def negRadixDigitsFuel (b : ℕ) : ℕ → ℤ → List ℕ
  | 0, _ => []
  | _fuel + 1, 0 => []
  | fuel + 1, m =>
    negRadixDigit b m :: negRadixDigitsFuel b fuel (negRadixQuot b m)

/-- Digits of a natural number in radix `-b`, least significant first. -/
def negRadixDigits (b n : ℕ) : List ℕ :=
  negRadixDigitsFuel b (2 * n + b + 2) n

theorem negRadixDigits_zero (b : ℕ) : negRadixDigits b 0 = [] := by
  simp [negRadixDigits, negRadixDigitsFuel]

/-- The negative-radix expansion reaches zero within the given fuel. -/
def expansionTerminates (b : ℕ) : ℕ → ℤ → Prop
  | 0, m => m = 0
  | fuel + 1, m => m = 0 ∨ expansionTerminates b fuel (negRadixQuot b m)

/-- A terminating negative-radix expansion evaluates to the original integer. -/
theorem eval_of_terminates {b : ℕ} (hb : 0 < b) :
    ∀ fuel : ℕ, ∀ m : ℤ, expansionTerminates b fuel m →
      signedOfDigits (-(b : ℤ)) (negRadixDigitsFuel b fuel m) = m
  | 0, m, hm => by
    simp [expansionTerminates] at hm
    simp [hm, negRadixDigitsFuel, signedOfDigits]
  | fuel + 1, m, hm => by
    by_cases h0 : m = 0
    · simp [h0, negRadixDigitsFuel, signedOfDigits]
    · have hq : expansionTerminates b fuel (negRadixQuot b m) := by
        simp [expansionTerminates, h0] at hm
        exact hm
      have ih := eval_of_terminates hb fuel (negRadixQuot b m) hq
      simp [negRadixDigitsFuel, signedOfDigits, ih]
      have hstep := negRadix_step hb m
      linarith

theorem expansionTerminates_zero (b fuel : ℕ) :
    expansionTerminates b (fuel + 1) 0 := by
  simp [expansionTerminates]

theorem negRadixDigitsFuel_lt {b : ℕ} (hb : 0 < b) :
    ∀ fuel : ℕ, ∀ m : ℤ, ∀ d ∈ negRadixDigitsFuel b fuel m, d < b
  | 0, _, d, hd => by
    simp [negRadixDigitsFuel] at hd
  | fuel + 1, m, d, hd => by
    by_cases h0 : m = 0
    · simp [negRadixDigitsFuel, h0] at hd
    · simp [negRadixDigitsFuel, h0] at hd
      rcases hd with rfl | hd
      · exact negRadixDigit_lt hb m
      · exact negRadixDigitsFuel_lt hb fuel (negRadixQuot b m) d hd

/-- Bound `F` from the paper, used for negative radices when the digit count
of `M` is greater than `1`. -/
def negativeBlockBound (b d : ℕ) : ℕ :=
  if d ≤ 1 then Nat.factorial (b - 1)
  else Nat.factorial ((b ^ d - 1) / (b + 1))

theorem negativeBlockBound_pos (b d : ℕ) : 0 < negativeBlockBound b d := by
  unfold negativeBlockBound
  split_ifs <;> exact Nat.factorial_pos _

/-- Maximum factorial weight of one digit in radix of absolute value `b`. -/
def digitWeightBound (b : ℕ) : ℕ :=
  Nat.factorial (b - 1)

theorem digitWeightBound_pos {b : ℕ} (_hb : 2 ≤ b) : 0 < digitWeightBound b :=
  Nat.factorial_pos _

/-- A block of length at most `w` in a positive radix `b` has value at most
`b ^ w - 1`. -/
def positiveBlockValueBound (b w : ℕ) : ℕ :=
  b ^ w - 1

theorem signedOfDigits_neg (b : ℕ) (d : ℕ) (ds : List ℕ) :
    signedOfDigits (-(b : ℤ)) (d :: ds) =
      (d : ℤ) - (b : ℤ) * signedOfDigits (-(b : ℤ)) ds := by
  simp [signedOfDigits]
  ring

/-- Appending zero digits does not change a signed evaluation. -/
theorem signedOfDigits_append_replicate_zero (s : ℤ) (ds : List ℕ) (k : ℕ) :
    signedOfDigits s (ds ++ List.replicate k 0) = signedOfDigits s ds := by
  rw [signedOfDigits_append]
  have hz : signedOfDigits s (List.replicate k 0) = 0 := by
    induction k with
    | zero => simp [signedOfDigits]
    | succ k ih =>
      simp [List.replicate_succ, signedOfDigits, ih]
  simp [hz]

/-- The negative-radix quotient of a natural number is the negated positive quotient. -/
theorem negRadixQuot_nat {b : ℕ} (hb : 0 < b) (n : ℕ) :
    negRadixQuot b (n : ℤ) = -((n / b : ℕ) : ℤ) := by
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hmod : (n : ℤ) % (b : ℤ) = ((n % b : ℕ) : ℤ) :=
    (Int.natCast_emod n b).symm
  have hrec : (b : ℤ) * ((n / b : ℕ) : ℤ) + ((n % b : ℕ) : ℤ) = n := by
    have := Nat.div_add_mod n b
    have hmul : b * (n / b) + n % b = n := by
      simpa [Nat.mul_comm] using this
    exact_mod_cast hmul
  unfold negRadixQuot
  rw [hmod]
  have hnum : ((n % b : ℕ) : ℤ) - n = -((b : ℤ) * ((n / b : ℕ) : ℤ)) := by
    linarith
  rw [hnum, Int.neg_ediv_of_dvd (dvd_mul_right (b : ℤ) ((n / b : ℕ) : ℤ)),
    Int.mul_ediv_cancel_left _ hbz]

/-- The negative-radix quotient of a negated natural number is nonnegative. -/
theorem negRadixQuot_negNat {b : ℕ} (hb : 0 < b) (k : ℕ) :
    negRadixQuot b (-(k : ℤ)) =
      if k % b = 0 then ((k / b : ℕ) : ℤ) else ((k / b + 1 : ℕ) : ℤ) := by
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hbpos : (0 : ℤ) < b := by exact_mod_cast hb
  unfold negRadixQuot
  by_cases hk : k % b = 0
  · have hdiv : (b : ℤ) ∣ (k : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hk)
    have hmod : (-(k : ℤ)) % (b : ℤ) = 0 := by
      rw [Int.neg_emod]
      simp [hdiv]
    have hquot : (k : ℤ) / (b : ℤ) = ((k / b : ℕ) : ℤ) := (Int.natCast_ediv k b).symm
    simp only [hk, ↓reduceIte, hmod]
    have hneg : (0 - -(k : ℤ)) / (b : ℤ) = (k : ℤ) / (b : ℤ) := by
      simp
    rw [hneg, hquot]
  · have hnd : ¬ (b : ℤ) ∣ (k : ℤ) := by
      intro hd
      exact hk (Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hd))
    have hmodNat : (-(k : ℤ)) % (b : ℤ) = ((b - k % b : ℕ) : ℤ) := by
      rw [Int.neg_emod]
      simp [hnd]
      have hcast : (k : ℤ) % (b : ℤ) = ((k % b : ℕ) : ℤ) := (Int.natCast_emod k b).symm
      rw [hcast]
      have hlt : k % b < b := Nat.mod_lt k hb
      omega
    simp only [hk, ↓reduceIte, hmodNat]
    have hsum : ((b - k % b : ℕ) : ℤ) + (k : ℤ) =
        (b : ℤ) * ((k / b + 1 : ℕ) : ℤ) := by
      have hlt : k % b < b := Nat.mod_lt k hb
      have hle : k % b ≤ k := Nat.mod_le _ _
      have hdivk : k - k % b = b * (k / b) := by
        have := Nat.div_add_mod k b
        omega
      have hcast : ((b - k % b : ℕ) : ℤ) = (b : ℤ) - ((k % b : ℕ) : ℤ) := by omega
      have hcast2 : ((k - k % b : ℕ) : ℤ) = (k : ℤ) - ((k % b : ℕ) : ℤ) := by omega
      rw [hcast]
      have : (b : ℤ) - ((k % b : ℕ) : ℤ) + k = (b : ℤ) + ((k - k % b : ℕ) : ℤ) := by
        rw [hcast2]
        ring
      rw [this, hdivk]
      push_cast
      ring
    have hsub : ((b - k % b : ℕ) : ℤ) - (-(k : ℤ)) = ((b - k % b : ℕ) : ℤ) + k := by
      ring
    rw [hsub, hsum, Int.mul_ediv_cancel_left _ hbz]

/-- One negative-radix step from a positive natural number lands on a nonpositive value. -/
theorem negRadixQuot_nat_nonpos {b : ℕ} (hb : 0 < b) (n : ℕ) :
    negRadixQuot b (n : ℤ) ≤ 0 := by
  rw [negRadixQuot_nat hb]
  exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- The value reached after two negative-radix steps from `n` is smaller than `n`. -/
theorem negRadix_two_step_lt {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    ∃ m : ℕ, m < n ∧
      (negRadixQuot b (n : ℤ) = 0 ∨
        negRadixQuot b (negRadixQuot b (n : ℤ)) = (m : ℤ)) := by
  have hb0 : 0 < b := by omega
  have hq := negRadixQuot_nat hb0 n
  by_cases hz : n / b = 0
  · refine ⟨0, by omega, Or.inl ?_⟩
    rw [hq, hz]
    simp
  · let k := n / b
    have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hz)
    have hneg : negRadixQuot b (n : ℤ) = -(k : ℤ) := hq
    have hsecond := negRadixQuot_negNat hb0 k
    by_cases hk : k % b = 0
    · refine ⟨k / b, ?_, Or.inr ?_⟩
      · have : k / b ≤ k := Nat.div_le_self _ _
        have hklt : k < n := Nat.div_lt_self (by omega) (by omega)
        omega
      · rw [hneg, hsecond, hk]
        simp
    · refine ⟨k / b + 1, ?_, Or.inr ?_⟩
      · have hklt : k < n := Nat.div_lt_self (by omega) (by omega)
        have hkb : k / b + 1 ≤ k := by
          have hmod : 1 ≤ k % b := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
          have hdiv : k / b < k := Nat.div_lt_self (by omega) (by omega)
          -- k / b + 1 ≤ k when k ≥ 1 and the quotient drops.
          have : k / b + 1 ≤ k := by
            by_cases hk1' : k = 1
            · subst k
              have : (1 : ℕ) / b = 0 := Nat.div_eq_of_lt (by omega)
              omega
            · have : 2 ≤ k := by omega
              have hhalf : k / b ≤ k / 2 := Nat.div_le_div_left (by omega) (by omega)
              omega
          exact this
        omega
      · rw [hneg, hsecond, if_neg hk]

/-- Extra fuel preserves termination, because the expansion stays at zero. -/
theorem expansionTerminates_mono {b fuel : ℕ} {m : ℤ}
    (h : expansionTerminates b fuel m) :
    expansionTerminates b (fuel + 1) m := by
  induction fuel generalizing m with
  | zero =>
    simp [expansionTerminates] at h
    simp [expansionTerminates, h]
  | succ fuel ih =>
    simp [expansionTerminates] at h ⊢
    rcases h with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (ih h0)

theorem expansionTerminates_add {b fuel extra : ℕ} {m : ℤ}
    (h : expansionTerminates b fuel m) :
    expansionTerminates b (fuel + extra) m := by
  induction extra with
  | zero =>
    rw [Nat.add_zero]
    exact h
  | succ extra ih =>
    rw [Nat.add_succ]
    exact expansionTerminates_mono ih

/-- Termination after enough fuel, proved by strong induction on the value. -/
theorem expansionTerminates_nat {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, expansionTerminates b (2 * n + 2) (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0
      change (0 : ℤ) = 0 ∨ expansionTerminates b 1 (negRadixQuot b 0)
      exact Or.inl rfl
    · by_cases h1 : n = 1
      · subst h1
        have hq : negRadixQuot b ((1 : ℕ) : ℤ) = 0 := by
          rw [negRadixQuot_nat (by omega)]
          have : 1 / b = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        change expansionTerminates b 4 ((1 : ℕ) : ℤ)
        refine Or.inr ?_
        refine Or.inl ?_
        exact hq
      · have hn : 2 ≤ n := by omega
        obtain ⟨m, hm, hstep⟩ := negRadix_two_step_lt hb hn
        have ihm := ih m hm
        simp [expansionTerminates]
        rcases hstep with hz | hs
        · exact Or.inr (Or.inl hz)
        · refine Or.inr (Or.inr ?_)
          rw [hs]
          have hle : m + 1 ≤ n := Nat.succ_le_of_lt hm
          have hfuel : 2 * m + 2 ≤ 2 * n := by omega
          have hadd : expansionTerminates b ((2 * m + 2) + (2 * n - (2 * m + 2))) (m : ℤ) :=
            expansionTerminates_add ihm
          have heq : (2 * m + 2) + (2 * n - (2 * m + 2)) = 2 * n :=
            Nat.add_sub_of_le hfuel
          simpa [heq] using hadd

/-- The fuel used by `negRadixDigits` is large enough for termination. -/
theorem expansionTerminates_digits {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    expansionTerminates b (2 * n + b + 2) (n : ℤ) := by
  have h := expansionTerminates_nat hb n
  have hle : 2 * n + 2 ≤ 2 * n + b + 2 := by omega
  have hadd := expansionTerminates_add (extra := (2 * n + b + 2) - (2 * n + 2)) h
  have heq : (2 * n + 2) + ((2 * n + b + 2) - (2 * n + 2)) = 2 * n + b + 2 :=
    Nat.add_sub_of_le hle
  rw [heq] at hadd
  exact hadd

/-- Negative-radix digits of a natural number evaluate to that number. -/
theorem signedOfDigits_negRadixDigits {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    signedOfDigits (-(b : ℤ)) (negRadixDigits b n) = n := by
  simpa [negRadixDigits] using
    eval_of_terminates (by omega) (2 * n + b + 2) (n : ℤ) (expansionTerminates_digits hb n)

/-- A terminating expansion has length bounded by the fuel. -/
theorem negRadixDigitsFuel_length_le_fuel (b fuel : ℕ) (m : ℤ) :
    (negRadixDigitsFuel b fuel m).length ≤ fuel := by
  induction fuel generalizing m with
  | zero => simp [negRadixDigitsFuel]
  | succ fuel ih =>
    by_cases h0 : m = 0
    · simp [negRadixDigitsFuel, h0]
    · simp [negRadixDigitsFuel, h0]
      exact ih _

/-- The negative-radix length of `n` is at most the fuel used to compute it. -/
theorem negRadixDigits_length_le_linear {b : ℕ} (_hb : 2 ≤ b) (n : ℕ) :
    (negRadixDigits b n).length ≤ 2 * n + b + 2 :=
  negRadixDigitsFuel_length_le_fuel b (2 * n + b + 2) n

theorem negRadixDigitsFuel_zero (b fuel : ℕ) :
    negRadixDigitsFuel b (fuel + 1) 0 = [] := by
  simp [negRadixDigitsFuel]

theorem negRadixDigitsFuel_zero_fuel (b : ℕ) :
    negRadixDigitsFuel b 0 0 = [] :=
  rfl

theorem negRadixDigitsFuel_cons {b fuel : ℕ} {m : ℤ} (hm : m ≠ 0) :
    negRadixDigitsFuel b (fuel + 1) m =
      negRadixDigit b m :: negRadixDigitsFuel b fuel (negRadixQuot b m) := by
  simp [negRadixDigitsFuel, hm]

/-- Extra fuel does not change a terminated expansion. -/
theorem negRadixDigitsFuel_stable (b : ℕ) :
    ∀ fuel extra (m : ℤ),
      expansionTerminates b fuel m →
        negRadixDigitsFuel b (fuel + extra) m = negRadixDigitsFuel b fuel m := by
  intro fuel
  induction fuel with
  | zero =>
    intro extra m h
    have hm : m = 0 := h
    subst hm
    cases extra with
    | zero => rfl
    | succ extra =>
      change negRadixDigitsFuel b (extra + 1) 0 = []
      exact negRadixDigitsFuel_zero b extra
  | succ fuel ih =>
    intro extra m h
    by_cases hm : m = 0
    · subst hm
      rw [negRadixDigitsFuel_zero]
      have : fuel + 1 + extra = (fuel + extra) + 1 := by omega
      rw [this, negRadixDigitsFuel_zero]
    · have htail : expansionTerminates b fuel (negRadixQuot b m) := by
        simp [expansionTerminates, hm] at h
        exact h
      rw [negRadixDigitsFuel_cons hm]
      have hsucc : fuel + 1 + extra = fuel + extra + 1 := by omega
      rw [hsucc, negRadixDigitsFuel_cons hm, ih extra _ htail]

/-- A terminated expansion has the same digits for every larger fuel. -/
theorem negRadixDigitsFuel_eq_of_le {b fuel fuel' : ℕ} {m : ℤ}
    (hle : fuel ≤ fuel') (h : expansionTerminates b fuel m) :
    negRadixDigitsFuel b fuel' m = negRadixDigitsFuel b fuel m := by
  have := negRadixDigitsFuel_stable b fuel (fuel' - fuel) m h
  have heq : fuel + (fuel' - fuel) = fuel' := Nat.add_sub_of_le hle
  simpa [heq] using this

/-- Length of a positive natural expansion starts with one digit. -/
theorem negRadixDigits_length_succ {b n : ℕ} (hn : n ≠ 0) :
    (negRadixDigits b n).length =
      1 + (negRadixDigitsFuel b (2 * n + b + 1) (negRadixQuot b (n : ℤ))).length := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  have hfuel : 2 * n + b + 2 = (2 * n + b + 1) + 1 := by omega
  simp [negRadixDigits, hfuel, negRadixDigitsFuel_cons hn0]
  omega

/-- The two-step successor is at most `n / (b * b) + 1`. -/
theorem negRadix_two_step_bound {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 2 ≤ n)
    {m : ℕ}
    (hstep : negRadixQuot b (n : ℤ) = 0 ∨
      negRadixQuot b (negRadixQuot b (n : ℤ)) = (m : ℤ)) :
    m ≤ n / (b * b) + 1 ∨ negRadixQuot b (n : ℤ) = 0 := by
  have hb0 : 0 < b := by omega
  have hq := negRadixQuot_nat hb0 n
  by_cases hz : n / b = 0
  · exact Or.inr (by rw [hq, hz]; simp)
  · have hneg : negRadixQuot b (n : ℤ) = -((n / b : ℕ) : ℤ) := hq
    have hsecond := negRadixQuot_negNat hb0 (n / b)
    have hdiv : n / b / b = n / (b * b) := Nat.div_div_eq_div_mul n b b
    rcases hstep with hzq | hs
    · exact Or.inr hzq
    · rw [hneg, hsecond] at hs
      by_cases hk : (n / b) % b = 0
      · simp [hk] at hs
        have : m = n / b / b := by exact_mod_cast hs.symm
        omega
      · simp [hk] at hs
        have : m = n / b / b + 1 := by exact_mod_cast hs.symm
        omega

/-- Logarithmic length bound for negative-radix digits. -/
theorem negRadixDigits_length_le_log {b : ℕ} (hb : 2 ≤ b) :
    ∀ n : ℕ, (negRadixDigits b n).length ≤ 2 * Nat.log b (n + 1) + 10 * b + 8 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 4 * b + 2
    · have hlin := negRadixDigits_length_le_linear hb n
      have : 2 * n + b + 2 ≤ 10 * b + 8 := by omega
      exact hlin.trans (this.trans (Nat.le_add_left _ _))
    · have hn0 : n ≠ 0 := by omega
      have hn2 : 2 ≤ n := by omega
      obtain ⟨m, hm, hstep⟩ := negRadix_two_step_lt hb hn2
      have hbound := negRadix_two_step_bound hb hn2 hstep
      have hq := negRadixQuot_nat (by omega : 0 < b) n
      have hlenm := ih m hm
      have hlen : (negRadixDigits b n).length ≤ 2 + (negRadixDigits b m).length := by
        rcases hstep with hz | hs
        · have hlen1 := negRadixDigits_length_succ (b := b) hn0
          rw [hz] at hlen1
          have htail : negRadixDigitsFuel b (2 * n + b + 1) 0 = [] := by
            have : 2 * n + b + 1 = (2 * n + b) + 1 := by omega
            rw [this, negRadixDigitsFuel_zero]
          rw [htail] at hlen1
          simp at hlen1
          omega
        · by_cases hk : n / b = 0
          · have hzero : negRadixQuot b (n : ℤ) = 0 := by
              rw [hq, hk]
              simp
            have hlen1 := negRadixDigits_length_succ (b := b) hn0
            rw [hzero] at hlen1
            have htail : negRadixDigitsFuel b (2 * n + b + 1) 0 = [] := by
              have : 2 * n + b + 1 = (2 * n + b) + 1 := by omega
              rw [this, negRadixDigitsFuel_zero]
            rw [htail] at hlen1
            simp at hlen1
            omega
          have hneg : negRadixQuot b (n : ℤ) = -((n / b : ℕ) : ℤ) := hq
          have hneg0 : negRadixQuot b (n : ℤ) ≠ 0 := by
            rw [hneg]
            exact neg_ne_zero.mpr (by exact_mod_cast hk)
          have hlen1 := negRadixDigits_length_succ (b := b) hn0
          have hfuelpos : 2 * n + b + 1 = (2 * n + b) + 1 := by omega
          have htail :
              (negRadixDigitsFuel b (2 * n + b + 1) (negRadixQuot b (n : ℤ))).length =
                1 + (negRadixDigitsFuel b (2 * n + b)
                  (negRadixQuot b (negRadixQuot b (n : ℤ)))).length := by
            rw [hfuelpos, negRadixDigitsFuel_cons hneg0]
            simp
            omega
          have hmterm := expansionTerminates_nat hb m
          have hfuelm : 2 * m + 2 ≤ 2 * n + b := by
            have : m + 1 ≤ n := Nat.succ_le_of_lt hm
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
          rw [hlen1, htail, hs, hsame, hdigits]
          omega
      by_cases hzq : negRadixQuot b (n : ℤ) = 0
      · have hlen1 := negRadixDigits_length_succ (b := b) hn0
        rw [hzq] at hlen1
        have htail : negRadixDigitsFuel b (2 * n + b + 1) 0 = [] := by
          have : 2 * n + b + 1 = (2 * n + b) + 1 := by omega
          rw [this, negRadixDigitsFuel_zero]
        rw [htail] at hlen1
        simp at hlen1
        have : 1 ≤ 2 * Nat.log b (n + 1) + 10 * b + 8 := by omega
        omega
      · have hmle : m ≤ n / (b * b) + 1 := by
          rcases hbound with hle | hz
          · exact hle
          · exact (hzq hz).elim
        have hfit : m + 1 ≤ (n + 1) / b := by
          have hqle : n / (b * b) + 2 ≤ (n + 1) / b := by
            let q := n / (b * b)
            have hmul : q * b ≤ n / b := by
              have : q * (b * b) ≤ n := Nat.div_mul_le_self n (b * b)
              have : q * b * b ≤ n := by
                simpa [Nat.mul_assoc] using this
              exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr this
            have hdivle : n / b ≤ (n + 1) / b := Nat.div_le_div_right (by omega)
            by_cases hqsmall : q ≤ 1
            · have hbig : 3 ≤ (n + 1) / b := by
                have : 3 * b ≤ n + 1 := by omega
                exact (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr this
              have : q + 2 ≤ 3 := by omega
              exact this.trans hbig
            · have hq2 : 2 ≤ q := by omega
              have hqmul : q + 2 ≤ q * b := by
                have : q * 2 ≤ q * b := Nat.mul_le_mul_left q hb
                omega
              exact hqmul.trans (hmul.trans hdivle)
          omega
        have hdrop : Nat.log b (m + 1) + 1 ≤ Nat.log b (n + 1) := by
          have hlogm : Nat.log b (m + 1) ≤ Nat.log b ((n + 1) / b) :=
            Nat.log_mono_right hfit
          have hlogdiv : Nat.log b ((n + 1) / b) = Nat.log b (n + 1) - 1 :=
            Nat.log_div_base b (n + 1)
          have hposlog : 1 ≤ Nat.log b (n + 1) :=
            Nat.succ_le_of_lt (Nat.log_pos (by omega) (by
              have : b ≤ n + 1 := by omega
              exact this))
          omega
        have : 2 + (negRadixDigits b m).length ≤
            2 * Nat.log b (n + 1) + 10 * b + 8 := by
          have := hlenm
          omega
        exact hlen.trans this

end RadixFactorion
