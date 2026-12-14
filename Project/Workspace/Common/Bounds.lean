import Project.Workspace.Common.Digits

/-!
# Digit bounds

Block-count bounds and the linear-versus-power digit bounds.
-/

namespace A182478

theorem length_le_flatten_length {bs : List (List ℕ)}
    (h : ∀ b ∈ bs, b ≠ []) : bs.length ≤ bs.flatten.length := by
  induction bs with
  | nil => simp
  | cons b rest ih =>
    have hb : b ≠ [] := h b (by simp)
    have hrest : ∀ c ∈ rest, c ≠ [] := fun c hc => h c (by simp [hc])
    have ih' := ih hrest
    have hbpos : 1 ≤ b.length := List.length_pos_iff.mpr hb
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    calc
      rest.length + 1 = 1 + rest.length := Nat.add_comm _ _
      _ ≤ b.length + rest.flatten.length := Nat.add_le_add hbpos ih'

/-- A truncation has at most as many blocks as `n` has decimal digits. -/
theorem blocks_length_le_digits {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) : bs.length ≤ digitLength n := by
  have hne : ∀ b ∈ bs, b ≠ [] := fun b hb => (hT.2.1 b hb).1
  have hlen := length_le_flatten_length hne
  simpa [digitLength, hT.2.2] using hlen

theorem ten_pow_ge_succ (n : ℕ) : n + 1 ≤ 10 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : n + 2 ≤ 2 * (n + 1) := by omega
    have hmul : 2 * (n + 1) ≤ 2 * 10 ^ n := Nat.mul_le_mul_left 2 ih
    have h10 : 2 * 10 ^ n ≤ 10 * 10 ^ n := Nat.mul_le_mul_right _ (by decide)
    have hle : n + 2 ≤ 10 * 10 ^ n := le_trans h2 (le_trans hmul h10)
    change n + 2 ≤ 10 ^ (n + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact hle

theorem base_linear_lt {C : ℕ} (hC : 2 ≤ C) :
    (C + 2) * C < 10 ^ (C + 1) := by
  have hC2 : C + 2 ≤ 2 * C := by omega
  have hmul : (C + 2) * C ≤ (2 * C) * C := Nat.mul_le_mul_right C hC2
  have hsq : (2 * C) * C = 2 * (C * C) := by rw [Nat.mul_assoc]
  have hltC : C < 2 ^ C := lt_two_pow C
  have hsqlt : C * C < 2 ^ C * 2 ^ C :=
    Nat.mul_lt_mul_of_lt_of_le hltC (Nat.le_of_lt hltC) (Nat.two_pow_pos C)
  have h2 : 2 * (C * C) < 2 * (2 ^ C * 2 ^ C) :=
    Nat.mul_lt_mul_of_pos_left hsqlt (by decide)
  have h4 : 2 ^ C * 2 ^ C = 4 ^ C := by rw [← Nat.mul_pow]
  have h4le : 4 ^ C ≤ 10 ^ C := Nat.pow_le_pow_left (by decide) C
  have hchain : (C + 2) * C < 2 * (2 ^ C * 2 ^ C) :=
    lt_of_le_of_lt (by simpa [hsq] using hmul) h2
  have hbound : 2 * (2 ^ C * 2 ^ C) ≤ 2 * 10 ^ C := by
    rw [h4]
    exact Nat.mul_le_mul_left 2 h4le
  have hstrict : 2 * 10 ^ C < 10 * 10 ^ C :=
    Nat.mul_lt_mul_of_pos_right (by decide : 2 < 10) (Nat.pow_pos (by decide))
  have hpow : 10 * 10 ^ C = 10 ^ (C + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  exact lt_of_lt_of_le (lt_of_lt_of_le hchain hbound) (le_of_lt (hpow ▸ hstrict))

theorem linear_lt_ten_pow_succ {C D : ℕ}
    (hD : 1 ≤ D)
    (h : D * C < 10 ^ (D - 1))
    (hC : C ≤ 9 * 10 ^ (D - 1)) :
    (D + 1) * C < 10 ^ D := by
  have hstep : (D + 1) * C = D * C + C := Nat.succ_mul D C
  have hpred : D * C ≤ 10 ^ (D - 1) - 1 := Nat.le_sub_one_of_lt h
  have hsum : D * C + C ≤ 10 ^ (D - 1) - 1 + C := Nat.add_le_add_right hpred C
  have hsum' : D * C + C ≤ 10 ^ (D - 1) - 1 + 9 * 10 ^ (D - 1) :=
    le_trans hsum (Nat.add_le_add_left hC _)
  have ha : 1 ≤ 10 ^ (D - 1) := Nat.one_le_pow _ _ (by decide)
  have harith :
      10 ^ (D - 1) - 1 + 9 * 10 ^ (D - 1) = 10 * 10 ^ (D - 1) - 1 := by
    omega
  have hpow : 10 * 10 ^ (D - 1) = 10 ^ D := by
    have hD' : D = D - 1 + 1 := (Nat.sub_add_cancel hD).symm
    calc
      10 * 10 ^ (D - 1) = 10 ^ (D - 1) * 10 := Nat.mul_comm _ _
      _ = 10 ^ (D - 1 + 1) := (Nat.pow_succ _ _).symm
      _ = 10 ^ D := by rw [← hD']
  have hle : (D + 1) * C ≤ 10 ^ D - 1 := by
    rw [hstep]
    have := le_trans hsum' (le_of_eq harith)
    have hpos : 1 ≤ 10 * 10 ^ (D - 1) := by
      have : 1 ≤ 10 ^ (D - 1) := ha
      omega
    rw [hpow] at this
    omega
  have hlt : 10 ^ D - 1 < 10 ^ D := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  exact lt_of_le_of_lt hle hlt

/-- Starting digit length used for the eventual linear-versus-exponential bound. -/
def digitBound (C : ℕ) : ℕ :=
  C + 2

theorem digitBound_pos (C : ℕ) : 1 ≤ digitBound C := by
  simp [digitBound]

theorem linear_lt_ten_pow_base (C : ℕ) :
    digitBound C * C < 10 ^ (digitBound C - 1) := by
  match C with
  | 0 =>
    simp [digitBound]
  | 1 =>
    simp [digitBound]
  | C + 2 =>
    have hC : 2 ≤ C + 2 := by omega
    simpa [digitBound, Nat.add_assoc] using base_linear_lt hC

theorem linear_lt_ten_pow_base_factor (C : ℕ) :
    C ≤ 9 * 10 ^ (digitBound C - 1) := by
  have hle : C ≤ 10 ^ (digitBound C - 1) := by
    have hsucc : C + 2 ≤ 10 ^ (C + 1) := by
      simpa [Nat.add_assoc] using ten_pow_ge_succ (C + 1)
    have hidx : digitBound C - 1 = C + 1 := by simp [digitBound]
    rw [hidx]
    exact le_trans (Nat.le_add_right C 2) hsucc
  have hmul : 10 ^ (digitBound C - 1) ≤ 9 * 10 ^ (digitBound C - 1) :=
    Nat.le_mul_of_pos_left _ (by decide)
  exact le_trans hle hmul

theorem linear_lt_ten_pow_of_ge (C : ℕ) :
    ∀ D, digitBound C ≤ D → D * C < 10 ^ (D - 1) := by
  intro D hD
  induction D, hD using Nat.le_induction with
  | base => exact linear_lt_ten_pow_base C
  | succ D hD ih =>
    have hD1 : 1 ≤ D := le_trans (digitBound_pos C) hD
    have hC : C ≤ 9 * 10 ^ (D - 1) := by
      have hbase := linear_lt_ten_pow_base_factor C
      have hmono : 10 ^ (digitBound C - 1) ≤ 10 ^ (D - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le_sub_right hD 1)
      exact le_trans hbase (Nat.mul_le_mul_left 9 hmono)
    simpa using linear_lt_ten_pow_succ hD1 ih hC

/-- There exists `D0` such that every larger digit length satisfies `D * C < 10^(D-1)`. -/
theorem exists_digit_bound (C : ℕ) :
    ∃ D0, 1 ≤ D0 ∧ ∀ D, D0 ≤ D → D * C < 10 ^ (D - 1) :=
  ⟨digitBound C, digitBound_pos C, linear_lt_ten_pow_of_ge C⟩

end A182478
