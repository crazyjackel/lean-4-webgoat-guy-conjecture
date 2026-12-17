import Project.Workspace.Bushuev.InfiniteFromFactorials
import Project.Workspace.Modular.LastDigit
import Project.Generalization.BlockFactorion.Bushuev
import Project.Workspace.Radix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Decimal residue classes of A182478

The decimal correction can be chosen congruent to its parameter modulo a fixed
positive modulus. Parameters in a prescribed residue class then produce members
in that class. Every residue class modulo every positive integer therefore
contains infinitely many members of `A182478.seq`, and every last-digit class
of `seq` is infinite.

The witnesses still end in the block `m` near `m!`, with the other blocks of
length at most two. For parameters above the Bushuev threshold they belong to
`BushuevMembers` and to `TrailingLargestMembers`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace RadixFactorion

open A182478 Nat

/-- A multiple of `A` large enough to dominate the decimal digit length of `m!`. -/
theorem factorial_length_lower_mul {A m : ℕ} (_hA : 1 ≤ A)
    (hm : 2 * 10 ^ (2 * A + 2) ≤ m) :
    A * m < (Nat.digits 10 m !).length := by
  let a : ℕ := 10 ^ (2 * A + 2)
  change 2 * a ≤ m at hm
  have ha1 : 1 ≤ a := Nat.succ_le_of_lt (pow_pos (by decide : 0 < 10) _)
  have hhalf : a ≤ m / 2 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
      simpa [Nat.mul_comm] using hm)
  have hmA : A + 1 ≤ m := by
    have : A + 1 ≤ 2 * 10 ^ (2 * A + 2) := by
      have : A + 1 ≤ 2 * A + 2 := by omega
      have hpow : 2 * A + 2 ≤ 10 ^ (2 * A + 2) :=
        Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 10))
      omega
    exact this.trans hm
  have hpow : a ^ (m / 2) ≤ m ! := by
    have hle : m / 2 ≤ m := Nat.div_le_self _ _
    have hmul := Nat.factorial_mul_pow_sub_le_factorial (n := m / 2) (m := m) hle
    have hbase : a ^ (m / 2) ≤ (m / 2) ^ (m / 2) :=
      Nat.pow_le_pow_left hhalf _
    have hfac : (m / 2) ^ (m / 2) ≤ (m / 2)! * (m / 2) ^ (m / 2) :=
      Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    have hhalfpos : 0 < m / 2 := lt_of_lt_of_le (pow_pos (by decide : 0 < 10) _) hhalf
    have hexp : m / 2 ≤ m - m / 2 := by omega
    have hrest : (m / 2)! * (m / 2) ^ (m / 2) ≤ (m / 2)! * (m / 2) ^ (m - m / 2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hhalfpos hexp)
    exact (hbase.trans hfac).trans (hrest.trans hmul)
  have hexponent : A * m ≤ (2 * A + 2) * (m / 2) := by
    have hdiv : m - 1 ≤ 2 * (m / 2) := by omega
    have : (A + 1) * (m - 1) ≤ (A + 1) * (2 * (m / 2)) :=
      Nat.mul_le_mul_left _ hdiv
    have hleft : A * m ≤ (A + 1) * (m - 1) := by
      have : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      nlinarith
    have hright : (A + 1) * (2 * (m / 2)) = (2 * A + 2) * (m / 2) := by ring
    exact hleft.trans (this.trans_eq hright)
  apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
  calc
    10 ^ (A * m) ≤ 10 ^ ((2 * A + 2) * (m / 2)) :=
      Nat.pow_le_pow_right (by decide) hexponent
    _ = a ^ (m / 2) := by
      change 10 ^ ((2 * A + 2) * (m / 2)) = (10 ^ (2 * A + 2)) ^ (m / 2)
      rw [pow_mul]
    _ ≤ m ! := hpow

/-- Width multiplier large enough for modulus `c`. -/
def residueWidthFactor (c : ℕ) : ℕ :=
  2 * (362880 + 10 * (c + 1) + 2 * Nat.factorial 99 + 8)

/-- Threshold above which the residue construction applies for modulus `c`. -/
def residueConstructionThreshold (c : ℕ) : ℕ :=
  max factorialConstructionThreshold
    (max (c + 1) (2 * 10 ^ (2 * residueWidthFactor c + 2)))

theorem residueWidthFactor_pos (c : ℕ) : 1 ≤ residueWidthFactor c := by
  unfold residueWidthFactor
  omega

theorem digit_length_le_self {m : ℕ} (_hm : 1 ≤ m) :
    (Nat.digits 10 m).length ≤ m := by
  have hpow : m < 10 ^ m := Nat.lt_pow_self (by decide : 1 < 10)
  exact (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr hpow

theorem digit_factorial_bound {m : ℕ} (hm : 10 ^ 11 ≤ m) :
    (Nat.digits 10 m).length * 362880 ≤ m := by
  obtain ⟨hd, _⟩ := digit_bounds hm (Nat.digits 10 m).length rfl
  let d := (Nat.digits 10 m).length
  have hdle : d ≤ m / 1000000000 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 1000000000)).mpr (by
      simpa [d, Nat.mul_comm] using hd)
  have hmul : d * 362880 ≤ m / 1000000000 * 362880 :=
    Nat.mul_le_mul_right _ hdle
  have hdiv : m / 1000000000 * 362880 ≤ m * 362880 / 1000000000 := by
    have := Nat.div_mul_le_self m 1000000000
    have hle : m / 1000000000 * 1000000000 ≤ m := by
      simpa [Nat.mul_comm] using this
    have : m / 1000000000 * 362880 * 1000000000 ≤ m * 362880 := by
      calc
        m / 1000000000 * 362880 * 1000000000
            = m / 1000000000 * 1000000000 * 362880 := by ring
        _ ≤ m * 362880 := Nat.mul_le_mul_right _ hle
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 1000000000)).mpr this
  have hsmall : m * 362880 / 1000000000 ≤ m := by
    apply Nat.div_le_of_le_mul
    have : 362880 ≤ 1000000000 := by decide
    simpa [Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul_left m this
  exact (hmul.trans hdiv).trans hsmall

theorem two_mul_succ_le_residue_threshold (c : ℕ) :
    2 * (c + 1) ≤ residueConstructionThreshold c := by
  have hW : c + 1 ≤ residueWidthFactor c := by
    unfold residueWidthFactor
    omega
  have hpow : residueWidthFactor c ≤ 10 ^ (2 * residueWidthFactor c + 2) := by
    have hlt : residueWidthFactor c < 10 ^ residueWidthFactor c :=
      Nat.lt_pow_self (by decide : 1 < 10)
    have hle : 10 ^ residueWidthFactor c ≤ 10 ^ (2 * residueWidthFactor c + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.le_of_lt hlt).trans hle
  have : c + 1 ≤ 10 ^ (2 * residueWidthFactor c + 2) := hW.trans hpow
  have : 2 * (c + 1) ≤ 2 * 10 ^ (2 * residueWidthFactor c + 2) :=
    Nat.mul_le_mul_left _ this
  exact this.trans (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Decimal construction whose correction is congruent to `m` modulo `c`. -/
theorem constructMod {m c : ℕ} (hc : 0 < c)
    (hm : residueConstructionThreshold c ≤ m) :
    ∃ r tail, r ≤ (Nat.digits 10 m !).length * 362880 + (c + 2) * 10 * m ∧
      r % c = m % c ∧
      (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (m ! + r) ∧
      (∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) ∧
      leastSignificantCost (Nat.digits 10 m :: tail) = m ! + r := by
  have hmthr : factorialConstructionThreshold ≤ m :=
    (le_max_left _ _).trans hm
  have hmc : c + 1 ≤ m :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hmlen : 2 * 10 ^ (2 * residueWidthFactor c + 2) ≤ m :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hm2c : 2 * (c + 1) ≤ m :=
    (two_mul_succ_le_residue_threshold c).trans hm
  have hm11 : 10 ^ 11 ≤ m :=
    (le_max_left _ _).trans hmthr
  let k := Nat.factorial 99
  have hk : Nat.factorial 99 ≤ k := le_rfl
  have hkm : 40 * k ≤ m :=
    (le_max_left (40 * Nat.factorial 99) (2 * 10 ^ 200)).trans
      ((le_max_right (10 ^ 11) _).trans hmthr)
  let d := (Nat.digits 10 m).length
  let D := (Nat.digits 10 m !).length
  let B : ℕ := 10 ^ d
  let z := 2 * d + 2 * k
  have hmpos : 0 < m := by omega
  have hBpos : 0 < B := pow_pos (by decide) _
  have hmB : m < B := Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨hd, hB⟩ := digit_bounds hm11 d rfl
  have hDle : D ≤ d * m := factorial_length_upper hmpos.ne'
  have hdle : d ≤ m := digit_length_le_self (by omega)
  have hdfac : d * 362880 ≤ m := digit_factorial_bound hm11
  have hz : 10 * z ≤ m := by
    change 10 * (2 * d + 2 * k) ≤ m
    omega
  obtain ⟨x, hx⟩ := (ten_pow_dvd_factorial z).trans (Nat.factorial_dvd_factorial hz)
  have hxpos : 0 < x := by
    by_contra! h
    have hx0 : x = 0 := by omega
    simp [hx0, Nat.factorial_ne_zero] at hx
  let xs := Nat.digits 10 x
  have hlen : D = z + xs.length := by
    change (Nat.digits 10 m !).length = z + (Nat.digits 10 x).length
    rw [hx, Nat.digits_base_pow_mul (by decide : 1 < 10) hxpos]
    simp
  obtain ⟨L, hcover, hL⟩ := cover_pairs xs
    (fun _ hi => Nat.digits_lt_base (by decide : 1 < 10) hi)
    (List.replicate (2 * k) 0) k k (zeros_cover k) hk (by simp; omega)
  rw [List.length_replicate] at hL
  have hDgt : residueWidthFactor c * m < D :=
    factorial_length_lower_mul (residueWidthFactor_pos c) hmlen
  have hwide : d * 362880 + (c + 1) * B ≤ k + xs.length / 2 := by
    have hsum :
        d * 362880 + (c + 1) * B + z + 1 ≤
          (362880 + 10 * (c + 1) + 2 * Nat.factorial 99 + 8) * m := by
      have h1 : d * 362880 ≤ 362880 * m := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left 362880 hdle
      have h2 : (c + 1) * B ≤ 10 * (c + 1) * m := by
        have := Nat.mul_le_mul_left (c + 1) hB
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have h3 : z ≤ 2 * m + 2 * Nat.factorial 99 := by
        change 2 * d + 2 * k ≤ 2 * m + 2 * Nat.factorial 99
        have : 2 * d ≤ 2 * m := Nat.mul_le_mul_left _ hdle
        simp [k]
        omega
      have h4 : 2 * Nat.factorial 99 ≤ 2 * Nat.factorial 99 * m :=
        Nat.le_mul_of_pos_right _ hmpos
      have h5 : 1 ≤ 8 * m := by omega
      have h6 : 2 * m ≤ 8 * m := Nat.mul_le_mul_right _ (by decide)
      have hleft :
          d * 362880 + (c + 1) * B + z + 1 ≤
            362880 * m + 10 * (c + 1) * m + (2 * m + 2 * Nat.factorial 99) + 1 := by
        have hz' : z ≤ 2 * m + 2 * Nat.factorial 99 := h3
        calc
          d * 362880 + (c + 1) * B + z + 1
              ≤ 362880 * m + (c + 1) * B + z + 1 := by
                gcongr
          _ ≤ 362880 * m + 10 * (c + 1) * m + z + 1 := by
                gcongr
          _ ≤ 362880 * m + 10 * (c + 1) * m + (2 * m + 2 * Nat.factorial 99) + 1 := by
                gcongr
      have hright :
          362880 * m + 10 * (c + 1) * m + (2 * m + 2 * Nat.factorial 99) + 1 ≤
            (362880 + 10 * (c + 1) + 2 * Nat.factorial 99 + 8) * m := by
        have hexpand :
            (362880 + 10 * (c + 1) + 2 * Nat.factorial 99 + 8) * m =
              362880 * m + 10 * (c + 1) * m + 2 * Nat.factorial 99 * m + 8 * m := by
          ring
        rw [hexpand]
        have hkfac : 2 * Nat.factorial 99 ≤ 2 * Nat.factorial 99 * m := h4
        have : 2 * m + 1 ≤ 8 * m := by omega
        omega
      exact hleft.trans hright
    have hhalf :
        (362880 + 10 * (c + 1) + 2 * Nat.factorial 99 + 8) * m =
          residueWidthFactor c * m / 2 := by
      unfold residueWidthFactor
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have hDhalf : residueWidthFactor c * m / 2 ≤ D / 2 :=
      Nat.div_le_div_right (Nat.le_of_lt hDgt)
    have hzD : z ≤ D := by omega
    have hsub : D / 2 - z - 1 ≤ (D - z) / 2 := by omega
    have hxs : (D - z) / 2 = xs.length / 2 := by
      have : D - z = xs.length := by omega
      rw [this]
    have hchain :
        d * 362880 + (c + 1) * B ≤ xs.length / 2 := by
      have : d * 362880 + (c + 1) * B ≤ D / 2 - z - 1 := by
        have hsumD : d * 362880 + (c + 1) * B + z + 1 ≤ D / 2 := by
          calc
            d * 362880 + (c + 1) * B + z + 1
                ≤ residueWidthFactor c * m / 2 := by
                  rw [← hhalf]; exact hsum
            _ ≤ D / 2 := hDhalf
        have hsub1 : d * 362880 + (c + 1) * B ≤ D / 2 - (z + 1) :=
          Nat.le_sub_of_add_le (by
            simpa [Nat.add_assoc] using hsumD)
        have hassoc : D / 2 - (z + 1) = D / 2 - z - 1 :=
          Nat.sub_add_eq (D / 2) z 1
        exact hsub1.trans_eq hassoc
      exact this.trans (hsub.trans_eq hxs)
    exact hchain.trans (Nat.le_add_left _ _)
  let cutoff := L + d * 362880
  let a0 := cutoff / B + 1
  let a := c * ((a0 + c - 1) / c)
  let r := m + B * a
  have ha0 : a0 ≤ a := by
    let n := a0 + c - 1
    have hdiv : n % c + c * (n / c) = n := Nat.mod_add_div n c
    have hmod : n % c < c := Nat.mod_lt n hc
    have hge : a0 ≤ c * (n / c) := by
      have hrem : n % c ≤ c - 1 := Nat.le_pred_of_lt hmod
      have hn : n = a0 + (c - 1) := by
        change a0 + c - 1 = a0 + (c - 1)
        exact Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
      have hsum : a0 + (c - 1) = n % c + c * (n / c) := by
        rw [← hn, hdiv]
      have hle : a0 + (c - 1) ≤ c * (n / c) + (c - 1) := by
        rw [hsum, Nat.add_comm (n % c)]
        exact Nat.add_le_add_left hrem _
      exact Nat.le_of_add_le_add_right hle
    simpa [a, n] using hge
  have ha_le : a ≤ a0 + c - 1 := by
    have h := Nat.div_mul_le_self (a0 + c - 1) c
    have : c * ((a0 + c - 1) / c) ≤ a0 + c - 1 := by
      simpa [Nat.mul_comm] using h
    simpa [a] using this
  have ha_mul : c ∣ a := ⟨(a0 + c - 1) / c, by simp [a]⟩
  have hr₁ : cutoff ≤ r := by
    have hbase : cutoff ≤ m + B * a0 := by
      have hdiv := Nat.div_add_mod cutoff B
      have hmod := Nat.mod_lt cutoff hBpos
      have hlt : cutoff < B * a0 := by
        change cutoff < B * (cutoff / B + 1)
        have heq : cutoff % B + B * (cutoff / B) = cutoff := Nat.mod_add_div cutoff B
        have hmodB : cutoff % B < B := Nat.mod_lt cutoff hBpos
        have : cutoff < cutoff % B + B * (cutoff / B) + (B - cutoff % B) := by omega
        have : cutoff % B + B * (cutoff / B) + (B - cutoff % B) =
            B * (cutoff / B) + B := by omega
        have : B * (cutoff / B) + B = B * (cutoff / B + 1) := by ring
        omega
      exact Nat.le_of_lt (hlt.trans_le (Nat.le_add_left _ _))
    have : m + B * a0 ≤ m + B * a := by
      have := Nat.mul_le_mul_left B ha0
      omega
    exact hbase.trans this
  have hr₂ : r ≤ cutoff + B * (c + 1) := by
    have h1 : r ≤ m + B * (a0 + c - 1) := by
      have := Nat.mul_le_mul_left B ha_le
      omega
    have h2 : B * a0 ≤ cutoff + B := by
      have : B * (cutoff / B) ≤ cutoff := Nat.mul_div_le cutoff B
      change B * (cutoff / B + 1) ≤ cutoff + B
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h3 : m + B * (a0 + c - 1) ≤ cutoff + B + m + B * (c - 1) := by
      have heq : B * (a0 + c - 1) = B * a0 + B * (c - 1) := by
        have hsplit : a0 + c - 1 = a0 + (c - 1) :=
          Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
        rw [hsplit, Nat.mul_add]
      calc
        m + B * (a0 + c - 1) = m + (B * a0 + B * (c - 1)) := by rw [heq]
        _ = m + B * a0 + B * (c - 1) := by rw [Nat.add_assoc]
        _ ≤ m + (cutoff + B) + B * (c - 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left h2 m) _
        _ = cutoff + B + m + B * (c - 1) := by
          ac_rfl
    have h4 : cutoff + B + m + B * (c - 1) ≤ cutoff + B * (c + 1) := by
      have : B * (c + 1) = B * (c - 1) + B + B := by
        have : c + 1 = (c - 1) + 2 := by omega
        rw [this, Nat.mul_add]
        ring
      omega
    exact h1.trans (h3.trans h4)
  have hLbound : L ≤ D * 362880 := by
    have hL' : L ≤ (2 * k + xs.length) * 362880 := hL
    have hlen' : 2 * k + xs.length ≤ D := by omega
    exact hL'.trans (Nat.mul_le_mul_right 362880 hlen')
  have hrD : r ≤ D * 362880 + (c + 2) * B := by
    have hcut : cutoff ≤ D * 362880 + d * 362880 := by
      change L + d * 362880 ≤ D * 362880 + d * 362880
      exact Nat.add_le_add_right hLbound _
    have hrle : r ≤ D * 362880 + d * 362880 + B * (c + 1) :=
      hr₂.trans (Nat.add_le_add_right hcut _)
    have hdf : d * 362880 ≤ B :=
      hdfac.trans (Nat.le_of_lt hmB)
    have hmul : B * (c + 1) = (c + 1) * B := Nat.mul_comm _ _
    have : r ≤ D * 362880 + B + (c + 1) * B := by
      have : D * 362880 + d * 362880 + B * (c + 1) ≤
          D * 362880 + B + (c + 1) * B := by
        rw [← hmul]
        exact Nat.add_le_add_right (Nat.add_le_add_left hdf _) _
      exact hrle.trans this
    have hcomb : B + (c + 1) * B = (c + 2) * B := by ring
    simpa [hcomb, Nat.add_assoc] using this
  have hcoeff : d * 362880 + c + 1 < B := by
    have hhalf : d * 362880 ≤ m / 2 := by
      have hmulHalf : d * 362880 ≤ m / 1000000000 * 362880 := by
        have hdle' : d ≤ m / 1000000000 :=
          (Nat.le_div_iff_mul_le (by decide : 0 < 1000000000)).mpr (by
            simpa [Nat.mul_comm] using hd)
        exact Nat.mul_le_mul_right _ hdle'
      have hdivHalf : m / 1000000000 * 362880 ≤ m / 2 := by
        have hprod : m / 1000000000 * 362880 * 2 ≤ m := by
          have hle : m / 1000000000 * 1000000000 ≤ m := by
            simpa [Nat.mul_comm] using Nat.div_mul_le_self m 1000000000
          have hconst : 362880 * 2 ≤ 1000000000 := by decide
          calc
            m / 1000000000 * 362880 * 2
                = m / 1000000000 * (362880 * 2) := by ring
            _ ≤ m / 1000000000 * 1000000000 := Nat.mul_le_mul_left _ hconst
            _ ≤ m := hle
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hprod
      exact hmulHalf.trans hdivHalf
    have hsumle : d * 362880 + (c + 1) ≤ m / 2 + (c + 1) :=
      Nat.add_le_add_right hhalf _
    have hhalfc : m / 2 + (c + 1) ≤ m := by
      have : c + 1 ≤ m / 2 :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by
          simpa [Nat.mul_comm] using hm2c)
      have hdouble : m / 2 + m / 2 ≤ m := by
        have := Nat.div_add_mod m 2
        omega
      exact (Nat.add_le_add_left this _).trans hdouble
    have hle : d * 362880 + c + 1 ≤ m := by
      have heq : d * 362880 + c + 1 = d * 362880 + (c + 1) := by omega
      exact heq.trans_le (hsumle.trans hhalfc)
    exact lt_of_le_of_lt hle hmB
  have hrB : r < B * B := by
    have hDB : D ≤ d * B := hDle.trans (Nat.mul_le_mul_left d (Nat.le_of_lt hmB))
    have hrle : r ≤ d * B * 362880 + (c + 2) * B :=
      hrD.trans (Nat.add_le_add_right (Nat.mul_le_mul_right 362880 hDB) _)
    have heq : d * B * 362880 + (c + 2) * B = B * (d * 362880 + (c + 2)) := by ring
    have hle : r ≤ B * (d * 362880 + c + 2) := by
      rw [heq] at hrle
      simpa [Nat.add_assoc] using hrle
    have hleB : d * 362880 + c + 2 ≤ B := Nat.succ_le_of_lt hcoeff
    have hrleBB : r ≤ B * B :=
      hle.trans (Nat.mul_le_mul_left B hleB)
    have hrne : r ≠ B * B := by
      intro heq
      have hdiv : B ∣ m := by
        have hsum : m + B * a = B * B := heq
        have hmle : m ≤ B * B := by omega
        have : m = B * B - B * a := by
          have : B * a ≤ B * B := by omega
          omega
        have hBa : B * a ≤ B * B := by omega
        have : m = B * (B - a) := by
          rw [this, Nat.mul_sub_left_distrib]
        exact ⟨B - a, this⟩
      have : B ≤ m := Nat.le_of_dvd hmpos hdiv
      omega
    exact lt_of_le_of_ne hrleBB hrne
  have ha : a < B := by
    by_contra! hab
    have hprod := Nat.mul_le_mul_left B hab
    have hsum : B * a ≤ r := by
      change B * a ≤ m + B * a
      omega
    have : B * B ≤ r := hprod.trans hsum
    omega
  let suffix := Nat.digitsAppend 10 d a
  obtain ⟨S, hS, hSbound⟩ := singleton_partition suffix
    (fun i hi => Nat.lt_of_mem_digitsAppend (by decide : 1 < 10) d i hi)
  have hslen : suffix.length = d := Nat.length_digitsAppend (by decide) d ha
  rw [hslen] at hSbound
  have hSle : S ≤ d * 362880 := hSbound
  have hSr : S ≤ r := hSle.trans (le_trans (Nat.le_add_left _ _) hr₁)
  have hlow : L ≤ r - S := by
    have : L + S ≤ cutoff := by
      change L + S ≤ L + d * 362880
      omega
    omega
  have hhigh : r - S ≤ L + (k + xs.length / 2) := by
    have : r - S ≤ r := Nat.sub_le _ _
    have : r ≤ cutoff + B * (c + 1) := hr₂
    have : cutoff + B * (c + 1) ≤ L + d * 362880 + (c + 1) * B := by
      change L + d * 362880 + B * (c + 1) ≤ L + d * 362880 + (c + 1) * B
      rw [Nat.mul_comm B]
    have : d * 362880 + (c + 1) * B ≤ k + xs.length / 2 := hwide
    omega
  have hprefix := hcover (r - S) hlow hhigh
  obtain ⟨tail, htail, hblocks, hcost⟩ := hS.append hprefix
  have hdigs :
      Nat.digits 10 m ++ suffix ++ (List.replicate (2 * k) 0 ++ xs) =
        Nat.digits 10 (m ! + r) := by
    let y := 10 ^ (2 * k) * x
    have hy : 0 < y := Nat.mul_pos (pow_pos (by decide) _) hxpos
    have hyD := Nat.digits_base_pow_mul (b := 10) (k := 2 * k) (by decide) hxpos
    have hay : 0 < a + B * y := Nat.add_pos_right _ (Nat.mul_pos hBpos hy)
    rw [List.append_assoc, ← hyD]
    change Nat.digits 10 m ++ (suffix ++ Nat.digits 10 y) = _
    rw [padded_append ha hy]
    have hpad : Nat.digitsAppend 10 d m = Nat.digits 10 m := by
      simp [Nat.digitsAppend, d]
    rw [← hpad, padded_append hmB hay]
    congr 1
    have harg : m + 10 ^ d * (a + B * y) = m ! + r := by
      change m + B * (a + B * y) = m ! + (m + B * a)
      rw [hx]
      change m + B * (a + B * (10 ^ (2 * k) * x)) =
        10 ^ (2 * d + 2 * k) * x + (m + B * a)
      have hpow : B * (B * (10 ^ (2 * k) * x)) = 10 ^ (2 * d + 2 * k) * x := by
        change 10 ^ d * (10 ^ d * (10 ^ (2 * k) * x)) = 10 ^ (2 * d + 2 * k) * x
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, ← pow_add]
        congr 2
        omega
      have hmul : B * (a + B * (10 ^ (2 * k) * x)) =
          B * a + 10 ^ (2 * d + 2 * k) * x := by
        rw [Nat.mul_add, hpow]
      rw [hmul]
      omega
    rw [harg]
  have hrmod : r % c = m % c := by
    have hBa : c ∣ B * a := dvd_mul_of_dvd_right ha_mul _
    have : (m + B * a) % c = m % c := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hBa, Nat.add_zero, Nat.mod_mod]
    simpa [r] using this
  have hbnd : (c + 1) * B ≤ (c + 1) * 10 * m := by
    have := Nat.mul_le_mul_left (c + 1) hB
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
  have hrBound : r ≤ D * 362880 + (c + 2) * 10 * m := by
    have hrle : r ≤ D * 362880 + (c + 2) * B := hrD
    have hmul : (c + 2) * B ≤ (c + 2) * 10 * m := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (c + 2) hB
    exact hrle.trans (Nat.add_le_add_left hmul _)
  refine ⟨r, tail, hrBound, hrmod, ?_, hblocks, ?_⟩
  · simpa only [List.flatten_cons, htail, List.append_assoc] using hdigs
  · simp only [leastSignificantCost, List.map_cons, List.sum_cons, Nat.ofDigits_digits] at hcost ⊢
    omega

theorem residueConstructionThreshold_ge_bushuev (c : ℕ) :
    factorialConstructionThreshold ≤ residueConstructionThreshold c :=
  le_max_left _ _

theorem residueConstructionThreshold_ge_succ (c : ℕ) :
    c + 1 ≤ residueConstructionThreshold c :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- A constructed residue witness is an A182478 member. -/
theorem member_of_constructMod {m r : ℕ} {tail : List (List ℕ)}
    (hm : 0 < m)
    (hflat : (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (m ! + r))
    (hblocks : ∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2)
    (hcost : leastSignificantCost (Nat.digits 10 m :: tail) = m ! + r) :
    IsMember (m ! + r) :=
  member_of_final_block hm hflat hblocks hcost

theorem constructed_mod_mem_seq {m c : ℕ} (hc : 0 < c)
    (hm : residueConstructionThreshold c ≤ m) :
    ∃ r tail, (m ! + r) ∈ seq ∧ (m ! + r) % c = m % c ∧
      (Nat.digits 10 m :: tail).flatten = Nat.digits 10 (m ! + r) ∧
      (∀ b ∈ tail, 0 < b.length ∧ b.length ≤ 2) ∧
      leastSignificantCost (Nat.digits 10 m :: tail) = m ! + r ∧
      m ! + r ∈ BlockFactorion.BushuevMembers ∧
      m ! + r ∈ TrailingLargestMembers := by
  obtain ⟨r, tail, _hr, hmod, hflat, hblocks, hcost⟩ := constructMod hc hm
  have hmpos : 0 < m := by
    have : c + 1 ≤ m := (residueConstructionThreshold_ge_succ c).trans hm
    omega
  have hmem : IsMember (m ! + r) := member_of_constructMod hmpos hflat hblocks hcost
  have hc_le : c ≤ m := by
    have : c + 1 ≤ m := (residueConstructionThreshold_ge_succ c).trans hm
    omega
  have hdiv : c ∣ m ! := (Nat.dvd_factorial (by omega) hc_le)
  have hNmod : (m ! + r) % c = m % c := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod, hmod]
  have hbush : m ! + r ∈ BlockFactorion.BushuevMembers := by
    refine ⟨m, tail, (residueConstructionThreshold_ge_bushuev c).trans hm, hflat, hblocks, hcost, r, rfl⟩
  have hm99 : 99 < m :=
    lt_of_lt_of_le threshold_gt_ninety_nine ((residueConstructionThreshold_ge_bushuev c).trans hm)
  have htrail : m ! + r ∈ TrailingLargestMembers :=
    BlockFactorion.bushuev_trailing_largest hbush
  exact ⟨r, tail, hmem, hNmod, hflat, hblocks, hcost, hbush, htrail⟩

/-- Every residue class modulo a positive integer contains a member above any bound. -/
theorem exists_member_residue_above {c ρ bound : ℕ} (hc : 0 < c) :
    ∃ n > bound, n ∈ seq ∧ n % c = ρ % c := by
  let t := residueConstructionThreshold c + bound + 1
  let m := c * t + ρ % c
  have hm : residueConstructionThreshold c ≤ m := by
    have : t ≤ m := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    omega
  obtain ⟨r, tail, hmem, hmod, _⟩ := constructed_mod_mem_seq hc hm
  have hbound : bound < m ! + r := by
    have htm : t ≤ m := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    have : bound < m := by omega
    have : m ≤ m ! := Nat.self_le_factorial m
    omega
  refine ⟨m ! + r, hbound, hmem, ?_⟩
  have hmρ : m % c = ρ % c := by
    change (c * t + ρ % c) % c = ρ % c
    rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt ρ hc)]
  rw [hmod, hmρ]

/-- Every residue class modulo every positive integer contains infinitely many members. -/
theorem residueClass_seq_infinite {c ρ : ℕ} (hc : 0 < c) :
    (residueClass seq c (ρ % c)).Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨bound, hbound⟩
  obtain ⟨n, hn, hmem, hmod⟩ := exists_member_residue_above (ρ := ρ) (bound := bound) hc
  have : n ∈ residueClass seq c (ρ % c) := ⟨hmem, hmod⟩
  exact (not_le_of_gt hn) (hbound this)

/-- Every last-digit class of `seq` is infinite. -/
theorem lastDigitClass_seq_infinite {L : ℕ} (hL : L < 10) :
    (lastDigitClass seq L).Infinite := by
  have h := residueClass_seq_infinite (c := 10) (ρ := L) (by decide : 0 < 10)
  have : L % 10 = L := Nat.mod_eq_of_lt hL
  simpa [lastDigitClass, this] using h

/-- Residue-class witnesses remain trailing placements near a factorial. -/
theorem residue_witness_trailing {m c : ℕ} (hc : 0 < c)
    (hm : residueConstructionThreshold c ≤ m) :
    ∃ n ∈ TrailingLargestMembers, ∃ r, n = m ! + r ∧ n % c = m % c ∧
      n ∈ BlockFactorion.BushuevMembers := by
  obtain ⟨r, tail, _, hmod, _, _, _, hbush, htrail⟩ := constructed_mod_mem_seq hc hm
  exact ⟨m ! + r, htrail, r, rfl, hmod, hbush⟩

end RadixFactorion
