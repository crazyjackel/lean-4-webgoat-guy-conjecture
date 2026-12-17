import Project.Workspace.Radix.PositiveConstruction

/-!
# Binary extended factorions

In base `2`, the pair `[0, 1]` written least significant digit first has equal
merge and split costs. Every triple contains a pair whose costs differ, and
switching that pair keeps the other blocks of length at most two.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 800000

namespace RadixFactorion

/-- Gap bound for binary pair switches. -/
def binaryGapBound : ℕ := 8

theorem binary_pair_gap_le {a c : ℕ} (ha : a < 2) (hc : c < 2) :
    pairSplitCost a c ≤ 4 ∧ pairMergeCost 2 a c ≤ 6 := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hc' : c = 0 ∨ c = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hc' with rfl | rfl <;> decide

/-- A binary pair whose costs differ has two short-block partitions. -/
theorem binary_pair_values {a c : ℕ} (ha : a < 2) (hc : c < 2)
    (hne : pairSplitCost a c ≠ pairMergeCost 2 a c) :
    ∃ u v, BasePartition 2 [a, c] u ∧ BasePartition 2 [a, c] v ∧
      u < v ∧ v - u ≤ binaryGapBound ∧ u ≤ 6 := by
  have hsplit : BasePartition 2 [a, c] (pairSplitCost a c) :=
    (base_single 2 a).append (base_single 2 c)
  have hmerge : BasePartition 2 [a, c] (pairMergeCost 2 a c) := by
    simpa [pairMergeCost, positivePairValue] using base_pair 2 a c
  have hgap := binary_pair_gap_le ha hc
  by_cases hle : pairSplitCost a c ≤ pairMergeCost 2 a c
  · refine ⟨pairSplitCost a c, pairMergeCost 2 a c, hsplit, hmerge, by omega, ?_, ?_⟩
    · unfold binaryGapBound
      omega
    · omega
  · refine ⟨pairMergeCost 2 a c, pairSplitCost a c, hmerge, hsplit, by omega, ?_, ?_⟩
    · unfold binaryGapBound
      omega
    · omega

/-- A binary triple has two short-block partitions with different costs. -/
theorem binary_triple_values {a c e : ℕ} (ha : a < 2) (hc : c < 2) (he : e < 2) :
    ∃ u v, BasePartition 2 [a, c, e] u ∧ BasePartition 2 [a, c, e] v ∧
      u < v ∧ v - u ≤ binaryGapBound ∧ u ≤ 8 := by
  have hswitch := binary_triple_has_switch ha hc he
  rcases hswitch with hleft | hright
  · obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ := binary_pair_values ha hc hleft
    refine ⟨u + Nat.factorial e, v + Nat.factorial e, hu.append (base_single 2 e),
      hv.append (base_single 2 e), by omega, by omega, ?_⟩
    have : Nat.factorial e ≤ 1 := by
      have : e ≤ 1 := Nat.le_pred_of_lt he
      exact (Nat.factorial_le this).trans (by decide)
    omega
  · obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ := binary_pair_values hc he hright
    refine ⟨Nat.factorial a + u, Nat.factorial a + v, (base_single 2 a).append hu,
      (base_single 2 a).append hv, by omega, by omega, ?_⟩
    have : Nat.factorial a ≤ 1 := by
      have : a ≤ 1 := Nat.le_pred_of_lt ha
      exact (Nat.factorial_le this).trans (by decide)
    omega

/-- Appending binary triples extends a sufficiently wide interval. -/
theorem binary_cover_triples (xs : List ℕ) (hd : ∀ a ∈ xs, a < 2)
    (p : List ℕ) (lo w : ℕ) (h : BaseCovers 2 p lo w) (hw : binaryGapBound ≤ w)
    (hlo : lo ≤ p.length * 8) :
    ∃ l, BaseCovers 2 (p ++ xs) l (w + xs.length / 3) ∧
      l ≤ (p.length + xs.length) * 8 := by
  match xs with
  | [] => exact ⟨lo, by simpa using h, by simpa using hlo⟩
  | [a] =>
    refine ⟨lo + Nat.factorial a, by simpa using h.append_fixed (base_single 2 a), ?_⟩
    have ha : Nat.factorial a ≤ 1 := by
      have : a ≤ 1 := Nat.le_pred_of_lt (hd a (by simp))
      exact (Nat.factorial_le this).trans (by decide)
    simp only [List.length_append, List.length_singleton]
    omega
  | [a, c] =>
    by_cases hne : pairSplitCost a c ≠ pairMergeCost 2 a c
    · obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ :=
        binary_pair_values (hd a (by simp)) (hd c (by simp)) hne
      have h' := h.append_choice hu hv (Nat.le_of_lt hlt) (by omega)
      refine ⟨lo + u, ?_, ?_⟩
      · intro s hs hs'
        have : s ≤ lo + u + (w + (v - u)) := by
          simp at hs'
          omega
        exact h' s hs this
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
    · have heq : pairSplitCost a c = pairMergeCost 2 a c := by omega
      have hpart : BasePartition 2 [a, c] (pairSplitCost a c) :=
        (base_single 2 a).append (base_single 2 c)
      refine ⟨lo + pairSplitCost a c, by simpa using h.append_fixed hpart, ?_⟩
      have hbound : pairSplitCost a c ≤ 4 :=
        (binary_pair_gap_le (hd a (by simp)) (hd c (by simp))).1
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  | a :: c :: e :: tail =>
    obtain ⟨u, v, hu, hv, hlt, hgap, huBound⟩ :=
      binary_triple_values (hd a (by simp)) (hd c (by simp)) (hd e (by simp))
    have h' := h.append_choice hu hv (Nat.le_of_lt hlt) (by omega)
    have hlo' : lo + u ≤ (p ++ [a, c, e]).length * 8 := by
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨l, hl, hlBound⟩ := binary_cover_triples tail (fun i hi => hd i (by simp [hi]))
      (p ++ [a, c, e]) (lo + u) (w + (v - u)) h' (by omega) hlo'
    refine ⟨l, ?_, ?_⟩
    · intro s hs hs'
      have hwidth : w + (tail.length + 3) / 3 ≤ w + (v - u) + tail.length / 3 := by
        have : 1 ≤ v - u := Nat.succ_le_of_lt (Nat.sub_pos_of_lt hlt)
        omega
      have hs'' : s ≤ l + (w + (v - u) + tail.length / 3) :=
        hs'.trans (Nat.add_le_add_left hwidth _)
      simpa [List.append_assoc] using hl s hs hs''
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hlBound

/-- Width multiplier for the binary construction. -/
def binaryWidthFactor (c : ℕ) : ℕ :=
  6 * (1 + (c + 1) * 2 + 2 * binaryGapBound + 8 + 8)

theorem binaryWidthFactor_pos (c : ℕ) : 1 ≤ binaryWidthFactor c := by
  unfold binaryWidthFactor
  omega

/-- Threshold above which the binary construction applies. -/
def binaryConstructionThreshold (c : ℕ) : ℕ :=
  let k := binaryGapBound
  let A := binaryWidthFactor c
  let Cdiv := 4 * 2 * 2 * (k + 2)
  let Cdig := 8 + c + 3
  max (2 * 2 ^ (2 * A + 2))
    (max (c + 1)
      (max (2 ^ (2 * Cdiv + 2))
        (max (Cdiv * (2 * Cdiv + 2))
          (max (2 ^ (2 * Cdig + 2))
            (max (Cdig * (2 * Cdig + 2)) (max (k + 1) 4))))))

/-- Binary construction whose correction is congruent to `M` modulo `c`. -/
theorem constructBinary {M c : ℕ} (hc : 0 < c)
    (hM : binaryConstructionThreshold c ≤ M) :
    ∃ r tail, r % c = M % c ∧
      (Nat.digits 2 M :: tail).flatten = Nat.digits 2 (Nat.factorial M + r) ∧
      (∀ blk ∈ tail, 0 < blk.length ∧ blk.length ≤ 2) ∧
      baseCost 2 (Nat.digits 2 M :: tail) = Nat.factorial M + r := by
  have hb1 : 1 < 2 := by decide
  let k := binaryGapBound
  let A := binaryWidthFactor c
  let Cdiv := 4 * 2 * 2 * (k + 2)
  let Cdig := 8 + c + 3
  have hMA : 2 * 2 ^ (2 * A + 2) ≤ M := (le_max_left _ _).trans hM
  have hMc : c + 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hMdivPow : 2 ^ (2 * Cdiv + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hMdivLin : Cdiv * (2 * Cdiv + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))
  have hMdigPow : 2 ^ (2 * Cdig + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hM))))
  have hMdigLin : Cdig * (2 * Cdig + 2) ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM)))))
  have hMpos : 0 < M := by omega
  let d := (Nat.digits 2 M).length
  let D := (Nat.digits 2 (Nat.factorial M)).length
  let B : ℕ := 2 ^ d
  let F := 1
  let z := 2 * d + 2 * k
  have hBpos : 0 < B := pow_pos (by decide) _
  have hMB : M < B := Nat.lt_base_pow_length_digits hb1
  have hdpos : 1 ≤ d := by
    have : 0 < d := List.length_pos_of_ne_nil
      (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hMpos))
    omega
  have hBmul : B ≤ 2 * M := by
    have hpow : 2 ^ (d - 1) ≤ M := by
      have : d - 1 < d := by omega
      exact (Nat.lt_digits_length_iff hb1 M).mp this
    have : B = 2 * 2 ^ (d - 1) := by
      have : d - 1 + 1 = d := Nat.sub_add_cancel hdpos
      calc
        B = 2 ^ d := rfl
        _ = 2 ^ (d - 1 + 1) := by rw [this]
        _ = 2 ^ (d - 1) * 2 := pow_succ _ _
        _ = 2 * 2 ^ (d - 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hpow
  have hdle : Cdiv * d ≤ M :=
    digit_length_mul_le (by decide : 2 ≤ 2) (max_le hMdivPow hMdivLin)
  have hdig : Cdig * d ≤ M :=
    digit_length_mul_le (by decide : 2 ≤ 2) (max_le hMdigPow hMdigLin)
  have hzdiv : 2 * 2 * z ≤ M := by
    have hsum : 2 * 2 * (2 * d) + 2 * 2 * (2 * k) ≤ Cdiv * d := by
      have hkd : k ≤ k * d := Nat.le_mul_of_pos_right _ hdpos
      have : 2 * 2 * (2 * d) + 2 * 2 * (2 * k) ≤ 8 * d + 8 * (k * d) := by
        omega
      have heq : 8 * d + 8 * (k * d) = 8 * (k + 1) * d := by ring
      have hleC : 8 * (k + 1) ≤ Cdiv := by
        change 8 * (k + 1) ≤ 16 * (k + 2)
        nlinarith
      have : 8 * (k + 1) * d ≤ Cdiv * d := Nat.mul_le_mul_right _ hleC
      omega
    have heq : 2 * 2 * z = 2 * 2 * (2 * d) + 2 * 2 * (2 * k) := by
      change 4 * (2 * d + 2 * k) = _
      ring
    exact heq.trans_le (hsum.trans hdle)
  obtain ⟨x, hx⟩ := pow_dvd_factorial_of_sq_mul_le (by decide : 2 ≤ 2) hzdiv
  have hxpos : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this, Nat.factorial_ne_zero] at hx
  let xs := Nat.digits 2 x
  have hlen : D = z + xs.length := by
    change (Nat.digits 2 (Nat.factorial M)).length = z + (Nat.digits 2 x).length
    rw [hx, Nat.digits_base_pow_mul hb1 hxpos]
    simp
  have hlo0 : k ≤ (List.replicate (2 * k) 0).length * 8 := by
    simp [List.length_replicate, k, binaryGapBound]
  obtain ⟨L, hcover, hL⟩ := binary_cover_triples xs
    (fun _ hi => Nat.digits_lt_base hb1 hi)
    (List.replicate (2 * k) 0) k k (base_zeros_cover 2 k) (by decide) hlo0
  rw [List.length_replicate] at hL
  have hDgt : A * M < D :=
    factorial_length_lower_base (by decide : 2 ≤ 2) (binaryWidthFactor_pos c) hMA
  have hDle : D ≤ d * M := factorial_length_upper_base (by decide : 2 ≤ 2) (Nat.ne_of_gt hMpos)
  have hwide : d * F + (c + 1) * B ≤ k + xs.length / 3 := by
    have hdM : d ≤ M := by
      have : d ≤ Cdiv * d := Nat.le_mul_of_pos_left _ (by
        change 1 ≤ 16 * (k + 2)
        omega)
      exact this.trans hdle
    have hsum :
        d * F + (c + 1) * B + z + 3 ≤
          (1 + (c + 1) * 2 + 2 * binaryGapBound + 8 + 8) * M := by
      have h1 : d * F ≤ M := by
        simpa [F] using hdM
      have h2 : (c + 1) * B ≤ (c + 1) * 2 * M := by
        have := Nat.mul_le_mul_left (c + 1) hBmul
        simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
      have h3 : z ≤ 2 * M + 2 * k := by
        have : 2 * d ≤ 2 * M := Nat.mul_le_mul_left _ hdM
        change 2 * d + 2 * k ≤ 2 * M + 2 * k
        omega
      have h4 : 2 * k ≤ 2 * k * M := Nat.le_mul_of_pos_right _ hMpos
      have hleft :
          d * F + (c + 1) * B + z + 3 ≤
            M + (c + 1) * 2 * M + (2 * M + 2 * k) + 3 := by
        omega
      have hright :
          M + (c + 1) * 2 * M + (2 * M + 2 * k) + 3 ≤
            (1 + (c + 1) * 2 + 2 * binaryGapBound + 8 + 8) * M := by
        have hexpand :
            (1 + (c + 1) * 2 + 2 * binaryGapBound + 8 + 8) * M =
              M + (c + 1) * 2 * M + 2 * binaryGapBound * M + 8 * M + 8 * M := by
          ring
        rw [hexpand]
        have hkM : 2 * k ≤ 2 * binaryGapBound * M := by
          simpa [k] using h4
        omega
      exact hleft.trans hright
    have hthird : (1 + (c + 1) * 2 + 2 * binaryGapBound + 8 + 8) * M ≤ D / 3 := by
      have hA : A * M / 6 = (1 + (c + 1) * 2 + 2 * binaryGapBound + 8 + 8) * M := by
        change binaryWidthFactor c * M / 6 = _
        unfold binaryWidthFactor
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]
      have : A * M / 6 ≤ D / 6 := Nat.div_le_div_right (Nat.le_of_lt hDgt)
      have : D / 6 ≤ D / 3 := Nat.div_le_div_left (by decide) (by decide)
      omega
    have hzD : z ≤ D := by omega
    have hsub : D / 3 - z - 1 ≤ (D - z) / 3 := by omega
    have hxs : (D - z) / 3 = xs.length / 3 := by
      have : D - z = xs.length := by omega
      rw [this]
    have : d * F + (c + 1) * B ≤ xs.length / 3 := by
      have hsumD : d * F + (c + 1) * B + z + 1 ≤ D / 3 := by
        have : d * F + (c + 1) * B + z + 3 ≤ D / 3 :=
          hsum.trans hthird
        omega
      have hsub1 : d * F + (c + 1) * B ≤ D / 3 - (z + 1) :=
        Nat.le_sub_of_add_le (by simpa [Nat.add_assoc] using hsumD)
      have hassoc : D / 3 - (z + 1) = D / 3 - z - 1 :=
        Nat.sub_add_eq (D / 3) z 1
      exact (hsub1.trans_eq hassoc).trans (hsub.trans_eq hxs)
    exact this.trans (Nat.le_add_left _ _)
  let cutoff := L + d * F
  let a0 := cutoff / B + 1
  let a := c * ((a0 + c - 1) / c)
  let r := M + B * a
  have ha0 : a0 ≤ a := by
    let n := a0 + c - 1
    have hdiv : n % c + c * (n / c) = n := Nat.mod_add_div n c
    have hmod : n % c < c := Nat.mod_lt n hc
    have hge : a0 ≤ c * (n / c) := by
      have hrem : n % c ≤ c - 1 := Nat.le_pred_of_lt hmod
      have hn : n = a0 + (c - 1) := Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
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
    have hbase : cutoff ≤ M + B * a0 := by
      have hmodB : cutoff % B < B := Nat.mod_lt cutoff hBpos
      have hlt : cutoff < B * a0 := by
        change cutoff < B * (cutoff / B + 1)
        have heq : cutoff % B + B * (cutoff / B) = cutoff := Nat.mod_add_div cutoff B
        have : cutoff < cutoff % B + B * (cutoff / B) + (B - cutoff % B) := by omega
        have : cutoff % B + B * (cutoff / B) + (B - cutoff % B) =
            B * (cutoff / B) + B := by omega
        have : B * (cutoff / B) + B = B * (cutoff / B + 1) := by ring
        omega
      exact Nat.le_of_lt (hlt.trans_le (Nat.le_add_left _ _))
    have : M + B * a0 ≤ M + B * a := by
      have := Nat.mul_le_mul_left B ha0
      omega
    exact hbase.trans this
  have hr₂ : r ≤ cutoff + B * (c + 1) := by
    have h1 : r ≤ M + B * (a0 + c - 1) := by
      have := Nat.mul_le_mul_left B ha_le
      omega
    have h2 : B * a0 ≤ cutoff + B := by
      have : B * (cutoff / B) ≤ cutoff := Nat.mul_div_le cutoff B
      change B * (cutoff / B + 1) ≤ cutoff + B
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h3 : M + B * (a0 + c - 1) ≤ cutoff + B + M + B * (c - 1) := by
      have heq : B * (a0 + c - 1) = B * a0 + B * (c - 1) := by
        have hsplit : a0 + c - 1 = a0 + (c - 1) :=
          Nat.add_sub_assoc (Nat.succ_le_of_lt hc) a0
        rw [hsplit, Nat.mul_add]
      calc
        M + B * (a0 + c - 1) = M + (B * a0 + B * (c - 1)) := by rw [heq]
        _ = M + B * a0 + B * (c - 1) := by rw [Nat.add_assoc]
        _ ≤ M + (cutoff + B) + B * (c - 1) :=
          Nat.add_le_add_right (Nat.add_le_add_left h2 M) _
        _ = cutoff + B + M + B * (c - 1) := by ac_rfl
    have h4 : cutoff + B + M + B * (c - 1) ≤ cutoff + B * (c + 1) := by
      have : B * (c + 1) = B * (c - 1) + B + B := by
        have : c + 1 = (c - 1) + 2 := by omega
        rw [this, Nat.mul_add]
        ring
      omega
    exact h1.trans (h3.trans h4)
  have hLbound : L ≤ D * 8 := by
    have hL' : L ≤ (2 * k + xs.length) * 8 := hL
    have hlen' : 2 * k + xs.length ≤ D := by omega
    exact hL'.trans (Nat.mul_le_mul_right _ hlen')
  have hrD : r ≤ D * 8 + (c + 2) * B := by
    have hcut : cutoff ≤ D * 8 + d * F := by
      change L + d * F ≤ D * 8 + d * F
      exact Nat.add_le_add_right hLbound _
    have hrle : r ≤ D * 8 + d * F + B * (c + 1) :=
      hr₂.trans (Nat.add_le_add_right hcut _)
    have hdf : d * F ≤ B := by
      have hdF : d * F = d := by simp [F]
      have hdC : d ≤ Cdig * d := Nat.le_mul_of_pos_left _ (by
        change 1 ≤ 8 + c + 3
        omega)
      exact hdF.trans_le (hdC.trans (hdig.trans (Nat.le_of_lt hMB)))
    have hmul : B * (c + 1) = (c + 1) * B := Nat.mul_comm _ _
    have : r ≤ D * 8 + B + (c + 1) * B := by
      have : D * 8 + d * F + B * (c + 1) ≤ D * 8 + B + (c + 1) * B := by
        rw [← hmul]
        exact Nat.add_le_add_right (Nat.add_le_add_left hdf _) _
      exact hrle.trans this
    have hcomb : B + (c + 1) * B = (c + 2) * B := by ring
    simpa [hcomb, Nat.add_assoc] using this
  have hcoeff : d * 8 + c + 2 ≤ B := by
    have hle : d * 8 + c + 2 ≤ M := by
      have hsmall : c + 2 ≤ (c + 3) * d := by
        have : c + 2 ≤ (c + 3) * 1 := by omega
        exact this.trans (Nat.mul_le_mul_left _ hdpos)
      have hgap : c + 2 ≤ (Cdig - 8) * d := by
        have hsub : Cdig - 8 = c + 3 := by
          change 8 + c + 3 - 8 = c + 3
          omega
        rw [hsub]
        exact hsmall
      have hCge : 8 ≤ Cdig := by
        change 8 ≤ 8 + c + 3
        omega
      have hsplit : d * 8 + (Cdig - 8) * d = Cdig * d := by
        have : d * 8 + (Cdig - 8) * d = d * (8 + (Cdig - 8)) := by ring
        rw [this, Nat.add_sub_of_le hCge, Nat.mul_comm]
      have : d * 8 + c + 2 ≤ d * 8 + (Cdig - 8) * d :=
        Nat.add_le_add_left hgap _
      exact this.trans (hsplit.trans_le hdig)
    exact hle.trans (Nat.le_of_lt hMB)
  have hrB : r < B * B := by
    have hDB : D ≤ d * B :=
      hDle.trans (Nat.mul_le_mul_left d (Nat.le_of_lt hMB))
    have hrle : r ≤ d * B * 8 + (c + 2) * B :=
      hrD.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hDB) _)
    have heq : d * B * 8 + (c + 2) * B = B * (d * 8 + (c + 2)) := by ring
    have hle : r ≤ B * (d * 8 + c + 2) := by
      rw [heq] at hrle
      simpa [Nat.add_assoc] using hrle
    have hrleBB : r ≤ B * B := hle.trans (Nat.mul_le_mul_left B hcoeff)
    have hrne : r ≠ B * B := by
      intro heq
      have hdiv : B ∣ M := by
        have : M = B * B - B * a := by omega
        have : M = B * (B - a) := by
          rw [this, Nat.mul_sub_left_distrib]
        exact ⟨B - a, this⟩
      have : B ≤ M := Nat.le_of_dvd hMpos hdiv
      omega
    exact lt_of_le_of_ne hrleBB hrne
  have ha : a < B := by
    by_contra! hab
    have hprod := Nat.mul_le_mul_left B hab
    have hsum : B * a ≤ r := by
      change B * a ≤ M + B * a
      omega
    have : B * B ≤ r := hprod.trans hsum
    omega
  let suffix := Nat.digitsAppend 2 d a
  obtain ⟨S, hS, hSbound⟩ := base_singleton_partition_bound (by decide : 2 ≤ 2) suffix
    (fun i hi => Nat.lt_of_mem_digitsAppend hb1 d i hi)
  have hslen : suffix.length = d := Nat.length_digitsAppend hb1 d ha
  rw [hslen] at hSbound
  have hSle : S ≤ d * F := by
    simpa [F] using hSbound
  have hSr : S ≤ r := hSle.trans (le_trans (Nat.le_add_left _ _) hr₁)
  have hlow : L ≤ r - S := by
    have : L + S ≤ cutoff := by
      change L + S ≤ L + d * F
      omega
    omega
  have hhigh : r - S ≤ L + (k + xs.length / 3) := by
    have : r ≤ cutoff + B * (c + 1) := hr₂
    have : cutoff + B * (c + 1) ≤ L + d * F + (c + 1) * B := by
      change L + d * F + B * (c + 1) ≤ L + d * F + (c + 1) * B
      rw [Nat.mul_comm B]
    have : d * F + (c + 1) * B ≤ k + xs.length / 3 := hwide
    omega
  have hprefix := hcover (r - S) hlow hhigh
  obtain ⟨tail, htail, hblocks, hcost⟩ := hS.append hprefix
  have hdigs :
      Nat.digits 2 M ++ suffix ++ (List.replicate (2 * k) 0 ++ xs) =
        Nat.digits 2 (Nat.factorial M + r) := by
    let y := 2 ^ (2 * k) * x
    have hy : 0 < y := Nat.mul_pos (pow_pos (by decide) _) hxpos
    have hyD := Nat.digits_base_pow_mul (b := 2) (k := 2 * k) hb1 hxpos
    have hay : 0 < a + B * y := Nat.add_pos_right _ (Nat.mul_pos hBpos hy)
    rw [List.append_assoc, ← hyD]
    change Nat.digits 2 M ++ (suffix ++ Nat.digits 2 y) = _
    rw [padded_append_base hb1 ha hy]
    have hpad : Nat.digitsAppend 2 d M = Nat.digits 2 M := by
      simp [Nat.digitsAppend, d]
    rw [← hpad, padded_append_base hb1 hMB hay]
    congr 1
    have harg : M + 2 ^ d * (a + B * y) = Nat.factorial M + r := by
      change M + B * (a + B * y) = Nat.factorial M + (M + B * a)
      rw [hx]
      change M + B * (a + B * (2 ^ (2 * k) * x)) =
        2 ^ (2 * d + 2 * k) * x + (M + B * a)
      have hpow : B * (B * (2 ^ (2 * k) * x)) = 2 ^ (2 * d + 2 * k) * x := by
        change 2 ^ d * (2 ^ d * (2 ^ (2 * k) * x)) = 2 ^ (2 * d + 2 * k) * x
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← pow_add, ← pow_add]
        congr 2
        omega
      have hmul : B * (a + B * (2 ^ (2 * k) * x)) =
          B * a + 2 ^ (2 * d + 2 * k) * x := by
        rw [Nat.mul_add, hpow]
      rw [hmul]
      omega
    rw [harg]
  have hrmod : r % c = M % c := by
    have hBa : c ∣ B * a := dvd_mul_of_dvd_right ha_mul _
    have : (M + B * a) % c = M % c := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hBa, Nat.add_zero, Nat.mod_mod]
    simpa [r] using this
  refine ⟨r, tail, hrmod, ?_, hblocks, ?_⟩
  · simpa only [List.flatten_cons, htail, List.append_assoc] using hdigs
  · simp only [baseCost, List.map_cons, List.sum_cons, Nat.ofDigits_digits] at hcost ⊢
    omega

/-- Binary factorial solutions in a residue class are unbounded. -/
theorem exists_binary_residue_above {c ρ bound : ℕ} (hc : 0 < c) :
    ∃ n > bound, ∃ ds, IsRadixFactorion (2 : ℤ) n ds ∧ n % c = ρ % c := by
  let t := binaryConstructionThreshold c + bound + 1
  let M := c * t + ρ % c
  have hM : binaryConstructionThreshold c ≤ M := by
    have : t ≤ M := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    omega
  obtain ⟨r, tail, hmod, hflat, hblocks, hcost⟩ := constructBinary hc hM
  have hMpos : 0 < M := by
    have : c + 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
    omega
  have hn : 0 < Nat.factorial M + r := Nat.add_pos_left (Nat.factorial_pos _) _
  have hsol := isRadixFactorion_of_basePartition (by decide : 2 ≤ 2) hn hMpos hflat hblocks hcost
  have hc_le : c ≤ M := by
    have : c + 1 ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM)
    omega
  have hdiv : c ∣ Nat.factorial M := Nat.dvd_factorial (by omega) hc_le
  have hNmod : (Nat.factorial M + r) % c = M % c := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.zero_add, Nat.mod_mod, hmod]
  have hbound : bound < Nat.factorial M + r := by
    have htM : t ≤ M := by
      have : t ≤ c * t := Nat.le_mul_of_pos_left _ hc
      omega
    have : bound < M := by omega
    have : M ≤ Nat.factorial M := Nat.self_le_factorial M
    omega
  refine ⟨Nat.factorial M + r, hbound, Nat.digits 2 (Nat.factorial M + r), hsol, ?_⟩
  have hMρ : M % c = ρ % c := by
    change (c * t + ρ % c) % c = ρ % c
    rw [Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (Nat.mod_lt ρ hc)]
  rw [hNmod, hMρ]

/-- Every residue class contains infinitely many binary factorial solutions. -/
theorem binary_residue_classes_infinite {c ρ : ℕ} (hc : 0 < c) :
    {n : ℕ | (∃ ds, IsRadixFactorion (2 : ℤ) n ds) ∧ n % c = ρ % c}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨bound, hbound⟩
  obtain ⟨n, hn, ds, hsol, hmod⟩ := exists_binary_residue_above (ρ := ρ) (bound := bound) hc
  exact (not_le_of_gt hn) (hbound ⟨⟨ds, hsol⟩, hmod⟩)

end RadixFactorion
