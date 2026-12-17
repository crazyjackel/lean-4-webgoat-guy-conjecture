import Project.Workspace.Edge.Link
import Project.Workspace.SingleBlock.Basic
import Project.Workspace.Common.Reversal
import Project.Workspace.Common.Modular
import Project.Workspace.LeadingLargest.LeadingPart
import Project.Workspace.TrailingLargest.Basic

/-!
# Leading-smallest and trailing-smallest witnesses

A smallest edge block has minimal factorial. When that value is at least `2`,
every block value is at least the edge value. The mixed class of witnesses that
are leading-largest and trailing-smallest is the comparison class for that
constraint.
-/

namespace A182478

/-- The leading block has minimal factorial among the blocks. -/
def LeadingIsSmallest (bs : List (List ℕ)) : Prop :=
  match bs with
  | [] => False
  | b :: rest => ∀ c ∈ rest, blockFactorial b ≤ blockFactorial c

/-- The trailing block has minimal factorial among the blocks. -/
def TrailingIsSmallest (bs : List (List ℕ)) : Prop :=
  match bs.reverse with
  | [] => False
  | b :: rest => ∀ c ∈ rest, blockFactorial b ≤ blockFactorial c

def LeadingSmallestMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ LeadingIsSmallest bs }

def TrailingSmallestMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ TrailingIsSmallest bs }

/-- Members with a leading-smallest witness whose leading block value is `S`. -/
def LeadingSmallestWithValue (S : ℕ) : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsSmallest (b :: rest) ∧
      blockValue b = S }

/-- Members with a trailing-smallest witness whose trailing block value is `T`. -/
def TrailingSmallestWithValue (T : ℕ) : Set ℕ :=
  { n | ∃ init b,
      IsTruncation n (init ++ [b]) ∧
      truncationSum (init ++ [b]) = n ∧
      TrailingIsSmallest (init ++ [b]) ∧
      blockValue b = T }

/-- Members with one witness that is leading-largest and trailing-smallest. -/
def LeadingLargestTrailingSmallestMembers : Set ℕ :=
  { n | ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧
      LeadingIsLargest bs ∧ TrailingIsSmallest bs }

def LeadingLargestTrailingSmallestFinite : Prop :=
  LeadingLargestTrailingSmallestMembers.Finite

/-- Mixed witnesses whose leading block value is `M`. -/
def LeadingLargestTrailingSmallestWithValue (M : ℕ) : Set ℕ :=
  { n | ∃ b rest,
      IsTruncation n (b :: rest) ∧
      truncationSum (b :: rest) = n ∧
      LeadingIsLargest (b :: rest) ∧
      TrailingIsSmallest (b :: rest) ∧
      blockValue b = M }

/-- The leading value of a leading-largest trailing-smallest witness is bounded. -/
def LeadingLargestTrailingSmallestValueBounded : Prop :=
  ∃ B : ℕ, ∀ M : ℕ,
    (LeadingLargestTrailingSmallestWithValue M).Nonempty → M ≤ B

/-- Members that are leading-largest and trailing-smallest, possibly by different witnesses. -/
def LeadingLargestAndTrailingSmallestMembers : Set ℕ :=
  LeadingLargestMembers ∩ TrailingSmallestMembers

theorem leadingLargestTrailingSmallest_subset_intersection :
    LeadingLargestTrailingSmallestMembers ⊆
      LeadingLargestAndTrailingSmallestMembers := by
  intro n hn
  obtain ⟨bs, hT, hS, hL, hSm⟩ := hn
  exact ⟨⟨bs, hT, hS, hL⟩, ⟨bs, hT, hS, hSm⟩⟩

theorem trailingIsSmallest_iff {init : List (List ℕ)} {b : List ℕ} :
    TrailingIsSmallest (init ++ [b]) ↔
      ∀ c ∈ init, blockFactorial b ≤ blockFactorial c := by
  have hrev : (init ++ [b]).reverse = b :: init.reverse := by
    simp
  constructor
  · intro h c hc
    have hc' : c ∈ init.reverse := by simpa using hc
    have h' := h
    unfold TrailingIsSmallest at h'
    rw [hrev] at h'
    exact h' c hc'
  · intro h
    unfold TrailingIsSmallest
    rw [hrev]
    intro c hc
    have hc' : c ∈ init := by simpa using hc
    exact h c hc'

theorem leadingIsSmallest_singleton (b : List ℕ) : LeadingIsSmallest [b] := by
  intro c hc
  simp at hc

theorem trailingIsSmallest_singleton (b : List ℕ) : TrailingIsSmallest [b] := by
  intro c hc
  simp at hc

theorem leadingIsLargest_singleton_smallest (b : List ℕ) :
    LeadingIsLargest [b] ∧ LeadingIsSmallest [b] ∧
      TrailingIsLargest [b] ∧ TrailingIsSmallest [b] := by
  refine ⟨?_, leadingIsSmallest_singleton b, ?_, trailingIsSmallest_singleton b⟩
  · intro c hc
    simp at hc
  · intro c hc
    simp at hc

theorem singleBlock_mem_leadingLargestTrailingSmallest {n : ℕ}
    (hn : n ∈ SingleBlockMembers) :
    n ∈ LeadingLargestTrailingSmallestMembers := by
  obtain ⟨b, hT, hS⟩ := hn
  have hboth := leadingIsLargest_singleton_smallest b
  exact ⟨[b], hT, hS, hboth.1, hboth.2.2.2⟩

theorem singleBlock_leadingLargestTrailingSmallest_eq_one_or_two {n : ℕ}
    (hn : n ∈ SingleBlockMembers) :
    n ∈ LeadingLargestTrailingSmallestMembers ∧ (n = 1 ∨ n = 2) :=
  ⟨singleBlock_mem_leadingLargestTrailingSmallest hn, singleBlock_eq_one_or_two hn⟩

theorem leadingIsSmallest_two_block_iff {b c : List ℕ} :
    LeadingIsSmallest [b, c] ↔ blockFactorial b ≤ blockFactorial c := by
  constructor
  · intro h
    exact h c (by simp)
  · intro hle c' hc'
    have : c' = c := by simpa using hc'
    subst this
    exact hle

theorem trailingIsSmallest_two_block_iff {b c : List ℕ} :
    TrailingIsSmallest [b, c] ↔ blockFactorial c ≤ blockFactorial b := by
  constructor
  · intro h
    have h' := h
    unfold TrailingIsSmallest at h'
    have hrev : [b, c].reverse = c :: [b] := by simp
    rw [hrev] at h'
    exact h' b (by simp)
  · intro hle
    unfold TrailingIsSmallest
    have hrev : [b, c].reverse = c :: [b] := by simp
    rw [hrev]
    intro c' hc'
    have : c' = b := by simpa using hc'
    subst this
    exact hle

theorem trailingIsLargest_two_block_iff {b c : List ℕ} :
    TrailingIsLargest [b, c] ↔ blockFactorial b ≤ blockFactorial c := by
  constructor
  · intro h
    have h' := h
    unfold TrailingIsLargest at h'
    have hrev : [b, c].reverse = c :: [b] := by simp
    rw [hrev] at h'
    exact h' b (by simp)
  · intro hle
    unfold TrailingIsLargest
    have hrev : [b, c].reverse = c :: [b] := by simp
    rw [hrev]
    intro c' hc'
    have : c' = b := by simpa using hc'
    subst this
    exact hle

theorem leadingIsLargest_two_block_iff_smallest {b c : List ℕ} :
    LeadingIsLargest [b, c] ↔ blockFactorial c ≤ blockFactorial b := by
  constructor
  · intro h
    exact h c (by simp)
  · intro hle c' hc'
    have : c' = c := by simpa using hc'
    subst this
    exact hle

theorem leadingIsLargest_iff_trailingIsSmallest_two_block {b c : List ℕ} :
    LeadingIsLargest [b, c] ↔ TrailingIsSmallest [b, c] := by
  rw [leadingIsLargest_two_block_iff_smallest, trailingIsSmallest_two_block_iff]

theorem leadingIsSmallest_iff_trailingIsLargest_two_block {b c : List ℕ} :
    LeadingIsSmallest [b, c] ↔ TrailingIsLargest [b, c] := by
  rw [leadingIsSmallest_two_block_iff, trailingIsLargest_two_block_iff]

/-- For a smallest value at least `2`, a larger factorial forces a larger value. -/
theorem le_of_factorial_ge {a S : ℕ} (hS : 2 ≤ S)
    (h : Nat.factorial S ≤ Nat.factorial a) : S ≤ a := by
  by_contra hle
  have hlt : a < S := Nat.lt_of_not_ge hle
  have hfac : Nat.factorial a < Nat.factorial S := by
    by_cases ha : a = 0 ∨ a = 1
    · have : Nat.factorial a = 1 := by
        rcases ha with rfl | rfl <;> simp
      have : 2 ≤ Nat.factorial S := by
        have : Nat.factorial 2 ≤ Nat.factorial S := Nat.factorial_le hS
        simpa using this
      omega
    · have ha1 : 1 ≤ a := by omega
      have hpos : 0 < a := lt_of_lt_of_le (by decide : 0 < 1) ha1
      exact (Nat.factorial_lt hpos).mpr hlt
  exact Nat.not_le_of_gt hfac h

theorem leading_smallest_factorial_le {b c : List ℕ} {rest : List (List ℕ)}
    (hS : LeadingIsSmallest (b :: rest)) (hc : c ∈ b :: rest) :
    blockFactorial b ≤ blockFactorial c := by
  simp at hc
  rcases hc with rfl | hc
  · exact le_rfl
  · exact hS c hc

theorem blockValue_ge_of_leading_smallest {b c : List ℕ} {rest : List (List ℕ)}
    (hS : LeadingIsSmallest (b :: rest)) (hM : 2 ≤ blockValue b)
    (hc : c ∈ b :: rest) : blockValue b ≤ blockValue c := by
  have hfac : blockFactorial b ≤ blockFactorial c :=
    leading_smallest_factorial_le hS hc
  exact le_of_factorial_ge hM (by simpa [blockFactorial] using hfac)

theorem trailing_smallest_factorial_le {init : List (List ℕ)} {b c : List ℕ}
    (hS : TrailingIsSmallest (init ++ [b])) (hc : c ∈ init ++ [b]) :
    blockFactorial b ≤ blockFactorial c := by
  have hrest := (trailingIsSmallest_iff).mp hS
  simp at hc
  rcases hc with hc | rfl
  · exact hrest c hc
  · exact le_rfl

theorem blockValue_ge_of_trailing_smallest {init : List (List ℕ)} {b c : List ℕ}
    (hS : TrailingIsSmallest (init ++ [b])) (hT : 2 ≤ blockValue b)
    (hc : c ∈ init ++ [b]) : blockValue b ≤ blockValue c := by
  have hfac : blockFactorial b ≤ blockFactorial c :=
    trailing_smallest_factorial_le hS hc
  exact le_of_factorial_ge hT (by simpa [blockFactorial] using hfac)

theorem sum_map_ge_length_mul {α : Type*} (l : List α) (f : α → ℕ) (F : ℕ)
    (h : ∀ a ∈ l, F ≤ f a) : l.length * F ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha : F ≤ f a := h a (by simp)
    have hrest : ∀ x ∈ rest, F ≤ f x := fun x hx => h x (by simp [hx])
    have ih' := ih hrest
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hsum : rest.length * F + F ≤ (rest.map f).sum + f a :=
      Nat.add_le_add ih' ha
    have hleft : (rest.length + 1) * F = rest.length * F + F := by
      rw [Nat.succ_mul, Nat.add_comm]
    have hright : (rest.map f).sum + f a = f a + (rest.map f).sum :=
      Nat.add_comm _ _
    rw [hleft]
    exact le_trans hsum (le_of_eq hright)

theorem leading_smallest_sum_ge {n S : ℕ} {b : List ℕ} {rest : List (List ℕ)}
    (hSum : truncationSum (b :: rest) = n)
    (hS : LeadingIsSmallest (b :: rest))
    (hval : blockValue b = S) :
    (b :: rest).length * Nat.factorial S ≤ n := by
  have hle : ∀ c ∈ b :: rest, Nat.factorial S ≤ blockFactorial c := by
    intro c hc
    have := leading_smallest_factorial_le hS hc
    simpa [blockFactorial, hval] using this
  have hsum :=
    sum_map_ge_length_mul (b :: rest) blockFactorial (Nat.factorial S) hle
  have hmap : ((b :: rest).map blockFactorial).sum = truncationSum (b :: rest) :=
    rfl
  rw [hmap, hSum] at hsum
  exact hsum

theorem trailing_smallest_sum_ge {n T : ℕ} {init : List (List ℕ)} {b : List ℕ}
    (hSum : truncationSum (init ++ [b]) = n)
    (hS : TrailingIsSmallest (init ++ [b]))
    (hval : blockValue b = T) :
    (init ++ [b]).length * Nat.factorial T ≤ n := by
  have hle : ∀ c ∈ init ++ [b], Nat.factorial T ≤ blockFactorial c := by
    intro c hc
    have := trailing_smallest_factorial_le hS hc
    simpa [blockFactorial, hval] using this
  have hsum :=
    sum_map_ge_length_mul (init ++ [b]) blockFactorial (Nat.factorial T) hle
  have hmap : ((init ++ [b]).map blockFactorial).sum = truncationSum (init ++ [b]) :=
    rfl
  rw [hmap, hSum] at hsum
  exact hsum

theorem leadingIsSmallest_of_value_le_one {b : List ℕ} {rest : List (List ℕ)}
    (h : blockValue b ≤ 1) : LeadingIsSmallest (b :: rest) := by
  intro c _hc
  have hfac : Nat.factorial (blockValue b) = 1 := by
    have hcases : blockValue b = 0 ∨ blockValue b = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  have : 1 ≤ Nat.factorial (blockValue c) :=
    Nat.succ_le_of_lt (Nat.factorial_pos _)
  simpa [blockFactorial, hfac] using this

theorem trailingIsSmallest_of_value_le_one {init : List (List ℕ)} {b : List ℕ}
    (h : blockValue b ≤ 1) : TrailingIsSmallest (init ++ [b]) := by
  refine (trailingIsSmallest_iff).mpr ?_
  intro c _hc
  have hfac : Nat.factorial (blockValue b) = 1 := by
    have hcases : blockValue b = 0 ∨ blockValue b = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  have : 1 ≤ Nat.factorial (blockValue c) :=
    Nat.succ_le_of_lt (Nat.factorial_pos _)
  simpa [blockFactorial, hfac] using this

theorem blockValue_ge_two_of_leading_smallest {b c : List ℕ}
    {rest : List (List ℕ)}
    (hS : LeadingIsSmallest (b :: rest)) (hM : 2 ≤ blockValue b)
    (hc : c ∈ b :: rest) : 2 ≤ blockValue c :=
  le_trans hM (blockValue_ge_of_leading_smallest hS hM hc)

theorem blockValue_ne_zero_or_one_of_leading_smallest {b c : List ℕ}
    {rest : List (List ℕ)}
    (hS : LeadingIsSmallest (b :: rest)) (hM : 2 ≤ blockValue b)
    (hc : c ∈ b :: rest) : blockValue c ≠ 0 ∧ blockValue c ≠ 1 := by
  have hge : 2 ≤ blockValue c :=
    blockValue_ge_two_of_leading_smallest hS hM hc
  omega

theorem ne_zero_of_truncation {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) : n ≠ 0 := by
  intro hz
  have hne : bs ≠ [] := hT.1
  have hflat : bs.flatten = decimalDigits n := hT.2.2
  have hnonempty : bs.flatten ≠ [] := by
    obtain ⟨b, rest, hbs⟩ := List.exists_cons_of_ne_nil hne
    have hbne : b ≠ [] := (hT.2.1 b (by simp [hbs])).1
    subst hbs
    intro hnil
    have : b ++ rest.flatten = [] := by simpa using hnil
    exact hbne (List.append_eq_nil_iff.mp this).1
  have hdigits : decimalDigits n = [] := by
    subst hz
    simp [decimalDigits, Nat.digits_zero]
  exact hnonempty (hflat.trans hdigits)

theorem mixed_blockValue_bounds {b c : List ℕ} {rest : List (List ℕ)}
    (hL : LeadingIsLargest (b :: rest))
    (hSm : TrailingIsSmallest (b :: rest))
    (hM : 2 ≤ blockValue b)
    (hne : b :: rest ≠ [])
    (hT : 2 ≤ blockValue ((b :: rest).getLast hne))
    (hc : c ∈ b :: rest) :
    blockValue ((b :: rest).getLast hne) ≤ blockValue c ∧
      blockValue c ≤ blockValue b := by
  have hlastMem : (b :: rest).getLast hne ∈ b :: rest := List.getLast_mem hne
  have hsplit : (b :: rest).dropLast ++ [(b :: rest).getLast hne] = b :: rest :=
    List.dropLast_append_getLast hne
  have hSm' :
      TrailingIsSmallest
        ((b :: rest).dropLast ++ [(b :: rest).getLast hne]) := by
    simpa [hsplit] using hSm
  have hc' : c ∈ (b :: rest).dropLast ++ [(b :: rest).getLast hne] := by
    simpa [hsplit] using hc
  constructor
  · exact blockValue_ge_of_trailing_smallest hSm' hT hc'
  · exact blockValue_le_of_leading_largest hL hM hc

theorem mixed_trailing_value_le_leading {b : List ℕ} {rest : List (List ℕ)}
    (hL : LeadingIsLargest (b :: rest))
    (hSm : TrailingIsSmallest (b :: rest))
    (hM : 2 ≤ blockValue b)
    (hne : b :: rest ≠ [])
    (hT : 2 ≤ blockValue ((b :: rest).getLast hne)) :
    blockValue ((b :: rest).getLast hne) ≤ blockValue b := by
  have hlastMem : (b :: rest).getLast hne ∈ b :: rest := List.getLast_mem hne
  exact (mixed_blockValue_bounds hL hSm hM hne hT hlastMem).2

theorem remainderSum_eq_zero_of_forall_eq {bs : List (List ℕ)} {M : ℕ}
    (h : ∀ c ∈ bs, blockValue c = M) : remainderSum bs M = 0 := by
  have hfilter : bs.filter (fun b => decide (blockValue b ≠ M)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    simp [h c hc]
  have hdef :
      remainderSum bs M =
        ((bs.filter fun b => decide (blockValue b ≠ M)).map
          blockFactorial).sum :=
    rfl
  rw [hdef, hfilter]
  simp

theorem mixed_equal_value_leading_le_four {n M : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hTrunc : IsTruncation n (b :: rest))
    (hSum : truncationSum (b :: rest) = n)
    (hL : LeadingIsLargest (b :: rest))
    (hSm : TrailingIsSmallest (b :: rest))
    (hval : blockValue b = M)
    (hM : 2 ≤ M)
    (hne : b :: rest ≠ [])
    (heq : blockValue ((b :: rest).getLast hne) = M) :
    M ≤ 4 := by
  have hn : n ≠ 0 := ne_zero_of_truncation hTrunc
  have hT : 2 ≤ blockValue ((b :: rest).getLast hne) := by
    simpa [heq] using hM
  have hall : ∀ c ∈ b :: rest, blockValue c = M := by
    intro c hc
    have hb := mixed_blockValue_bounds hL hSm (by simpa [hval] using hM) hne hT hc
    have hle : blockValue c ≤ M := by simpa [hval] using hb.2
    have hge : M ≤ blockValue c := by simpa [heq] using hb.1
    exact le_antisymm hle hge
  have hz : remainderSum (b :: rest) M = 0 :=
    remainderSum_eq_zero_of_forall_eq hall
  exact remainder_zero_leading_value_le_four hTrunc hSum hn hval hz

theorem ten_pow_dvd_truncationSum {bs : List (List ℕ)} {d : ℕ}
    (h : ∀ c ∈ bs, 5 * d ≤ blockValue c) :
    10 ^ d ∣ truncationSum bs := by
  induction bs with
  | nil => simp [truncationSum]
  | cons c rest ih =>
    have hc : 10 ^ d ∣ blockFactorial c := by
      simpa [blockFactorial] using
        ten_pow_dvd_factorial_of_mul_le (h c (by simp))
    have hrest : ∀ x ∈ rest, 5 * d ≤ blockValue x :=
      fun x hx => h x (by simp [hx])
    have := Nat.dvd_add hc (ih hrest)
    simpa [truncationSum] using this

theorem ten_pow_dvd_of_trailing_smallest {n T d : ℕ} {init : List (List ℕ)}
    {b : List ℕ}
    (hSum : truncationSum (init ++ [b]) = n)
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hval : blockValue b = T)
    (hT : 2 ≤ T)
    (hd : 5 * d ≤ T) :
    10 ^ d ∣ n := by
  have hall : ∀ c ∈ init ++ [b], 5 * d ≤ blockValue c := by
    intro c hc
    have hge : T ≤ blockValue c := by
      have := blockValue_ge_of_trailing_smallest hSm (by simpa [hval] using hT) hc
      simpa [hval] using this
    exact le_trans hd hge
  have := ten_pow_dvd_truncationSum hall
  simpa [hSum] using this

theorem ten_pow_dvd_of_leading_smallest {n S d : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hSum : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest))
    (hval : blockValue b = S)
    (hS : 2 ≤ S)
    (hd : 5 * d ≤ S) :
    10 ^ d ∣ n := by
  have hall : ∀ c ∈ b :: rest, 5 * d ≤ blockValue c := by
    intro c hc
    have hge : S ≤ blockValue c := by
      have := blockValue_ge_of_leading_smallest hSm (by simpa [hval] using hS) hc
      simpa [hval] using this
    exact le_trans hd hge
  have := ten_pow_dvd_truncationSum hall
  simpa [hSum] using this

theorem last_length_le_digitLength {n : ℕ} {bs : List (List ℕ)}
    (hT : IsTruncation n bs) (hne : bs ≠ []) :
    (bs.getLast hne).length ≤ digitLength n := by
  have hsuf := last_block_suffix hT hne
  have hlenEq :
      (bs.getLast hne).length =
        ((decimalDigits n).drop
          ((decimalDigits n).length - (bs.getLast hne).length)).length := by
    simp [hsuf]
  have hleDrop :
      ((decimalDigits n).drop
        ((decimalDigits n).length - (bs.getLast hne).length)).length ≤
        (decimalDigits n).length := by
    simp [List.length_drop]
  have : (bs.getLast hne).length ≤ (decimalDigits n).length := by omega
  simpa [digitLength] using this

theorem trailing_block_zero_of_short {n d : ℕ} {bs : List (List ℕ)}
    (hTrunc : IsTruncation n bs) (hne : bs ≠ [])
    (hn : n ≠ 0)
    (hdvd : 10 ^ d ∣ n)
    (hlen : (bs.getLast hne).length ≤ d) :
    blockValue (bs.getLast hne) = 0 := by
  have hmod : n % 10 ^ d = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlenD : (bs.getLast hne).length ≤ digitLength n :=
    last_length_le_digitLength hTrunc hne
  have hdD : d ≤ digitLength n := by
    by_contra hgt
    have hlt : digitLength n < d := Nat.lt_of_not_ge hgt
    have hnlt : n < 10 ^ digitLength n := lt_pow_digitLength n
    have hpow : 10 ^ digitLength n ≤ 10 ^ d :=
      Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_of_lt hlt)
    have hnsmall : n < 10 ^ d := lt_of_lt_of_le hnlt hpow
    have : n = 0 := by
      have := Nat.mod_eq_of_lt hnsmall
      omega
    exact hn this
  have hzero := last_digits_zero_of_mod_eq_zero hn hdD hmod
  have hdrop :
      (decimalDigits n).drop
          (digitLength n - (bs.getLast hne).length) =
        bs.getLast hne := by
    simpa [digitLength] using last_block_suffix hTrunc hne
  have hsub : ∀ x ∈ bs.getLast hne, x = 0 := by
    intro x hx
    have hxLast :
        x ∈ (decimalDigits n).drop
          (digitLength n - (bs.getLast hne).length) := by
      simpa [hdrop] using hx
    have hdropEq :
        (decimalDigits n).drop
            (digitLength n - (bs.getLast hne).length) =
          ((decimalDigits n).drop (digitLength n - d)).drop
            (d - (bs.getLast hne).length) := by
      rw [List.drop_drop]
      congr 1
      omega
    have hxmem :
        x ∈ (decimalDigits n).drop (digitLength n - d) := by
      have : x ∈ ((decimalDigits n).drop (digitLength n - d)).drop
          (d - (bs.getLast hne).length) := by
        simpa [hdropEq] using hxLast
      exact List.mem_of_mem_drop this
    exact hzero x hxmem
  exact blockValue_eq_zero_of_forall_zero hsub

theorem trailing_block_dvd_of_long {n d : ℕ} {bs : List (List ℕ)}
    (hTrunc : IsTruncation n bs) (hne : bs ≠ [])
    (hn : n ≠ 0)
    (hdvd : 10 ^ d ∣ n)
    (hlen : d ≤ (bs.getLast hne).length) :
    10 ^ d ∣ blockValue (bs.getLast hne) := by
  have hmod : n % 10 ^ d = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hlenD : (bs.getLast hne).length ≤ digitLength n :=
    last_length_le_digitLength hTrunc hne
  have hdD : d ≤ digitLength n := le_trans hlen hlenD
  have hzero := last_digits_zero_of_mod_eq_zero hn hdD hmod
  have hdrop :
      (decimalDigits n).drop
          (digitLength n - (bs.getLast hne).length) =
        bs.getLast hne := by
    simpa [digitLength] using last_block_suffix hTrunc hne
  have hsuffixZero :
      ∀ x ∈ (bs.getLast hne).drop ((bs.getLast hne).length - d), x = 0 := by
    intro x hx
    have hlastDrop :
        (bs.getLast hne).drop ((bs.getLast hne).length - d) =
          (decimalDigits n).drop (digitLength n - d) := by
      calc
        (bs.getLast hne).drop ((bs.getLast hne).length - d)
            = ((decimalDigits n).drop
                (digitLength n - (bs.getLast hne).length)).drop
                ((bs.getLast hne).length - d) := by
              rw [hdrop]
        _ = (decimalDigits n).drop
              (digitLength n - (bs.getLast hne).length +
                ((bs.getLast hne).length - d)) := by
              rw [List.drop_drop]
        _ = (decimalDigits n).drop (digitLength n - d) := by
              congr 1
              omega
    have hxmem : x ∈ (decimalDigits n).drop (digitLength n - d) := by
      simpa [hlastDrop] using hx
    exact hzero x hxmem
  have hmodLast :
      blockValue (bs.getLast hne) % 10 ^ d = 0 :=
    blockValue_mod_pow_eq_zero_of_suffix_zero hlen hsuffixZero
  exact Nat.dvd_of_mod_eq_zero hmodLast

theorem trailing_value_ne_zero_of_dvd_small {T d : ℕ}
    (hT : 5 ≤ T) (_hd : d = T / 5) (hdvd : 10 ^ d ∣ T)
    (hsmall : T < 10 ^ d) : False := by
  have : T = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsmall
  omega

theorem trailing_smallest_value_lt_five {n T : ℕ} {init : List (List ℕ)}
    {b : List ℕ}
    (hTrunc : IsTruncation n (init ++ [b]))
    (hSum : truncationSum (init ++ [b]) = n)
    (hSm : TrailingIsSmallest (init ++ [b]))
    (hval : blockValue b = T) :
    T ≤ 4 := by
  by_contra hgt
  have hT5 : 5 ≤ T := by omega
  have hT2 : 2 ≤ T := by omega
  have hn : n ≠ 0 := ne_zero_of_truncation hTrunc
  let d := T / 5
  have hd : 5 * d ≤ T := Nat.mul_div_le T 5
  have hdvdN : 10 ^ d ∣ n :=
    ten_pow_dvd_of_trailing_smallest hSum hSm hval hT2 hd
  have hne : init ++ [b] ≠ [] := by simp
  have hlast : (init ++ [b]).getLast hne = b := by
    simp
  by_cases hlen : b.length ≤ d
  · have hzero : blockValue ((init ++ [b]).getLast hne) = 0 :=
      trailing_block_zero_of_short hTrunc hne hn hdvdN (by simpa [hlast] using hlen)
    have : T = 0 := by simpa [hlast, hval] using hzero
    omega
  · have hlen' : d ≤ b.length := Nat.le_of_not_ge hlen
    have hdvdT : 10 ^ d ∣ T := by
      have := trailing_block_dvd_of_long hTrunc hne hn hdvdN
        (by simpa [hlast] using hlen')
      simpa [hlast, hval] using this
    by_cases hbig : 15 ≤ T
    · have hsmall : T < 10 ^ d := by
        simpa [d] using lt_ten_pow_div_five hbig
      exact trailing_value_ne_zero_of_dvd_small hT5 rfl hdvdT hsmall
    · have hle14 : T ≤ 14 := by omega
      by_cases hle9 : T ≤ 9
      · have hd1 : d = 1 := by
          have : T / 5 = 1 := by omega
          simpa [d] using this
        have hsmall : T < 10 ^ d := by
          simp [hd1]
          omega
        exact trailing_value_ne_zero_of_dvd_small hT5 rfl hdvdT hsmall
      · have hd2 : d = 2 := by
          have : T / 5 = 2 := by omega
          simpa [d] using this
        have hsmall : T < 10 ^ d := by
          simp [hd2]
          omega
        exact trailing_value_ne_zero_of_dvd_small hT5 rfl hdvdT hsmall

theorem mixed_trailing_value_le_four {n : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hTrunc : IsTruncation n (b :: rest))
    (hSum : truncationSum (b :: rest) = n)
    (hSm : TrailingIsSmallest (b :: rest))
    (hne : b :: rest ≠ []) :
    blockValue ((b :: rest).getLast hne) ≤ 4 := by
  have hsplit : (b :: rest).dropLast ++ [(b :: rest).getLast hne] = b :: rest :=
    List.dropLast_append_getLast hne
  have hTrunc' :
      IsTruncation n
        ((b :: rest).dropLast ++ [(b :: rest).getLast hne]) := by
    simpa [hsplit] using hTrunc
  have hSum' :
      truncationSum
        ((b :: rest).dropLast ++ [(b :: rest).getLast hne]) = n := by
    simpa [hsplit] using hSum
  have hSm' :
      TrailingIsSmallest
        ((b :: rest).dropLast ++ [(b :: rest).getLast hne]) := by
    simpa [hsplit] using hSm
  exact trailing_smallest_value_lt_five hTrunc' hSum' hSm' rfl

theorem leading_smallest_dvd_of_five_le {n S : ℕ} {b : List ℕ}
    {rest : List (List ℕ)}
    (hSum : truncationSum (b :: rest) = n)
    (hSm : LeadingIsSmallest (b :: rest))
    (hval : blockValue b = S)
    (hS : 5 ≤ S) :
    10 ^ (S / 5) ∣ n :=
  ten_pow_dvd_of_leading_smallest hSum hSm hval (by omega) (Nat.mul_div_le S 5)

theorem mem_leadingLargestTrailingSmallest_iff {n : ℕ} :
    n ∈ LeadingLargestTrailingSmallestMembers ↔
      ∃ M, n ∈ LeadingLargestTrailingSmallestWithValue M := by
  constructor
  · intro hn
    obtain ⟨bs, hT, hS, hL, hSm⟩ := hn
    cases bs with
    | nil => exact (hT.1 rfl).elim
    | cons b rest =>
      exact ⟨blockValue b, b, rest, hT, hS, hL, hSm, rfl⟩
  · rintro ⟨M, b, rest, hT, hS, hL, hSm, _⟩
    exact ⟨b :: rest, hT, hS, hL, hSm⟩

theorem leadingLargestTrailingSmallestWithValue_subset (M : ℕ) :
    LeadingLargestTrailingSmallestWithValue M ⊆ LeadingLargestWithValue M := by
  intro n hn
  obtain ⟨b, rest, hT, hS, hL, _hSm, hval⟩ := hn
  exact ⟨b, rest, hT, hS, hL, hval⟩

theorem leadingLargestTrailingSmallestWithValue_finite (M : ℕ) :
    (LeadingLargestTrailingSmallestWithValue M).Finite :=
  (leadingLargestWithValue_finite M).subset
    (leadingLargestTrailingSmallestWithValue_subset M)

theorem leadingLargestTrailingSmallestFinite_of_valueBounded
    (hB : LeadingLargestTrailingSmallestValueBounded) :
    LeadingLargestTrailingSmallestFinite := by
  obtain ⟨B, hB⟩ := hB
  let slices : Set ℕ :=
    ⋃ M ∈ (Finset.range (B + 1) : Set ℕ),
      LeadingLargestTrailingSmallestWithValue M
  have hsub : LeadingLargestTrailingSmallestMembers ⊆ slices := by
    intro n hn
    obtain ⟨M, hM⟩ := mem_leadingLargestTrailingSmallest_iff.mp hn
    have hMB : M ≤ B := hB M ⟨n, hM⟩
    refine Set.mem_iUnion.2 ⟨M, Set.mem_iUnion.2 ⟨?_, hM⟩⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hMB))
  have hfin : slices.Finite :=
    (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ =>
      leadingLargestTrailingSmallestWithValue_finite _
  exact hfin.subset hsub

theorem two_block_mixed_iff_leading_largest {n : ℕ} {b c : List ℕ}
    (_hT : IsTruncation n [b, c]) (_hS : truncationSum [b, c] = n) :
    (LeadingIsLargest [b, c] ∧ TrailingIsSmallest [b, c]) ↔
      LeadingIsLargest [b, c] := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, (leadingIsLargest_iff_trailingIsSmallest_two_block).mp h⟩

end A182478
