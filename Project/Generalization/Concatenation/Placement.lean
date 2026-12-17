import Project.Generalization.Concatenation.Basic

/-!
# Placement decisions

A witness is classified by five decisions. Blocks are compared by their unary
images, which is the quantity the left side of the concatenation equation sees.
Ties are kept: a block list can be both leading-largest and trailing-largest.
Uniqueness of the maximum is the separate single-largest decision.
-/

namespace Concatenation

/-- Unary image of a block. Placement compares these values. -/
def weight (P : Problem) (b : List ℕ) : ℕ :=
  P.unary (blockValue P b)

/-- Index `i` attains the maximum unary image. -/
def IsMaximal (P : Problem) (blocks : List (List ℕ)) (i : ℕ) : Prop :=
  ∃ h : i < blocks.length, ∀ j (hj : j < blocks.length), weight P blocks[j] ≤ weight P blocks[i]

/-- Index `i` attains the minimum unary image. -/
def IsMinimal (P : Problem) (blocks : List (List ℕ)) (i : ℕ) : Prop :=
  ∃ h : i < blocks.length, ∀ j (hj : j < blocks.length), weight P blocks[i] ≤ weight P blocks[j]

theorem exists_maximal (P : Problem) (blocks : List (List ℕ)) (hne : blocks ≠ []) :
    ∃ i, IsMaximal P blocks i := by
  induction blocks with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    by_cases hbs : bs = []
    · subst hbs
      refine ⟨0, ⟨by simp, ?_⟩⟩
      intro j hj
      have : j = 0 := by simpa using hj
      subst this
      simp
    · obtain ⟨i, hi_lt, hi_le⟩ := ih hbs
      by_cases hle : weight P b ≤ weight P bs[i]
      · refine ⟨i + 1, ⟨by simpa using Nat.succ_lt_succ hi_lt, ?_⟩⟩
        intro j hj
        cases j with
        | zero => simpa using hle
        | succ j =>
          have hj' : j < bs.length := by simpa using hj
          simpa using hi_le j hj'
      · refine ⟨0, ⟨by simp, ?_⟩⟩
        intro j hj
        cases j with
        | zero => simp
        | succ j =>
          have hj' : j < bs.length := by simpa using hj
          have htail := hi_le j hj'
          have hb : weight P bs[i] < weight P b := lt_of_not_ge hle
          simpa using le_trans htail (le_of_lt hb)

theorem exists_minimal (P : Problem) (blocks : List (List ℕ)) (hne : blocks ≠ []) :
    ∃ i, IsMinimal P blocks i := by
  induction blocks with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    by_cases hbs : bs = []
    · subst hbs
      refine ⟨0, ⟨by simp, ?_⟩⟩
      intro j hj
      have : j = 0 := by simpa using hj
      subst this
      simp
    · obtain ⟨i, hi_lt, hi_le⟩ := ih hbs
      by_cases hle : weight P b ≤ weight P bs[i]
      · refine ⟨0, ⟨by simp, ?_⟩⟩
        intro j hj
        cases j with
        | zero => simp
        | succ j =>
          have hj' : j < bs.length := by simpa using hj
          exact le_trans hle (hi_le j hj')
      · refine ⟨i + 1, ⟨by simpa using Nat.succ_lt_succ hi_lt, ?_⟩⟩
        intro j hj
        cases j with
        | zero =>
          simpa using (le_of_lt (lt_of_not_ge hle) : weight P bs[i] ≤ weight P b)
        | succ j =>
          have hj' : j < bs.length := by simpa using hj
          simpa using hi_le j hj'

/-! ## Single largest and many largest -/

/-- Exactly one block attains the maximum unary image. -/
def SingleLargest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  ∃ i, IsMaximal P blocks i ∧ ∀ j, IsMaximal P blocks j → j = i

/-- At least two blocks attain the maximum unary image. -/
def ManyLargest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  ∃ i j, i ≠ j ∧ IsMaximal P blocks i ∧ IsMaximal P blocks j

theorem singleLargest_or_manyLargest (P : Problem) {blocks : List (List ℕ)}
    (hne : blocks ≠ []) : SingleLargest P blocks ∨ ManyLargest P blocks := by
  classical
  obtain ⟨i, hi⟩ := exists_maximal P blocks hne
  by_cases h : ∀ j, IsMaximal P blocks j → j = i
  · exact Or.inl ⟨i, hi, h⟩
  · push Not at h
    obtain ⟨j, hj, hneji⟩ := h
    exact Or.inr ⟨j, i, hneji, hj, hi⟩

theorem not_singleLargest_and_manyLargest (P : Problem) (blocks : List (List ℕ)) :
    ¬ (SingleLargest P blocks ∧ ManyLargest P blocks) := by
  rintro ⟨⟨i, _, huniq⟩, ⟨j, k, hjk, hj, hk⟩⟩
  exact hjk ((huniq j hj).trans (huniq k hk).symm)

def singleLargestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ SingleLargest P blocks }

def manyLargestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ ManyLargest P blocks }

/-! ## Largest-block position -/

/-- The leading block attains the maximum unary image. -/
def LeadingLargest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  match blocks with
  | [] => False
  | b :: rest => ∀ c ∈ rest, weight P c ≤ weight P b

/-- The trailing block attains the maximum unary image. -/
def TrailingLargest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  match blocks.reverse with
  | [] => False
  | b :: rest => ∀ c ∈ rest, weight P c ≤ weight P b

/-- An interior block attains the maximum unary image. -/
def MiddleLargest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  ∃ i : Fin blocks.length,
    0 < i.val ∧ i.val + 1 < blocks.length ∧
      ∀ j : Fin blocks.length, weight P blocks[j] ≤ weight P blocks[i]

theorem leadingLargest_iff_maximal_zero (P : Problem) (blocks : List (List ℕ)) :
    LeadingLargest P blocks ↔ IsMaximal P blocks 0 := by
  cases blocks with
  | nil => simp [LeadingLargest, IsMaximal]
  | cons b rest =>
    constructor
    · intro h
      refine ⟨by simp, ?_⟩
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have hj' : j < rest.length := by simp at hj; omega
        have heq : (b :: rest)[j.succ] = rest[j] := by simp
        rw [heq]
        exact h _ (List.mem_iff_getElem.mpr ⟨j, hj', rfl⟩)
    · intro h c hc
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hc
      have hj1 : j + 1 < (b :: rest).length := by simp [hj]
      have hle := h.2 (j + 1) hj1
      rw [show (b :: rest)[j + 1] = rest[j] by simp] at hle
      rw [← hje]
      simpa using hle

theorem trailingLargest_iff_maximal_last (P : Problem) (blocks : List (List ℕ)) :
    TrailingLargest P blocks ↔ IsMaximal P blocks (blocks.length - 1) := by
  by_cases hne : blocks = []
  · subst hne
    simp [TrailingLargest, IsMaximal]
  · have hidx : blocks.length - 1 < blocks.length :=
      Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one
    have hlast : blocks.getLast hne = blocks[blocks.length - 1] := List.getLast_eq_getElem hne
    have hsplit : blocks.dropLast ++ [blocks.getLast hne] = blocks :=
      List.dropLast_append_getLast hne
    have hrev : blocks.reverse = blocks.getLast hne :: blocks.dropLast.reverse := by
      conv_lhs => rw [← hsplit]
      simp
    constructor
    · intro h
      refine ⟨hidx, ?_⟩
      intro j hj
      by_cases hjlast : j = blocks.length - 1
      · simp [hjlast]
      · have hjdrop : j < blocks.dropLast.length := by
          rw [List.length_dropLast]
          omega
        have hc : blocks[j] ∈ blocks.dropLast := by
          have hmem : blocks.dropLast[j] ∈ blocks.dropLast :=
            List.mem_iff_getElem.mpr ⟨j, hjdrop, rfl⟩
          rwa [List.getElem_dropLast hjdrop] at hmem
        unfold TrailingLargest at h
        rw [hrev] at h
        have hle := h _ (List.mem_reverse.mpr hc)
        simpa [hlast] using hle
    · intro h
      unfold TrailingLargest
      rw [hrev]
      intro c hc
      have hc' : c ∈ blocks.dropLast := List.mem_reverse.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hj' : j < blocks.length := by
        rw [List.length_dropLast] at hj
        omega
      have hle := h.2 j hj'
      simpa [List.getElem_dropLast hj, hlast] using hle

theorem middleLargest_iff_maximal (P : Problem) (blocks : List (List ℕ)) :
    MiddleLargest P blocks ↔
      ∃ i, 0 < i ∧ i + 1 < blocks.length ∧ IsMaximal P blocks i := by
  constructor
  · rintro ⟨i, h0, hlast, hle⟩
    exact ⟨i.val, h0, hlast, i.isLt, fun j hj => hle ⟨j, hj⟩⟩
  · rintro ⟨i, h0, hlast, hlt, hle⟩
    exact ⟨⟨i, hlt⟩, h0, hlast, fun j => hle j j.isLt⟩

theorem largest_position (P : Problem) {blocks : List (List ℕ)} (hne : blocks ≠ []) :
    LeadingLargest P blocks ∨ TrailingLargest P blocks ∨ MiddleLargest P blocks := by
  obtain ⟨i, hi⟩ := exists_maximal P blocks hne
  by_cases h0 : i = 0
  · exact Or.inl ((leadingLargest_iff_maximal_zero P blocks).mpr (by simpa [h0] using hi))
  · by_cases hlast : i + 1 = blocks.length
    · have hidx : i = blocks.length - 1 := by omega
      exact Or.inr <| Or.inl <|
        (trailingLargest_iff_maximal_last P blocks).mpr (by simpa [hidx] using hi)
    · have hinter : 0 < i ∧ i + 1 < blocks.length := by
        exact ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi.1) hlast⟩
      exact Or.inr <| Or.inr <|
        (middleLargest_iff_maximal P blocks).mpr ⟨i, hinter.1, hinter.2, hi⟩

/-- A one-block list is both edges and has a unique maximum. -/
theorem length_one_largest (P : Problem) {blocks : List (List ℕ)} (hlen : blocks.length = 1) :
    LeadingLargest P blocks ∧ TrailingLargest P blocks ∧ ¬ MiddleLargest P blocks ∧
      SingleLargest P blocks := by
  have h0 : IsMaximal P blocks 0 := by
    refine ⟨by omega, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst this
    simp
  have hL := (leadingLargest_iff_maximal_zero P blocks).mpr h0
  have hT := (trailingLargest_iff_maximal_last P blocks).mpr (by simpa [hlen] using h0)
  refine ⟨hL, hT, ?_, ⟨0, h0, ?_⟩⟩
  · intro hM
    obtain ⟨i, hi0, _, _⟩ := (middleLargest_iff_maximal P blocks).mp hM
    omega
  · intro j hj
    have := hj.1
    omega

theorem singleLargest_exactly_one (P : Problem) {blocks : List (List ℕ)}
    (h : SingleLargest P blocks) (hlen : 2 ≤ blocks.length) :
    (LeadingLargest P blocks ∧ ¬ TrailingLargest P blocks ∧ ¬ MiddleLargest P blocks) ∨
      (¬ LeadingLargest P blocks ∧ TrailingLargest P blocks ∧ ¬ MiddleLargest P blocks) ∨
        (¬ LeadingLargest P blocks ∧ ¬ TrailingLargest P blocks ∧ MiddleLargest P blocks) := by
  obtain ⟨i, hi, huniq⟩ := h
  by_cases h0 : i = 0
  · have hL := (leadingLargest_iff_maximal_zero P blocks).mpr (by simpa [h0] using hi)
    have hnotT : ¬ TrailingLargest P blocks := by
      intro hT
      have hlast := (trailingLargest_iff_maximal_last P blocks).mp hT
      have heq := huniq _ hlast
      have : blocks.length - 1 = 0 := by simpa [h0] using heq
      omega
    have hnotM : ¬ MiddleLargest P blocks := by
      intro hM
      obtain ⟨j, hj0, _, hj⟩ := (middleLargest_iff_maximal P blocks).mp hM
      have := huniq j hj
      omega
    exact Or.inl ⟨hL, hnotT, hnotM⟩
  · by_cases hlast : i + 1 = blocks.length
    · have hidx : i = blocks.length - 1 := by omega
      have hT := (trailingLargest_iff_maximal_last P blocks).mpr (by simpa [hidx] using hi)
      have hnotL : ¬ LeadingLargest P blocks := by
        intro hL
        have hzero := (leadingLargest_iff_maximal_zero P blocks).mp hL
        have := huniq 0 hzero
        exact h0 this.symm
      have hnotM : ¬ MiddleLargest P blocks := by
        intro hM
        obtain ⟨j, _, hjlast, hj⟩ := (middleLargest_iff_maximal P blocks).mp hM
        have := huniq j hj
        omega
      exact Or.inr <| Or.inl ⟨hnotL, hT, hnotM⟩
    · have hinter : 0 < i ∧ i + 1 < blocks.length :=
        ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi.1) hlast⟩
      have hM := (middleLargest_iff_maximal P blocks).mpr ⟨i, hinter.1, hinter.2, hi⟩
      have hnotL : ¬ LeadingLargest P blocks := by
        intro hL
        have hzero := (leadingLargest_iff_maximal_zero P blocks).mp hL
        exact h0 (huniq 0 hzero).symm
      have hnotT : ¬ TrailingLargest P blocks := by
        intro hT
        have htail := (trailingLargest_iff_maximal_last P blocks).mp hT
        have := huniq _ htail
        omega
      exact Or.inr <| Or.inr ⟨hnotL, hnotT, hM⟩

def leadingLargestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ LeadingLargest P blocks }

def trailingLargestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ TrailingLargest P blocks }

def middleLargestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ MiddleLargest P blocks }

/-! ## Smallest-block position -/

/-- The leading block attains the minimum unary image. -/
def LeadingSmallest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  match blocks with
  | [] => False
  | b :: rest => ∀ c ∈ rest, weight P b ≤ weight P c

/-- The trailing block attains the minimum unary image. -/
def TrailingSmallest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  match blocks.reverse with
  | [] => False
  | b :: rest => ∀ c ∈ rest, weight P b ≤ weight P c

/-- An interior block attains the minimum unary image. -/
def MiddleSmallest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  ∃ i : Fin blocks.length,
    0 < i.val ∧ i.val + 1 < blocks.length ∧
      ∀ j : Fin blocks.length, weight P blocks[i] ≤ weight P blocks[j]

/-- Exactly one block attains the minimum unary image. -/
def SingleSmallest (P : Problem) (blocks : List (List ℕ)) : Prop :=
  ∃ i, IsMinimal P blocks i ∧ ∀ j, IsMinimal P blocks j → j = i

theorem leadingSmallest_iff_minimal_zero (P : Problem) (blocks : List (List ℕ)) :
    LeadingSmallest P blocks ↔ IsMinimal P blocks 0 := by
  cases blocks with
  | nil => simp [LeadingSmallest, IsMinimal]
  | cons b rest =>
    constructor
    · intro h
      refine ⟨by simp, ?_⟩
      intro j hj
      cases j with
      | zero => simp
      | succ j =>
        have hj' : j < rest.length := by simp at hj; omega
        have heq : (b :: rest)[j.succ] = rest[j] := by simp
        rw [heq]
        exact h _ (List.mem_iff_getElem.mpr ⟨j, hj', rfl⟩)
    · intro h c hc
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hc
      have hj1 : j + 1 < (b :: rest).length := by simp [hj]
      have hle := h.2 (j + 1) hj1
      rw [show (b :: rest)[j + 1] = rest[j] by simp] at hle
      rw [← hje]
      simpa using hle

theorem trailingSmallest_iff_minimal_last (P : Problem) (blocks : List (List ℕ)) :
    TrailingSmallest P blocks ↔ IsMinimal P blocks (blocks.length - 1) := by
  by_cases hne : blocks = []
  · subst hne
    simp [TrailingSmallest, IsMinimal]
  · have hidx : blocks.length - 1 < blocks.length :=
      Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one
    have hlast : blocks.getLast hne = blocks[blocks.length - 1] := List.getLast_eq_getElem hne
    have hsplit : blocks.dropLast ++ [blocks.getLast hne] = blocks :=
      List.dropLast_append_getLast hne
    have hrev : blocks.reverse = blocks.getLast hne :: blocks.dropLast.reverse := by
      conv_lhs => rw [← hsplit]
      simp
    constructor
    · intro h
      refine ⟨hidx, ?_⟩
      intro j hj
      by_cases hjlast : j = blocks.length - 1
      · simp [hjlast]
      · have hjdrop : j < blocks.dropLast.length := by
          rw [List.length_dropLast]
          omega
        have hc : blocks[j] ∈ blocks.dropLast := by
          have hmem : blocks.dropLast[j] ∈ blocks.dropLast :=
            List.mem_iff_getElem.mpr ⟨j, hjdrop, rfl⟩
          rwa [List.getElem_dropLast hjdrop] at hmem
        unfold TrailingSmallest at h
        rw [hrev] at h
        have hle := h _ (List.mem_reverse.mpr hc)
        simpa [hlast] using hle
    · intro h
      unfold TrailingSmallest
      rw [hrev]
      intro c hc
      have hc' : c ∈ blocks.dropLast := List.mem_reverse.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hj' : j < blocks.length := by
        rw [List.length_dropLast] at hj
        omega
      have hle := h.2 j hj'
      simpa [List.getElem_dropLast hj, hlast] using hle

theorem middleSmallest_iff_minimal (P : Problem) (blocks : List (List ℕ)) :
    MiddleSmallest P blocks ↔
      ∃ i, 0 < i ∧ i + 1 < blocks.length ∧ IsMinimal P blocks i := by
  constructor
  · rintro ⟨i, h0, hlast, hle⟩
    exact ⟨i.val, h0, hlast, i.isLt, fun j hj => hle ⟨j, hj⟩⟩
  · rintro ⟨i, h0, hlast, hlt, hle⟩
    exact ⟨⟨i, hlt⟩, h0, hlast, fun j => hle j j.isLt⟩

theorem smallest_position (P : Problem) {blocks : List (List ℕ)} (hne : blocks ≠ []) :
    LeadingSmallest P blocks ∨ TrailingSmallest P blocks ∨ MiddleSmallest P blocks := by
  obtain ⟨i, hi⟩ := exists_minimal P blocks hne
  by_cases h0 : i = 0
  · exact Or.inl ((leadingSmallest_iff_minimal_zero P blocks).mpr (by simpa [h0] using hi))
  · by_cases hlast : i + 1 = blocks.length
    · have hidx : i = blocks.length - 1 := by omega
      exact Or.inr <| Or.inl <|
        (trailingSmallest_iff_minimal_last P blocks).mpr (by simpa [hidx] using hi)
    · have hinter : 0 < i ∧ i + 1 < blocks.length :=
        ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi.1) hlast⟩
      exact Or.inr <| Or.inr <|
        (middleSmallest_iff_minimal P blocks).mpr ⟨i, hinter.1, hinter.2, hi⟩

theorem length_one_smallest (P : Problem) {blocks : List (List ℕ)} (hlen : blocks.length = 1) :
    LeadingSmallest P blocks ∧ TrailingSmallest P blocks ∧ ¬ MiddleSmallest P blocks ∧
      SingleSmallest P blocks := by
  have h0 : IsMinimal P blocks 0 := by
    refine ⟨by omega, ?_⟩
    intro j hj
    have : j = 0 := by omega
    subst this
    simp
  have hL := (leadingSmallest_iff_minimal_zero P blocks).mpr h0
  have hT := (trailingSmallest_iff_minimal_last P blocks).mpr (by simpa [hlen] using h0)
  refine ⟨hL, hT, ?_, ⟨0, h0, ?_⟩⟩
  · intro hM
    obtain ⟨i, hi0, _, _⟩ := (middleSmallest_iff_minimal P blocks).mp hM
    omega
  · intro j hj
    have := hj.1
    omega

theorem singleSmallest_exactly_one (P : Problem) {blocks : List (List ℕ)}
    (h : SingleSmallest P blocks) (hlen : 2 ≤ blocks.length) :
    (LeadingSmallest P blocks ∧ ¬ TrailingSmallest P blocks ∧ ¬ MiddleSmallest P blocks) ∨
      (¬ LeadingSmallest P blocks ∧ TrailingSmallest P blocks ∧ ¬ MiddleSmallest P blocks) ∨
        (¬ LeadingSmallest P blocks ∧ ¬ TrailingSmallest P blocks ∧ MiddleSmallest P blocks) := by
  obtain ⟨i, hi, huniq⟩ := h
  by_cases h0 : i = 0
  · have hL := (leadingSmallest_iff_minimal_zero P blocks).mpr (by simpa [h0] using hi)
    have hnotT : ¬ TrailingSmallest P blocks := by
      intro hT
      have hlast := (trailingSmallest_iff_minimal_last P blocks).mp hT
      have heq := huniq _ hlast
      have : blocks.length - 1 = 0 := by simpa [h0] using heq
      omega
    have hnotM : ¬ MiddleSmallest P blocks := by
      intro hM
      obtain ⟨j, hj0, _, hj⟩ := (middleSmallest_iff_minimal P blocks).mp hM
      have := huniq j hj
      omega
    exact Or.inl ⟨hL, hnotT, hnotM⟩
  · by_cases hlast : i + 1 = blocks.length
    · have hidx : i = blocks.length - 1 := by omega
      have hT := (trailingSmallest_iff_minimal_last P blocks).mpr (by simpa [hidx] using hi)
      have hnotL : ¬ LeadingSmallest P blocks := by
        intro hL
        have hzero := (leadingSmallest_iff_minimal_zero P blocks).mp hL
        exact h0 (huniq 0 hzero).symm
      have hnotM : ¬ MiddleSmallest P blocks := by
        intro hM
        obtain ⟨j, _, hjlast, hj⟩ := (middleSmallest_iff_minimal P blocks).mp hM
        have := huniq j hj
        omega
      exact Or.inr <| Or.inl ⟨hnotL, hT, hnotM⟩
    · have hinter : 0 < i ∧ i + 1 < blocks.length :=
        ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi.1) hlast⟩
      have hM := (middleSmallest_iff_minimal P blocks).mpr ⟨i, hinter.1, hinter.2, hi⟩
      have hnotL : ¬ LeadingSmallest P blocks := by
        intro hL
        have hzero := (leadingSmallest_iff_minimal_zero P blocks).mp hL
        exact h0 (huniq 0 hzero).symm
      have hnotT : ¬ TrailingSmallest P blocks := by
        intro hT
        have htail := (trailingSmallest_iff_minimal_last P blocks).mp hT
        have := huniq _ htail
        omega
      exact Or.inr <| Or.inr ⟨hnotL, hnotT, hM⟩

def leadingSmallestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ LeadingSmallest P blocks }

def trailingSmallestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ TrailingSmallest P blocks }

def middleSmallestMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ MiddleSmallest P blocks }

/-! ## Palindromic digits -/

/-- A digit string equals its reversal. -/
def IsPalindromicDigits (digits : List ℕ) : Prop :=
  digits = digits.reverse

/-- The concatenated digits of the blocks form a palindrome. -/
def Palindromic (blocks : List (List ℕ)) : Prop :=
  blocks.flatten = blocks.flatten.reverse

/-- The concatenated digits of the blocks are not a palindrome. -/
def NonPalindromic (blocks : List (List ℕ)) : Prop :=
  blocks.flatten ≠ blocks.flatten.reverse

theorem palindromic_iff_digits {P : Problem} {n : ℕ} {blocks : List (List ℕ)}
    (h : IsWitness P n blocks) :
    Palindromic blocks ↔ IsPalindromicDigits ((Nat.digits P.base n).reverse) := by
  have hflat : blocks.flatten = (Nat.digits P.base n).reverse := h.2.2.1
  simp [Palindromic, IsPalindromicDigits, hflat]

def palindromicMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ Palindromic blocks }

def nonPalindromicMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ NonPalindromic blocks }

theorem palindromicMembers_iff (P : Problem) (n : ℕ) :
    n ∈ palindromicMembers P ↔
      n ∈ membership P ∧ IsPalindromicDigits ((Nat.digits P.base n).reverse) := by
  constructor
  · rintro ⟨blocks, hW, hP⟩
    exact ⟨⟨blocks, hW⟩, (palindromic_iff_digits hW).mp hP⟩
  · rintro ⟨⟨blocks, hW⟩, hdig⟩
    exact ⟨blocks, hW, (palindromic_iff_digits hW).mpr hdig⟩

theorem nonPalindromicMembers_iff (P : Problem) (n : ℕ) :
    n ∈ nonPalindromicMembers P ↔
      n ∈ membership P ∧ ¬ IsPalindromicDigits ((Nat.digits P.base n).reverse) := by
  constructor
  · rintro ⟨blocks, hW, hP⟩
    have hnot : ¬ IsPalindromicDigits ((Nat.digits P.base n).reverse) := by
      intro hdig
      exact hP ((palindromic_iff_digits hW).mpr hdig)
    exact ⟨⟨blocks, hW⟩, hnot⟩
  · rintro ⟨⟨blocks, hW⟩, hnot⟩
    refine ⟨blocks, hW, ?_⟩
    intro hP
    exact hnot ((palindromic_iff_digits hW).mp hP)

theorem palindromic_partition (P : Problem) {n : ℕ} (h : n ∈ membership P) :
    (n ∈ palindromicMembers P ∨ n ∈ nonPalindromicMembers P) ∧
      ¬ (n ∈ palindromicMembers P ∧ n ∈ nonPalindromicMembers P) := by
  by_cases hp : IsPalindromicDigits ((Nat.digits P.base n).reverse)
  · refine ⟨Or.inl ((palindromicMembers_iff P n).mpr ⟨h, hp⟩), ?_⟩
    rintro ⟨_, hnon⟩
    exact ((nonPalindromicMembers_iff P n).mp hnon).2 hp
  · refine ⟨Or.inr ((nonPalindromicMembers_iff P n).mpr ⟨h, hp⟩), ?_⟩
    rintro ⟨hpal, _⟩
    exact hp ((palindromicMembers_iff P n).mp hpal).2

/-! ## Single-digit blocks -/

/-- Every block has length `1`. -/
def SingleDigitBlocks (blocks : List (List ℕ)) : Prop :=
  ∀ b ∈ blocks, b.length = 1

/-- Some block has length at least `2`. -/
def HasLongerBlock (blocks : List (List ℕ)) : Prop :=
  ∃ b, b ∈ blocks ∧ 2 ≤ b.length

theorem singleDigit_partition_witness {P : Problem} {n : ℕ} {blocks : List (List ℕ)}
    (h : IsWitness P n blocks) :
    (SingleDigitBlocks blocks ∨ HasLongerBlock blocks) ∧
      ¬ (SingleDigitBlocks blocks ∧ HasLongerBlock blocks) := by
  constructor
  · by_cases h1 : SingleDigitBlocks blocks
    · exact Or.inl h1
    · unfold SingleDigitBlocks at h1
      push Not at h1
      obtain ⟨b, hb, hlen⟩ := h1
      have hpos : 0 < b.length := List.length_pos_iff.mpr (h.2.1 b hb).1
      exact Or.inr ⟨b, hb, by omega⟩
  · rintro ⟨h1, ⟨b, hb, hlen⟩⟩
    have := h1 b hb
    omega

def singleDigitBlockMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ SingleDigitBlocks blocks }

def longerBlockMembers (P : Problem) : Set ℕ :=
  { n | ∃ blocks, IsWitness P n blocks ∧ HasLongerBlock blocks }

end Concatenation
