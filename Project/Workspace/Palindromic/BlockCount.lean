import Project.Workspace.Palindromic.NBlock

/-!
# Palindromic block counts

If only finitely many block counts occur among palindromic members, and each
occurring fixed-count class is finite, then the palindromic members are finite.
The block count of one witness is finite, but that does not bound the block
count across all palindromic members.
-/

namespace A182478

/-- Palindromic members that have a witnessing truncation with exactly `k` blocks. -/
def PalindromicMembersOfBlockCount (k : ℕ) : Set ℕ :=
  { n | n ∈ PalindromicMembers ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ bs.length = k }

/-- Some bound `K` limits the block count of a witnessing truncation of every
palindromic member. -/
def PalindromicBlockCountBounded : Prop :=
  ∃ K : ℕ, ∀ n ∈ PalindromicMembers,
    ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ bs.length ≤ K

/-- Each fixed block-count class of palindromic members is finite. -/
def PalindromicBlockCountFinite : Prop :=
  ∀ k, (PalindromicMembersOfBlockCount k).Finite

/-- Only finitely many block counts occur among palindromic members. -/
def PalindromicOccurringBlockCountsFinite : Prop :=
  ∃ s : Set ℕ, s.Finite ∧
    ∀ n ∈ PalindromicMembers,
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ bs.length ∈ s

theorem palindromicMembers_subset_blockCount_union {K : ℕ}
    (hK : ∀ n ∈ PalindromicMembers,
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ bs.length ≤ K) :
    PalindromicMembers ⊆
      ⋃ k ∈ (Finset.range (K + 1) : Set ℕ), PalindromicMembersOfBlockCount k := by
  intro n hn
  obtain ⟨bs, hT, hS, hlen⟩ := hK n hn
  refine Set.mem_iUnion.2 ⟨bs.length, Set.mem_iUnion.2 ⟨?_, ⟨hn, bs, hT, hS, rfl⟩⟩⟩
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hlen))

theorem palindromicMembersFinite_of_blockCountBounded
    (hK : PalindromicBlockCountBounded)
    (hfin : PalindromicBlockCountFinite) :
    PalindromicMembersFinite := by
  obtain ⟨K, hK⟩ := hK
  have hunion :
      (⋃ k ∈ (Finset.range (K + 1) : Set ℕ),
        PalindromicMembersOfBlockCount k).Finite :=
    (Finset.range (K + 1)).finite_toSet.biUnion fun k _ => hfin k
  exact hunion.subset (palindromicMembers_subset_blockCount_union hK)

theorem palindromicMembers_subset_occurring_union {s : Set ℕ}
    (hs : ∀ n ∈ PalindromicMembers,
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧ bs.length ∈ s) :
    PalindromicMembers ⊆ ⋃ k ∈ s, PalindromicMembersOfBlockCount k := by
  intro n hn
  obtain ⟨bs, hT, hS, hk⟩ := hs n hn
  exact Set.mem_iUnion.2 ⟨bs.length, Set.mem_iUnion.2 ⟨hk, ⟨hn, bs, hT, hS, rfl⟩⟩⟩

theorem palindromicMembersFinite_of_occurringBlockCounts
    (hs : PalindromicOccurringBlockCountsFinite)
    (hfin : ∀ k, (PalindromicMembersOfBlockCount k).Finite) :
    PalindromicMembersFinite := by
  obtain ⟨s, hsfin, hcover⟩ := hs
  have hunion : (⋃ k ∈ s, PalindromicMembersOfBlockCount k).Finite :=
    hsfin.biUnion fun k _ => hfin k
  exact hunion.subset (palindromicMembers_subset_occurring_union hcover)

theorem palindromicMembersFinite_of_occurringBlockCounts_of_occurring_finite
    (hs : PalindromicOccurringBlockCountsFinite)
    (hfin : ∀ k, (PalindromicMembersOfBlockCount k).Nonempty →
      (PalindromicMembersOfBlockCount k).Finite) :
    PalindromicMembersFinite := by
  obtain ⟨s, hsfin, hcover⟩ := hs
  let t : Set ℕ := { k | k ∈ s ∧ (PalindromicMembersOfBlockCount k).Nonempty }
  have htfin : t.Finite := hsfin.subset fun _ hk => hk.1
  have hcover' : PalindromicMembers ⊆ ⋃ k ∈ t, PalindromicMembersOfBlockCount k := by
    intro n hn
    obtain ⟨bs, hT, hS, hk⟩ := hcover n hn
    have hne : (PalindromicMembersOfBlockCount bs.length).Nonempty :=
      ⟨n, hn, bs, hT, hS, rfl⟩
    exact Set.mem_iUnion.2 ⟨bs.length, Set.mem_iUnion.2 ⟨⟨hk, hne⟩, ⟨hn, bs, hT, hS, rfl⟩⟩⟩
  have hunion : (⋃ k ∈ t, PalindromicMembersOfBlockCount k).Finite :=
    htfin.biUnion fun k hk => hfin k hk.2
  exact hunion.subset hcover'

theorem palindromicBlockCountBounded_of_digitLengthBounded
    (hB : PalindromicDigitLengthBounded) : PalindromicBlockCountBounded := by
  obtain ⟨B, hB⟩ := hB
  refine ⟨B, ?_⟩
  intro n hn
  obtain ⟨bs, hT, hS⟩ := hn.1
  refine ⟨bs, hT, hS, ?_⟩
  exact le_trans (blocks_length_le_digits hT) (hB n hn)

theorem palindromicMembersOfBlockCount_zero_empty :
    PalindromicMembersOfBlockCount 0 = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨_, bs, hT, _, hlen⟩ := hn
    have : bs = [] := List.length_eq_zero_iff.mp hlen
    exact (hT.1 this).elim
  · intro hn
    exact hn.elim

theorem palindromicMembersOfBlockCount_one_eq_one_or_two {n : ℕ}
    (hn : n ∈ PalindromicMembersOfBlockCount 1) : n = 1 ∨ n = 2 := by
  obtain ⟨_, bs, hT, hS, hlen⟩ := hn
  cases bs with
  | nil =>
    simp at hlen
  | cons b rest =>
    cases rest with
    | nil =>
      exact singleBlock_eq_one_or_two ⟨b, hT, hS⟩
    | cons c rest' =>
      simp at hlen

theorem palindromicMembersOfBlockCount_one_finite :
    (PalindromicMembersOfBlockCount 1).Finite := by
  refine Set.Finite.subset ((Set.finite_singleton 2).insert 1) ?_
  intro n hn
  have := palindromicMembersOfBlockCount_one_eq_one_or_two hn
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this

/-- Palindromic members with a two-block leading-largest witness, classified by
block count. -/
def PalindromicTwoBlockCountLeadingMembers : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧
        LeadingIsLargest bs ∧ bs.length = 2 }

theorem palindromicTwoBlockCountLeading_empty :
    PalindromicTwoBlockCountLeadingMembers = ∅ := by
  ext n
  constructor
  · intro hn
    obtain ⟨hpal, bs, hT, hS, hL, hlen⟩ := hn
    cases bs with
    | nil =>
      simp at hlen
    | cons b rest =>
      cases rest with
      | nil =>
        simp at hlen
      | cons c rest' =>
        cases rest' with
        | nil =>
          have hmem : n ∈ PalindromicTwoBlockLeadingMembers :=
            ⟨hpal, b, c, hT, hS, hL⟩
          rw [palindromicTwoBlockLeading_empty] at hmem
          exact hmem.elim
        | cons _ _ =>
          simp at hlen
  · intro hn
    exact hn.elim

theorem palindromicShortLengthOfCount_finite_blockCount (k : ℕ) :
    (PalindromicShortLengthOfCount k).Finite :=
  palindromicShortLengthOfCount_finite k

/-- Palindromic leading-largest members with a witness of exactly `k` blocks. -/
def PalindromicLeadingOfBlockCount (k : ℕ) : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ bs, IsTruncation n bs ∧ truncationSum bs = n ∧
        LeadingIsLargest bs ∧ bs.length = k }

/-- Leading values of palindromic leading-largest witnesses of block count `k`
are bounded. -/
def PalindromicBlockCountLeadingValueBounded (k : ℕ) : Prop :=
  ∃ B : ℕ, ∀ n bs b rest,
    n ∈ PalindromicLeadingOfBlockCount k →
    IsTruncation n bs →
    truncationSum bs = n →
    LeadingIsLargest bs →
    bs.length = k →
    bs = b :: rest →
    blockValue b ≤ B

theorem palindromicLeadingOfBlockCount_finite_of_bound (k : ℕ)
    (hB : PalindromicBlockCountLeadingValueBounded k) :
    (PalindromicLeadingOfBlockCount k).Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicLeading_finite_of_value_le B).subset ?_
  intro n hn
  obtain ⟨hpal, bs, hT, hS, hL, hlen⟩ := hn
  cases bs with
  | nil =>
    exact (hT.1 rfl).elim
  | cons b rest =>
    let M := blockValue b
    have hM : M ≤ B :=
      hB n (b :: rest) b rest ⟨hpal, b :: rest, hT, hS, hL, hlen⟩
        hT hS hL hlen rfl
    have hlead : n ∈ PalindromicLeadingLargestMembers :=
      ⟨⟨b :: rest, hT, hS, hL⟩, hpal⟩
    have hwith : n ∈ LeadingLargestWithValue M :=
      ⟨b, rest, hT, hS, hL, rfl⟩
    exact ⟨hlead, M, hM, hwith⟩

theorem palindromicLeadingOfBlockCount_finite_of_all_bounds
    (hB : ∀ k, PalindromicBlockCountLeadingValueBounded k) (k : ℕ) :
    (PalindromicLeadingOfBlockCount k).Finite :=
  palindromicLeadingOfBlockCount_finite_of_bound k (hB k)

/-- A bound on the leading value for each fixed block count makes every
fixed-count leading-largest palindromic class finite. This does not give
`PalindromicBlockCountFinite`, because a palindromic member may have a witness
that is not leading-largest. -/
def PalindromicBlockCountLeadingFinite : Prop :=
  ∀ k, (PalindromicLeadingOfBlockCount k).Finite

theorem palindromicBlockCountLeadingFinite_of_all_bounds
    (hB : ∀ k, PalindromicBlockCountLeadingValueBounded k) :
    PalindromicBlockCountLeadingFinite :=
  fun k => palindromicLeadingOfBlockCount_finite_of_all_bounds hB k

end A182478
