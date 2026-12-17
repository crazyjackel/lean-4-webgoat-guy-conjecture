import Project.Workspace.Palindromic.ThreeBlockBase

/-!
# Block-count induction from the two-block and three-block bases

A leading-largest witness of length `k + 1` has the form `b :: middle ++ [c]`.
Removing a middle block changes the factorial sum, so the induction carries a
bound rather than a reduced witness. The short-length class of each fixed
count is already finite. Small-middle witnesses whose middle factorial sum
stays below the modulus have leading value at most `99`.
-/

namespace A182478

theorem list_eq_middle_append_of_two_le {bs : List (List ℕ)} (h : 2 ≤ bs.length) :
    ∃ b middle c, bs = b :: middle ++ [c] := by
  cases bs with
  | nil =>
    simp at h
  | cons b rest =>
    have hrest : rest ≠ [] := by
      intro hz
      simp [hz] at h
    refine ⟨b, rest.dropLast, rest.getLast hrest, ?_⟩
    simp [List.dropLast_append_getLast hrest]

theorem nblock_leading_value_bounded_of_short (k : ℕ) :
    ∃ B, ∀ n M b rest,
      n ∈ PalindromicMembers →
      IsTruncation n (b :: rest) →
      truncationSum (b :: rest) = n →
      LeadingIsLargest (b :: rest) →
      blockValue b = M →
      (b :: rest).length = k →
      (∀ c ∈ b :: rest, c.length ≤ b.length) →
      M ≤ B :=
  short_length_leading_value_bounded k

theorem small_middle_not_ge_hundred_of_sum_lt_modulus {M : ℕ}
    {middle : List (List ℕ)}
    (_hM : 100 ≤ M)
    (hmiddle : middle ≠ [])
    (hsmall : ∀ m ∈ middle, blockValue m ≤ 4)
    (hlt : 24 * middle.length < 10 ^ digitLength M)
    (hdvd : 10 ^ digitLength M ∣ middleFactorialSum middle) : False := by
  have hsumle := middleFactorialSum_le_twentyfour_mul hsmall
  have hpos := nblock_middle_sum_pos hmiddle
  have hge : 10 ^ digitLength M ≤ middleFactorialSum middle :=
    Nat.le_of_dvd hpos hdvd
  omega

theorem small_middle_leading_value_le_ninetynine_of_sum_lt_modulus {n M : ℕ}
    {b c : List ℕ} {middle : List (List ℕ)}
    (hpal : digitReversal n = n)
    (hT : IsTruncation n (b :: middle ++ [c]))
    (hS : truncationSum (b :: middle ++ [c]) = n)
    (hL : LeadingIsLargest (b :: middle ++ [c]))
    (hsmall : ∀ m ∈ middle, blockValue m ≤ 4)
    (hlt : 100 ≤ M → 24 * middle.length < 10 ^ digitLength M)
    (hdvd : 100 ≤ M → 10 ^ digitLength M ∣ middleFactorialSum middle) :
    M ≤ 99 := by
  by_contra hgt
  have hge : 100 ≤ M := by omega
  by_cases hmiddle : middle = []
  · exact nblock_two_block_impossible hpal hT hS hL hmiddle
  · exact small_middle_not_ge_hundred_of_sum_lt_modulus
      hge hmiddle hsmall (hlt hge) (hdvd hge)

/-- Small-middle witnesses with more than `41` middle blocks whose middle
factorial sum stays below `10 ^ digitLength M` whenever `M ≥ 100`. -/
def PalindromicSmallMiddleManyBlocksBelowModulus : Set ℕ :=
  { n | digitReversal n = n ∧
      ∃ b middle c,
        IsTruncation n (b :: middle ++ [c]) ∧
        truncationSum (b :: middle ++ [c]) = n ∧
        LeadingIsLargest (b :: middle ++ [c]) ∧
        (∀ m ∈ middle, blockValue m ≤ 4) ∧
        c.length = digitLength (blockValue b) ∧
        41 < middle.length ∧
        (100 ≤ blockValue b →
          24 * middle.length < 10 ^ digitLength (blockValue b)) ∧
        (100 ≤ blockValue b →
          10 ^ digitLength (blockValue b) ∣ middleFactorialSum middle) }

theorem palindromicSmallMiddleManyBlocksBelowModulus_finite :
    PalindromicSmallMiddleManyBlocksBelowModulus.Finite := by
  refine (palindromicLeading_finite_of_value_le 99).subset ?_
  intro n hn
  obtain ⟨hpal, b, middle, c, hT, hS, hL, hsmall, _, _, hlt, hdvd⟩ := hn
  let M := blockValue b
  have hM : M ≤ 99 :=
    small_middle_leading_value_le_ninetynine_of_sum_lt_modulus
      hpal hT hS hL hsmall hlt hdvd
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: middle ++ [c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, middle ++ [c], hT, hS, hL, rfl⟩
  exact ⟨hlead, M, hM, hwith⟩

/-- Small-middle witnesses with more than `41` middle blocks whose middle
factorial sum reaches `10 ^ digitLength M` for some leading value at least
`100`. The comparison of `24 * middle.length` with the modulus and with `M!`
does not by itself bound the leading value. -/
def PalindromicSmallMiddleManyBlocksReachModulusValueBounded : Prop :=
  ∃ B : ℕ, ∀ n b middle c,
    n ∈ PalindromicSmallMiddleMembers →
    IsTruncation n (b :: middle ++ [c]) →
    truncationSum (b :: middle ++ [c]) = n →
    LeadingIsLargest (b :: middle ++ [c]) →
    41 < middle.length →
    (∃ M, 100 ≤ M ∧ blockValue b = M ∧
      10 ^ digitLength M ≤ 24 * middle.length) →
    blockValue b ≤ B

theorem palindromicSmallMiddle_finite_of_reach_bound
    (hB : PalindromicSmallMiddleManyBlocksReachModulusValueBounded) :
    PalindromicSmallMiddleMembers.Finite := by
  obtain ⟨B, hB⟩ := hB
  refine (palindromicLeading_finite_of_value_le (max B 99)).subset ?_
  intro n hn
  obtain ⟨hpal, b, middle, c, hT, hS, hL, hsmall, hclen, hdvd⟩ := hn
  let M := blockValue b
  have hlead : n ∈ PalindromicLeadingLargestMembers :=
    ⟨⟨b :: middle ++ [c], hT, hS, hL⟩, hpal⟩
  have hwith : n ∈ LeadingLargestWithValue M :=
    ⟨b, middle ++ [c], hT, hS, hL, rfl⟩
  by_cases hlen : middle.length ≤ 41
  · have hM : M ≤ 99 :=
      small_middle_leading_value_le_ninetynine_of_length_le
        hpal hT hS hL rfl hsmall hlen hdvd
    exact ⟨hlead, M, le_trans hM (le_max_right B 99), hwith⟩
  · have hlong : 41 < middle.length := Nat.lt_of_not_ge hlen
    by_cases hlt : 100 ≤ M → 24 * middle.length < 10 ^ digitLength M
    · have hM : M ≤ 99 :=
        small_middle_leading_value_le_ninetynine_of_sum_lt_modulus
          hpal hT hS hL hsmall hlt hdvd
      exact ⟨hlead, M, le_trans hM (le_max_right B 99), hwith⟩
    · have hreach : ∃ M', 100 ≤ M' ∧ blockValue b = M' ∧
          10 ^ digitLength M' ≤ 24 * middle.length := by
        have hlt' := hlt
        push Not at hlt'
        obtain ⟨hM, hge⟩ := hlt'
        exact ⟨M, hM, rfl, hge⟩
      have hM : M ≤ B :=
        hB n b middle c ⟨hpal, b, middle, c, hT, hS, hL, hsmall, hclen, hdvd⟩
          hT hS hL hlong hreach
      exact ⟨hlead, M, le_trans hM (le_max_left B 99), hwith⟩

theorem palindromicBlockCountLeadingFinite_of_remaining_bounds
    (h3 : PalindromicThreeBlockLeadingValueBounded)
    (hlater : ∀ k, 4 ≤ k → PalindromicBlockCountLeadingValueBounded k) :
    PalindromicBlockCountLeadingFinite := by
  refine palindromicBlockCountLeadingFinite_of_all_bounds ?_
  intro k
  by_cases h0 : k = 0
  · simpa [h0] using palindromicBlockCountLeadingValueBounded_zero
  · by_cases h1 : k = 1
    · simpa [h1] using palindromicBlockCountLeadingValueBounded_one
    · by_cases h2 : k = 2
      · simpa [h2] using palindromicBlockCountLeadingValueBounded_two
      · by_cases h3k : k = 3
        · simpa [h3k] using
            palindromicBlockCountLeadingValueBounded_three_of_bound h3
        · have : 4 ≤ k := by omega
          exact hlater k this

end A182478
