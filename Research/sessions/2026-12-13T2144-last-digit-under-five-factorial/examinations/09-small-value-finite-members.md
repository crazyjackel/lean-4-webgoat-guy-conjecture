# Examination 09: Finite members with block values at most 9

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T22:08:00+00:00
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Prove that members with a witnessing truncation whose block values are all at most `9` are finite, including padded blocks.

## Question

Does a witnessing truncation whose block values are all at most `9` force a bounded digit length, even when the blocks carry padding zeros? If so, the corresponding members form a finite set, and a member outside that set has a block of value at least `10` in every witnessing truncation.

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/19-palindromic-one-digit-blocks.md`: a one-digit block has value at most `9`, so a one-digit-block member satisfies `n ≤ digitLength n * 9!` and is finite.
- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/08-other-finite-partitions.md`: a partition helps bounding when its slices constrain a value, a length, or a count.
- `Research/ideas/local-constraints/small-value-reduction-from-ten.md`: the reduction of maximal values at most `9` into this class remains a separate inclusion claim.

## Evidence

- Sources inspected: `Project/A182478/Palindromic/Leading.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/SmallValueMembers.lean`, `Project/A182478/LastDigitClasses.lean`
- Searches: one-digit-block finiteness, `digitBound`, `sum_map_le_length_mul`, `blocks_length_le_digits`
- Commands: `just check-file Project/A182478/SmallValueMembers.lean` succeeded. `just check` is recorded with the category application.

## Findings

- A padding zero preserves the block value. A value of at most `9` can therefore occupy a block longer than one digit. Verified by the existing definition of `blockValue`.
- If `blockValue b ≤ 9`, then `blockFactorial b ≤ 9!`. Proved as `blockFactorial_le_nine_factorial_of_value_le`.
- If every block value is at most `9`, then `n ≤ digitLength n * 9!`. The block count is at most the digit length, and each factorial is at most `9!`. Proved as `smallValue_sum_le_nine`.
- For such a witness of a nonzero member, `digitLength n < digitBound (Nat.factorial 9)`. Proved as `digitLength_lt_of_smallValue_nine`.
- `SmallValueMembers 9` is finite, by subset of the naturals at most `10 ^ digitBound (Nat.factorial 9)`. Proved as `smallValueMembers_nine_finite`.
- `OneDigitBlockMembers ⊆ SmallValueMembers 9`. A one-digit block has value at most `9`. Proved as `oneDigitBlockMembers_subset_smallValue`.
- If every block value is at most `4`, then `n ≤ digitLength n * 24`, and `SmallValueMembers 4` is finite. Proved as `smallValue_sum_le_four` and `smallValueMembers_four_finite`.
- `SmallValueMembers 4 ⊆ SmallValueMembers 9`. Proved as `smallValueMembers_four_subset_nine`.
- If a member lies outside `SmallValueMembers 9`, then every witnessing truncation of that member contains a block of value at least `10`. Proved as `exists_blockValue_ge_ten_of_not_smallValue`.
- Members with a witness whose block values are all at most `9` are finite. This does not prove finiteness of the whole sequence, of the leading-largest class, of the trailing-largest class, of the palindromic class, or of the smallest classes.

## Literature step map

Not applicable.

## Ideas generated

- Small-value finite members — `Research/ideas/local-constraints/small-value-finite-members.md`

## Open points

- A member outside `SmallValueMembers 9` has a block of value at least `10` in every witnessing truncation. Bounding those remaining members is a separate question.
- The reduction of mixed, trailing-largest, and middle-pivot members with maximal value at most `9` into `SmallValueMembers 9` remains an inclusion claim.
