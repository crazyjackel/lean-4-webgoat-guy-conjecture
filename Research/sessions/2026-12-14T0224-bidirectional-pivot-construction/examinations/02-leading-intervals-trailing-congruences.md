# Examination 02: Leading intervals and trailing congruences

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:24:33+00:00
- Areas: combinatorics, factorials, number-theory, lean-formalization, mathlib
- Request: Examine the claim that largest blocks constrain leading digits and smallest blocks constrain trailing digits.

## Question

How do the largest block values constrain the leading decimal digits of a member, and how do the smallest block values constrain the trailing decimal digits?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/01-ranking-block-cost.md`: ranking supplies cost and multiplicity, and leaves positions free.
- `Research/sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md`: the prefix window identifies the leading digits of a leading-largest witness.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`: trailing digits agree with surviving factorial sums.
- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md`: values less than `5` control the last digit.
- `Research/ideas/hierarchy/factorial-hierarchy-positions.md`: recovered copies are not located by digit cost.

## Evidence

- Sources inspected: `Project/A182478/LeadingLargest.lean`, `Project/A182478/LeadingValue.lean`, `Project/A182478/LeadingPart.lean`, `Project/A182478/FactorialRanking.lean`, `Project/A182478/FactorialPositions.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/PrimeFactorialModuli.lean`, `Project/A182478/CombinationResults.lean`, `Project/A182478.lean`
- Searches: `truncationSum_eq_count_add_remainder`, `prefix_window`, `leading_value_eq_leading_part_or_succ`, `packedFactorialBound`, `remainderSum_le_digitBudget_mul`, `smallFactorialSum`, `survivingFactorialSum`, `trailingZeroCount`, `ten_pow_trailingZeroCount_dvd_factorial`, `member_mod10_eq_smallFactorialSum`, `factorial_dvd_factorial_of_le`
- Mathlib: `Nat.factorial_dvd_factorial`, `Nat.mod_mod_of_dvd`, `Nat.self_mod_pow_eq_ofDigits_take`
- Commands: none. The interval and congruence statements are examined against existing lemmas. They are not yet named theorems in this project, except where an existing lemma already records a special case.

## Findings

### Largest blocks and leading digits

- For a witness whose factorial sum equals `n`, `truncationSum_eq_count_add_remainder` gives `n = m * M! + R`, where `m = maxBlockCount bs M` and `R = remainderSum bs M`. This identity holds for any block value `M`, including a maximal value.
- The remainder is nonnegative, so `m * M! ≤ n`. If `R ≤ R_max`, then `n ≤ m * M! + R_max`. The member therefore lies in the interval `[m * M!, m * M! + R_max]`.
- When `M` is maximal and `M ≥ 2`, every other block value is at most `M - 1` if factorial comparison agrees with value comparison. `le_of_factorial_le` supplies that comparison for values at least `2`. Values `0` and `1` both have factorial `1`, so a maximal factorial of `1` needs a separate comparison.
- A usable `R_max` is the packed bound on the remaining blocks. `truncationSum_le_packedFactorialBound` bounds a collection of values at most `K` and digit budget at most `L` by `packedFactorialBound K L`. For remaining values at most `M - 1`, the candidate is `packedFactorialBound (M - 1) L`, where `L` is the digit budget of the blocks whose value is not `M`.
- A coarser bound is `remainderSum_le_digitBudget_mul`: if every remaining value is at most `B`, the remainder is at most the remaining digit budget times `B!`. For a leading-largest witness with leading value at least `2`, `leading_remainder_le_pred_budget` gives the bound with `B = M - 1`.
- If the two endpoints of the interval have the same digit length and share a leading prefix, every integer between them shares that prefix. Those leading digits of `n` are then fixed by the interval.
- Shared leading digits are not automatic. The endpoints share a leading prefix of length `k` only when the interval stays inside one digit length and does not cross a multiple of the corresponding place value. An interval such as `[99, 100]` changes the leading digits, while an interval such as `[100, 109]` keeps the leading digits `10`.
- The interval constrains the decimal representation of `n`. It does not constrain the positions of the blocks of value `M`.
- For a leading-largest witness, the prefix window already identifies the leading block. `prefix_window` gives `n / 10 ^ (digitLength n - digitLength M) = M` when the leading value is `M`. If the remainder is below the trailing place value, `leading_value_eq_leading_part_or_succ` says that the leading value is the leading part of `m * M!`, or one more. `LeadingPart.lean` records the corresponding quotient intervals.
- For a middle pivot, the leading digits belong to the left side. They need not be the digits of `M`. The interval still constrains the leading digits of `n`, because `n` itself lies in the interval.
- As the second-largest, third-largest, and later values are fixed, the admissible remainder shrinks, and the interval shrinks with it. The shrinkage depends on the chosen multiplicities and on the remaining digit budget. Placement still matters, because the same multiset can produce different concatenations.
- These interval statements are mathematical consequences of the existing sum identity and remainder bounds. The shared-prefix conclusion is not yet a named theorem.

### Smallest blocks and trailing digits

- Let `S` be the factorial sum of the blocks whose value is less than `K`. If every other block has value at least `K`, then `K!` divides each of those other factorials, by `factorial_dvd_factorial_of_le`. The truncation sum is therefore congruent to `S` modulo `K!`. For a witness, `n ≡ S (mod K!)`.
- `trailingZeroCount K` is `padicValNat 5 (K!)`, and `ten_pow_trailingZeroCount_dvd_factorial` proves that `10 ^ trailingZeroCount K` divides `K!`. The congruence modulo `K!` therefore implies `n ≡ S (mod 10 ^ trailingZeroCount K)`.
- The stronger modulus is `K!` itself. The decimal statement is the reduction of that congruence to the trailing digits recorded by the power of ten.
- The congruence constrains the trailing digits of `n`. It does not require the blocks of value less than `K` to occupy the trailing positions. Those blocks may sit anywhere in the witness.
- For `K < 5`, no factor of `5` occurs in `K!`, so `trailingZeroCount K = 0` and the modulus `10 ^ 0 = 1` gives no trailing-digit information. The existing last-digit lemmas still apply through the factorials of values less than `5`.
- The case `K = 5` matches the existing last-digit identity. `member_mod10_eq_smallFactorialSum` says that `n % 10` equals the sum of the factorials of blocks with value less than `5`, modulo `10`. `trailingZeroCount_five` records that this count is `1`.
- `survivingFactorialSum` records the complementary trailing constraint used for trailing-largest witnesses: factorials divisible by `10 ^ m` vanish, and the surviving sum determines the residue. `trailing_mod_eq_surviving` applies that residue to the trailing value when the trailing block is long enough.
- The modulus strengthens only after the blocks of value less than `K` are fixed, including their multiplicities. Until those blocks are chosen, `S` is not determined.
- Selecting all occurrences of the next smallest value can raise `K` and increase `trailingZeroCount K`, which fixes more trailing digits of `n`. The increase is a statement about the residue of `n`. It becomes a statement about trailing block values only when those digits are read as a suffix of the witness.
- These congruence statements follow from existing divisibility lemmas. The general form with an arbitrary threshold `K` is not yet a named theorem. The special cases modulo `10` and modulo the survival threshold are already formalized.

## Literature step map

Not applicable.

## Ideas generated

- Bidirectional pivot construction — `Research/ideas/constructions/bidirectional-pivot-construction.md`
- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- The leading interval fixes leading digits only when both endpoints share those digits.
- The trailing congruence fixes trailing digits of `n`, and it does not place the small blocks.
- Neither constraint is yet combined with a placement condition.
