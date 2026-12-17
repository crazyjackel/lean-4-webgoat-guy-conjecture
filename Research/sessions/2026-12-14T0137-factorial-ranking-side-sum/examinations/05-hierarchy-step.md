# Examination 05: Factorial hierarchy

- Session: 2026-12-14T0137-factorial-ranking-side-sum
- Date: 2026-12-14T01:37:35+00:00
- Areas: factorials, combinatorics, lean-formalization
- Request: Formalize side-sum subtraction and factorial ranking, recover maximal-block multiplicity when the remainder is dominated, and connect that hierarchy to pivot trees.

## Question

Can the multiplicity of the largest value be recovered, and can the same extraction be repeated on the remaining blocks while the remainder stays dominated?

## Prior notes consulted

- `Research/ideas/hierarchy/side-sum-subtraction.md`: a factorial hierarchy would recover large block multiplicities from the factorial sum.

## Evidence

- Sources inspected: `Project/A182478/FactorialHierarchy.lean`, `Project/A182478/LeadingLargest.lean`
- Searches: `remainingBlocks`, `nextMaximalValue`, `maximalBlockValue`, `hierarchyExtract`
- Commands: `just check-file Project/A182478/FactorialHierarchy.lean` succeeded.

## Findings

- One hierarchy step recovers `maxBlockCount bs M = n / M!` when the remainder is below `M!`, and the remaining sum is `n - (n / M!) * M!`, which is the factorial sum of the blocks whose value is not `M`. Verified by `hierarchy_step`.
- The next value is the maximum among the remaining blocks. Its multiplicity is recovered from the remaining sum when that next remainder is dominated. Verified by `hierarchy_next_multiplicity`.
- `maximalBlockValue` is the largest block value. Removing a value that occurs shortens the block list. Verified by `remainingBlocks_length_lt`.
- `hierarchyExtract` repeats the extraction while the current maximal value is at least `2` and its remainder is dominated. Fuel is the current block count. Verified by `hierarchyExtract_step`.
- `hierarchyExtractByRanking` continues while the remaining digit budget is below the current value times the digit length of one less. Under that condition, the emitted multiplicity is the quotient of the current sum. Verified by `hierarchyExtractByRanking_step` and `maxBlockCount_eq_div_of_remaining_budget`.
- The extraction stops when the remaining digit budget no longer forces the packed sum below the current factorial, or when the current maximal value is less than `2`.
- This recovers multiplicities of large values from the factorial sum. It does not locate those blocks in the decimal string.

## Literature step map

Not applicable.

## Ideas generated

- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`

## Open points

- A position restriction for the recovered blocks is still missing. Without it, the hierarchy does not prove finiteness of A182478 or of the middle-pivot class.
