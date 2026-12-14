---
name: Factorial ranking formalization
overview: Formalize side-sum subtraction and factorial ranking as uniform structural lemmas, recover maximal-block multiplicity when the remainder is dominated, and connect that hierarchy to pivot trees for leading, trailing, and middle-pivot witnesses.
todos:
  - id: side-sum-identities
    content: Formalize value cancellation and side-sum subtraction, including the centered example 6402374184741226
    status: completed
  - id: packed-ranking
    content: Prove the packed factorial ranking bound and the comparison theorem for a sufficiently small opposing digit budget
    status: completed
  - id: multiplicity-recovery
    content: Prove that a remainder below M! recovers maxBlockCount as n / M!, and that ranking supplies that remainder bound
    status: completed
  - id: large-m-comparison
    content: Prove that sufficiently large maximal values satisfy the ranking condition, using a sharp digit-length estimate
    status: completed
  - id: hierarchy-step
    content: Formalize one hierarchy step and the iterated extraction while ranking still dominates
    status: completed
  - id: pivot-tree-link
    content: Apply ranking and side-sum subtraction to leading, trailing, and middle-pivot sides, and relate the second level to next-highest pivots
    status: completed
  - id: research-notes
    content: Write session examinations and update idea, area, and index notes
    status: completed
isProject: false
---

# Factorial ranking and side-sum subtraction

## Goal

Advance [Research/ideas/side-sum-subtraction.md](Research/ideas/side-sum-subtraction.md) from the centered-example observation into sorry-free Lean, and give [Research/ideas/pivot-tree.md](Research/ideas/pivot-tree.md) an arithmetic ranking layer that applies to leading-largest, trailing-largest, and middle-pivot witnesses.

The hierarchy can recover large block multiplicities from the factorial sum. It does not yet constrain block positions enough to prove finiteness, and the formalization will not claim that.

## Mathematical corrections to keep in the statements

The informal ranking bound uses real division:

`F(B) ≤ (L / d(j-1)) * (j-1)!`

Integer division alone is too small, because leftover digits still contribute. The existing packed bounds in [Project/A182478/LargeRemainder.lean](Project/A182478/LargeRemainder.lean) already have the right shape:

```464:465:Project/A182478/LargeRemainder.lean
def packedRemainderBound (M t : ℕ) : ℕ :=
  (t / digitLength (M - 1)) * Nat.factorial (M - 1) + t * Nat.factorial (M - 2)
```

and the tighter form charges smaller factorials only against leftover digits. The new ranking lemmas will generalize that packing from a leading-largest tail to an arbitrary block collection with values at most `K`.

The implication `L < j * d(j-1) → F(A) > F(B)` will be proved from the packed bound, with the leftover term included. If a uniform leftover estimate needs a lower bound on `j`, that threshold will be stated explicitly. Small `j` can be checked separately only as a finite base for the uniform estimate, not as a substitute for it.

`0! = 1! = 1`, so cancellation is by block value, including padding zeros, which preserve value.

## Module layout

Add ranking modules imported from [Project.lean](Project.lean). Keep the middle-band modules out of the build.

- [Project/A182478/FactorialRanking.lean](Project/A182478/FactorialRanking.lean): side sums, value cancellation, packed ranking, and the comparison theorem.
- [Project/A182478/FactorialHierarchy.lean](Project/A182478/FactorialHierarchy.lean): multiplicity recovery, one hierarchy step, and the iterated extraction.
- Pivot-tree applications can live in the hierarchy file if it stays well under 2500 lines; otherwise add `Project/A182478/FactorialRankingPivot.lean`.

Imports: `LargeRemainder` and `PivotTree`, so `digitLength`, `block_length_ge_digitLength`, `maxBlockCount`, `remainderSum`, and the tree definitions are reused. Stirling, if used, stays imported only by the large-`M` comparison.

## Layer 1: Side-sum subtraction

Define the factorial sum of a block list as `truncationSum`, and the multiplicity of a value by filtering on `blockValue`.

Prove:

- The difference of two factorial sums is the sum of `(count_A(v) - count_B(v)) * v!` over the values that occur.
- Common values cancel in that difference. If the two lists agree as value multisets except for specified unmatched values, the sums differ by the unmatched factorial difference.
- A repeated value `v` contributes a multiple of `v!`.

Then prove the centered example already recorded for `exampleBlocksA5`:

- left values `6, 4, 2, 3, 7, 4`
- right values `4, 7, 4, 12, 2, 6`
- left sum minus `3!` equals right sum minus `12!`

Also record the same subtraction on the sides of `40585`, where the unmatched values need not cancel to a shared remainder.

## Layer 2: Factorial ranking

After cancelling common values, let `j` be the largest remaining value, occurring in `A`. Remaining values in `B` are then at most `j - 1`, for `j ≥ 2`.

Prove a packed upper bound for a block collection whose values are at most `K` and whose digits occupy at most `L` places:

- each block of value `K` occupies at least `digitLength K` digits, using `block_length_ge_digitLength`
- blocks of value `0` occupy at least one digit and contribute `1`
- the sum is at most the packed combination of `K!` and `(K-1)!`

Then prove the ranking comparison: if `A` contains a remaining block of value `j`, and the packed bound for the opposing collection is strictly less than `j!`, then `F(A) > F(B)`.

Derive a usable sufficient condition from a digit budget `L`. The target form is the user's condition `L < j * digitLength (j - 1)`, proved only together with the leftover estimate that makes the packed sum strictly less than `j!`.

## Layer 3: Multiplicity recovery

`truncationSum_eq_count_add_remainder` already splits a witness as

`n = maxBlockCount bs M * M! + remainderSum bs M`.

Prove that if `remainderSum bs M < M!`, then

`maxBlockCount bs M = n / M!`.

This is the arithmetic recovery. It applies whenever `M` is a maximal block value at least `2`, because factorial comparison is then value comparison (`le_of_factorial_le`), so every other block has value at most `M - 1`.

Then prove that the packed ranking bound implies `remainderSum < M!` when the non-`M` digit budget satisfies the ranking condition at `M`. The digit budget of those blocks is at most `digitLength n`.

Existing `weakDominance` already gives

`m ≤ n / M! ≤ m + (k - m) / M`.

The new lemma is the exact recovery under remainder domination, which is stronger than that window.

## Layer 4: Large maximal values

The quadratic bound `digitLength n ≤ 2 * M^2 + 2` is too weak: `M * digitLength (M - 1)` grows like `M log M`. The large-`M` claim needs a sharper estimate.

For a witness with maximal block value `M`:

- `n ≤ digitLength n * M!`
- `digitLength n` is therefore controlled by `digitLength (M!)` plus a lower-order term

Use Mathlib's Stirling bounds from `Mathlib.Analysis.SpecialFunctions.Stirling` to prove that, for all sufficiently large `M`,

`digitLength n < M * digitLength (M - 1)`.

The available lemma `Stirling.le_log_factorial_stirling` is a lower bound on `log (n!)`. The digit-length upper bound needs an upper bound on `log (M!)`, from the asymptotic equivalence or from Robbins' bound. Search and verify the exact names before using them.

Once that comparison holds, the ranking condition holds at the maximal value, the remainder is below `M!`, and

`maxBlockCount bs M = n / M!`.

State the threshold as existence of `M0`, or as an explicit bound if the estimate produces one. Do not enumerate successive `M`.

## Layer 5: Factorial hierarchy

Formalize one extraction step:

- the largest value determines the dominant term
- its multiplicity is `n / M!` when the remainder is dominated
- the remaining sum is `n - m * M!`, which is the factorial sum of the smaller blocks
- the next value is the maximum among those remaining blocks
- its multiplicity is recovered from the remaining sum when that next remainder is dominated

Iterate by well-founded recursion on the remaining maximal value, and stop when the remaining digit budget no longer forces the packed sum below the current factorial.

This recovers multiplicities of large values from the factorial sum. It does not yet locate those blocks in the decimal string. Record that gap as an open claim.

## Layer 6: Pivot-tree connection

Apply the same ranking to the three witness shapes:

- leading-largest: the tail is the opposing collection, and the leading value is the maximal value
- trailing-largest: the prefix is the opposing collection
- middle-pivot: the two sides together are the remainder after the pivot value, and each side has a local maximum from `localPivotIndex`

Prove that a next-highest pivot is the largest factorial among the blocks other than one maximal block, which matches the second hierarchy level when the maximum occurs once. If several blocks share the maximum, the next-highest factorial can equal the largest factorial; keep that case separate.

For a middle-pivot witness, relate side-sum subtraction to the two children: after cancelling shared side values, the side sums differ by the unmatched factorials. When a side's digit budget satisfies ranking at its local maximum, that local maximum dominates the side sum.

Leave `PivotTreeDepthBounded` and `PivotTreeBranchingBounded` unproved. Ranking supplies magnitude and multiplicity information; a depth or branching bound still needs a position argument.

## Verification

- Typecheck each new file with `just check-file`.
- Run `just check` after the modules are imported from `Project.lean`.
- Keep every completed proof sorry-free.
- Check the known witnesses `145`, `40585`, and `6402374184741226` against the subtraction and recovery statements.

## Research notes

Create a session folder for this work, write examination notes for the subtraction identities, the packed ranking bound, multiplicity recovery, the large-`M` comparison, and the pivot-tree application, then update the idea files, area indexes, and `Research/index.md`.

## Out of scope

- Further middle-band case splits
- A finiteness claim for A182478 or for the middle-pivot class
- Position restrictions that the hierarchy does not yet prove
