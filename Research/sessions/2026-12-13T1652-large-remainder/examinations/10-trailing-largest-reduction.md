# Examination 10: Trailing-largest finiteness reduction

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Work on trailing-largest finiteness, using modular constraints on the trailing digits and modularity interactions with factorials.

## Question

Can trailing-largest finiteness be reduced to a bound on the trailing block value, in the same way that leading-largest finiteness reduces to a bound on the leading block value?

## Prior notes consulted

- `Research/ideas/trailing-bounds/trailing-largest-finite.md`: only finitely many members have a trailing largest block, and the next check is modular constraints on the trailing digits.
- `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`: each fixed leading-value slice is finite.
- `Research/ideas/membership-classes/remaining-infinite-class.md`: trailing-largest members that are not leading-largest are one remaining infinite candidate.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/TrailingLargest.lean`
- Searches: local declarations for `TrailingLargestMembers`, `TrailingLargestFinite`, `digitBound`, and `blocks_length_le_digits`
- Commands: `just check-file Project/A182478/TrailingLargest.lean` succeeded; `just check` succeeded

## Findings

- Verified: `TrailingLargestWithValue T` is the set of members with a trailing-largest witness whose last block has value `T`.
- Verified: such a witness satisfies `n ≤ digitLength n * T!`, because every block factorial is at most `T!` and the block count is at most the digit length.
- Verified: each `TrailingLargestWithValue T` is finite, by the same digit-length comparison used for leading-value slices.
- Verified: `TrailingValueBounded` implies `TrailingLargestFinite`, as a finite union of finite slices.
- Verified: trailing values `0` and `1` force every block value to be `0` or `1`, so `n` equals the number of blocks and `n ≤ digitLength n`. That inequality forces `n ≤ 1`, so these slices are finite and their union is finite.
- Verified: `infiniteRemainder` proves `InfiniteRemainder`. If `seq` is infinite and both edge classes are finite, the members outside both classes are infinite.
- Verified: `TrailingLargestFinite` implies that `TrailingLargestMembers \ LeadingLargestMembers` is finite.
- `TrailingLargestFinite` is not proved. The remaining gap is `TrailingValueBounded`.

## Literature step map

Not applicable.

## Ideas generated

- Trailing-largest members are finite — updated in `Research/ideas/trailing-bounds/trailing-largest-finite.md`
- Trailing value bounded — `Research/ideas/trailing-bounds/trailing-value-bounded.md`

## Open points

- Bound the trailing block value of a trailing-largest witness.
