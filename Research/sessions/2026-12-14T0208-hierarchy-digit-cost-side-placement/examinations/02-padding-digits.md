# Examination 02: Padding digits

- Session: 2026-12-14T0208-hierarchy-digit-cost-side-placement
- Date: 2026-12-14T02:08:10+00:00
- Areas: combinatorics, factorials, lean-formalization
- Request: Separate padding zeros from block value and record the padding of `[0, 2]`.

## Question

How should extra digits beyond the minimum length of a block be counted, and what do those extra digits change?

## Prior notes consulted

- `Research/ideas/hierarchy/zero-counting-nearby-factorials.md`: a padding zero preserves the block value.
- `Research/ideas/hierarchy/factorial-hierarchy-positions.md`: padding can spend extra digits while the factorial contribution stays the same.
- `Research/areas/combinatorics/index.md`: a padding zero preserves the block value while changing the digit length.

## Evidence

- Sources inspected: `Project/A182478/FactorialPositions.lean`, `Project/A182478.lean`, `Project/A182478/MiddleBandTight/DigitCount.lean`
- Searches: `leadingZeroCount`, `blockValue`, `digitLength`
- Commands: `just check-file Project/A182478/FactorialPositions.lean` succeeded. `lake build Project` succeeded. The middle-band modules stay out of the build, so `leadingZeroCount` is not imported.

## Findings

- `blockPadding b` is `b.length - 1` when the block value is `0`, and `b.length - digitLength (blockValue b)` otherwise. Verified as a definition.
- The subtracted quantity is at most the block length: a zero-value block has length at least `1`, and a nonzero block has length at least `digitLength` of its value. Verified in `one_le_length_of_zero_value` and `digitLength_le_length_of_nonzero`.
- A block's length equals its minimum length plus its padding. Verified in `block_length_eq_min_add_padding`.
- The digit budget of the blocks of value `v` equals the minimum cost of those blocks plus their total padding. Verified in `value_budget_eq_cost_add_padding`.
- Padding digits are part of that budget, so they consume digits. The factorial contribution depends only on the block value. Verified in `valuePadding_le_budget` and `padding_preserves_value`.
- The block `[0, 2]` has value `2` and padding `1`. On `exampleBlocksA5`, the block at index `2` is `[0, 2]` and has padding `1`. Verified in `padding_02` and `padding_A5_block`.

## Literature step map

Not applicable.

## Ideas generated

- Factorial hierarchy positions — `Research/ideas/hierarchy/factorial-hierarchy-positions.md`
- Zeros and nearby factorials — `Research/ideas/hierarchy/zero-counting-nearby-factorials.md`

## Open points

- Padding accounts for extra digits inside a block. It does not decide which blocks may carry padding, or how many padded copies a witness can contain.
