# Session summary: 2026-12-14T0218-leading-largest-hierarchy-constraints

## Examinations

- [01: Multiplicity split at the leading block](examinations/01-leading-block-split.md) — the leading multiplicity is one plus the later copies, and a unique copy leaves the tail without that value
- [02: Padding of the canonical leading block](examinations/02-leading-padding.md) — the canonical leading block has padding `0`, and the leading-value padding is the tail padding
- [03: Tail digit cost of later leading-value copies](examinations/03-tail-digit-cost.md) — later copies occupy tail digits, and the multiplicity cost is at most `2 * M^2 + 2`
- [04: Leftover sum of a leading-largest witness](examinations/04-leading-leftover.md) — a dominated leading remainder equals `n % M!` and is bounded by the remaining budget times `(M - 1)!`

## Areas touched

- combinatorics
- factorials
- lean-formalization
- computation

## Ideas

- Leading-largest members are finite
- Leading value bounded
- Factorial hierarchy positions
- Leading part bounded

## Carry forward

- The hierarchy constraints apply to leading-largest witnesses and are stronger at the canonical leading block.
- They bound repetition, tail digit cost, padding, and the leftover sum.
- They do not bound the leading value, and they do not prove `LeadingLargestFinite`.
- The remaining leading-value routes are still `LeadingPartBounded` and `LargeRemainderMiddleBandTight`.
