# Session summary: 2026-12-14T0208-hierarchy-digit-cost-side-placement

## Examinations

- [01: Digit cost of recovered values](examinations/01-digit-cost.md) — recovered copies consume a minimum number of digits, and the remaining blocks use the leftover budget
- [02: Padding digits](examinations/02-padding-digits.md) — block length equals minimum length plus padding, and `[0, 2]` has padding `1`
- [03: Leftover sum after extraction](examinations/03-leftover-sum.md) — a dominated remainder equals `n % M!`, the remaining factorial sum, and `n - (n / M!) * M!`
- [04: Multiplicity split across a middle pivot](examinations/04-pivot-side-split.md) — recovered multiplicities split across the pivot block and its two sides
- [05: Witness checks](examinations/05-witness-checks.md) — the new constraints are checked on `145`, `40585`, and `6402374184741226`

## Areas touched

- combinatorics
- factorials
- lean-formalization
- computation

## Ideas

- Factorial hierarchy positions
- Side-sum subtraction and factorial ranking
- Pivot tree of second pivots
- Zeros and nearby factorials

## Carry forward

- `Project/A182478/FactorialPositions.lean` records digit cost, padding, leftover sums, and side placement.
- These constraints do not determine digit positions, do not bound pivot-tree depth or branching, and do not claim finiteness.
- A later position argument would need to constrain where recovered blocks sit, beyond their digit cost and side distribution.
