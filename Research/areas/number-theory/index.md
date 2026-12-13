# Area: number-theory

## Scope

A182478 membership, finiteness, infiniteness, modular constraints, and related factorion facts.

## Current understanding

- A182478 is the set of block-factorions in base 10.
- The main open claim is whether this set is finite or infinite.
- Ordinary factorions form a subsequence.
- Each fixed leading-value slice of the leading-largest class is finite. Boundedness of the leading block value would make that class finite.
- Leading value `0` cannot occur. If the whole digit string is the leading block, the leading value is `1` or `2`.
- The prefix window gives `n / 10^(D - L) = M` for a leading-largest witness with leading value `M`.
- A remainder at least as large as the trailing place value cannot occur for leading values `2` through `7`. The remaining large-remainder comparison is `LargeRemainderMiddleBandTight`.
- The prefix-window bound on the leading value follows from `LeadingPartBounded` and `PrefixWindowLargeRemainderBounded`. The current proved facts do not establish that bound.
- If A182478 is infinite, one of the remaining construction classes is infinite: longer leading-largest members, trailing-largest members that are not leading-largest, or middle-pivot members outside both edge classes.
- Each fixed trailing-value slice is finite. The trailing value equals `n % 10^L`, and the surviving factorial sum determines the trailing residue.
- For trailing value at least `5`, the trailing value equals the surviving sum when that sum is below `10^(digitLength T)`. The remaining gap is a bound on that sum.
- Both edge classes share the last-digit residue from blocks of value less than `5` and the last-two-digit residue from blocks of value less than `10`. `EdgeFinitenessEquivalent` remains open.

## Examination links

- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
- 2026-12-13T1102-a182478 / [02: Formalizable pivot statements](../../sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md)
- 2026-12-13T1615-leading-largest / [01: Leading-largest finiteness reduction](../../sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md)
- 2026-12-13T1615-leading-largest / [02: Remaining leading-largest conjectures](../../sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md)
- 2026-12-13T1633-leading-value / [01: Leading block prefix and digit length](../../sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md)
- 2026-12-13T1633-leading-value / [02: Leading-value bound attempt](../../sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md)
- 2026-12-13T1652-large-remainder / [01: Tail-length remainder bound](../../sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [03: Tighter packed bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md)
- 2026-12-13T1652-large-remainder / [04: Prefix-window bound on the leading value](../../sessions/2026-12-13T1652-large-remainder/examinations/04-prefix-window-bound.md)
- 2026-12-13T1652-large-remainder / [05: Uniform residual cutoffs](../../sessions/2026-12-13T1652-large-remainder/examinations/05-uniform-residual-cutoffs.md)
- 2026-12-13T1652-large-remainder / [06: Uniform fallback for the leading-value bound](../../sessions/2026-12-13T1652-large-remainder/examinations/06-uniform-leading-value-fallback.md)
- 2026-12-13T1652-large-remainder / [07: Middle-band hunt](../../sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md)
- 2026-12-13T1652-large-remainder / [09: Remaining classes that could be infinite](../../sessions/2026-12-13T1652-large-remainder/examinations/09-remaining-infinite-class.md)
- 2026-12-13T1652-large-remainder / [10: Trailing-largest finiteness reduction](../../sessions/2026-12-13T1652-large-remainder/examinations/10-trailing-largest-reduction.md)
- 2026-12-13T1652-large-remainder / [11: Trailing digits and factorial modularity](../../sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md)
- 2026-12-13T1652-large-remainder / [12: Trailing-value reconstruction from the surviving sum](../../sessions/2026-12-13T1652-large-remainder/examinations/12-trailing-modular-reconstruction.md)
- 2026-12-13T1652-large-remainder / [13: Remaining surviving-sum cases](../../sessions/2026-12-13T1652-large-remainder/examinations/13-trailing-surviving-sum-cases.md)
- 2026-12-13T1652-large-remainder / [14: Reversal transfer between the edge classes](../../sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md)
- 2026-12-13T1652-large-remainder / [15: Edge-finiteness equivalence](../../sessions/2026-12-13T1652-large-remainder/examinations/15-edge-finiteness-equivalence.md)
