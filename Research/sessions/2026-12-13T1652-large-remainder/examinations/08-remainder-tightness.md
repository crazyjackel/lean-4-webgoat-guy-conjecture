# Examination 08: Tightness of the tighter packed remainder bound

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: combinatorics, factorials, mathlib, lean-formalization
- Request: Show how tight the current remainder bounds are, and classify the exact remaining classes that could support an infinite family of A182478 members.

## Question

Can the tighter packed remainder bound be lowered for every admissible configuration, and what follows when a remainder equals that bound?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`: the tighter packed bound charges leftover digits at `(M - 2)!`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`: the remaining large-remainder claim is `LargeRemainderMiddleBandTight`.
- `Research/areas/mathlib/notes.md`: `Nat.div_add_mod` splits the tail length into full groups and leftover digits.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`, `Project/A182478/LeadingValue.lean`
- Searches: local declarations for `tightPackedRemainderBound`, `decimalDigits`, `digitLength`, and `Nat.ofDigits_digits`
- Commands: `just check-file Project/A182478/LargeRemainder.lean` succeeded; `just check` succeeded

## Findings

- Verified: `blockValue (decimalDigits k) = k`, so the canonical digits of `k` contribute `k!`.
- Verified: `predBlocks M t` repeats `decimalDigits (M - 1)` exactly `t / digitLength (M - 1)` times. For `M ≥ 3`, their factorial sum is `(t / d) * (M - 1)!`, where `d = digitLength (M - 1)`.
- Verified: `leftoverBlocks M t` repeats `decimalDigits (M - 2)` exactly `t % d` times. Their factorial sum is `(t % d) * (M - 2)!`.
- Verified: `packed_configuration_sum` shows that the combined factorial sum equals `tightPackedRemainderBound M t`. The bound is therefore attained by this configuration, so it cannot be lowered for every such configuration.
- Verified: when each leftover block of value `M - 2` has length `1`, `packed_configuration_length` shows that the configuration occupies exactly `t` digits. That is the admissible case in which one leftover block fits in each leftover digit.
- Verified: if the remainder equals the tighter packed bound, it equals the packed configuration sum. It is then at least the leading packed term, and the difference above that term is exactly the leftover term. This is the equality statement that follows from the current bounds. A stronger identification of the block counts of an arbitrary witness does not follow from equality of the remainder alone, because the bound is an upper estimate.
- The leftover term is the remaining slack above the leading factorial term. When leftover blocks of value `M - 2` have length greater than `1`, the length-`1` admissibility hypothesis does not apply, and the leftover contribution remains an upper count.
- No computational search was used in the Lean proof.

## Literature step map

Not applicable.

## Ideas generated

- Tightness of the tighter packed bound — recorded in `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`

## Open points

- `LargeRemainderMiddleBandTight` remains unproved.
- The leftover term can be attained only when the leftover blocks fit the leftover digits.
