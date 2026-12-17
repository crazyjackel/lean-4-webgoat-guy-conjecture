# Examination 02: Leading-value bound attempt

- Session: 2026-12-13T1633-leading-value
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Request: Attempt `LeadingValueBounded` from the prefix window and remainder comparison.

## Question

Does the prefix window, together with the remainder bound and the quadratic digit-length bound, force the leading value to stay bounded?

## Prior notes consulted

- `Research/sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md`: canonical leading blocks, the prefix window, and the bound `D ≤ 2 * M^2 + 2`.

## Evidence

- Sources inspected: `Project/A182478/LeadingValue.lean`.
- Searches: `Nat.add_mul_div_left`, `Nat.div_lt_iff_lt_mul`, `Nat.div_eq_of_lt`.
- Commands: `just check-file Project/A182478/LeadingValue.lean` and `just check` succeeded.

## Findings

- If the remainder is smaller than the trailing place value `10^(D - L)`, adding it changes the leading quotient by at most one. Verified by `div_add_small`.
- In that case, the leading value equals the leading part of `m * M!` or one more. Verified by `leading_value_eq_leading_part_or_succ`.
- The lower bound `10^(D - L) > M! / (M + 1)` does not force the remainder below the place value. The remainder may be as large as `D * (M - 1)!`, and `D` may be as large as `2 * M^2 + 2`, so the upper bound on the remainder can exceed `M! / (M + 1)`.
- `LeadingValueBounded` is not proved. `LeadingLargestFinite` is therefore not claimed.
- If the number is longer than its leading block, a bound on those leading values would imply `LeadingValueBounded`, because the equal-length case has leading value at most `2`. Verified by `leadingValueBounded_of_prefixWindow`.
- If a remainder at least as large as the place value cannot occur under `D ≤ 2 * M^2 + 2`, then `RemainderBelowPlace` holds for leading values at least `2`. Verified by `remainderBelowPlace_of_largeRemainder`.
- If `RemainderBelowPlace` and `LeadingPartBounded` both hold, then `LeadingValueBounded` holds. Verified by `leadingValueBounded_of_remainder_and_leadingPart`.
- The same hypotheses imply `LeadingLargestFinite`. Verified by `leadingLargestFinite_of_leading_value_gap`.

## Literature step map

Not applicable.

## Ideas generated

- Prefix window bound — `Research/ideas/leading-bounds/prefix-window-leading-value.md`
- Leading part bounded — `Research/ideas/leading-bounds/leading-part-bounded.md`
- Large remainder impossible — `Research/ideas/leading-bounds/large-remainder-impossible.md`

## Open points

- Prove or refute `LargeRemainderCannotChangeLeadingDigits`.
- Prove or refute `LeadingPartBounded`.
- Prove or refute `PrefixWindowBoundsLeadingValue`.
- `LeadingValueBounded` remains open.
