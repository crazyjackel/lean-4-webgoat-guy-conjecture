# Notes: number-theory

## 2026-12-13 — Finite or infinite

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md`
- Summary: The set of A182478 members is finite or infinite. Deciding which side holds remains the main research target.

## 2026-12-13 — Leading-largest slices

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/01-leading-largest-reduction.md`
- Summary: Members with a fixed leading block value and a leading-largest witness form a finite set, because digit length is bounded by comparing `D * M!` with `10^(D-1)`. The leading-largest class is finite if those leading values are bounded.

## 2026-12-13 — Leading-value prefix window

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/02-leading-value-bound-attempt.md`
- Summary: The leading digits of a positive leading-largest witness are the canonical digits of the leading value, and `n / 10^(D - L) = M`. The single-block case has leading value at most `2`. The leading value is still unbounded by the current argument when the number is longer than its leading block.

## 2026-12-13 — Large remainder comparison

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/01-tail-remainder-bound.md`
- Summary: For leading values `2` through `6`, a remainder at least as large as the trailing place value cannot occur. If the prefix window lies entirely below `M!`, no such witness exists. The remaining comparison is `LargeRemainderResidual`.
