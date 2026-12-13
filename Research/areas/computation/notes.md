# Notes: computation

## 2026-12-13 — Known members checked in Lean

- Source: `Research/sessions/2026-12-13T1102-a182478/examinations/03-known-examples.md`
- Summary: Explicit truncations prove membership of the first recorded A182478 examples, including the two-digit block `(02)` in `6402374184741226`.

## 2026-12-13 — Leading-largest window search

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: A bounded search of the feasible prefix windows found the leading-largest witness `2` for leading value `2`, and no witnesses for leading values `3` through `10`. The Lean proof does not depend on that search.

## 2026-12-13 — Residual window check

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/03-tight-packed-residual.md`
- Summary: A bounded check of residual windows suggested that the tighter packed bound and the forced remainder comparison exclude some cases and leave others open, including leading value `7` with tail length `3` and multiplicity `1`. The Lean proof of the leading-value `7` exclusion does not depend on that check.

## 2026-12-13 — Trailing residue of 145

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/11-trailing-modular-constraints.md`
- Summary: For `145`, the trailing block is `[5]`, and the last digit `5` matches `(1! + 4!) % 10`. This is computational evidence only.
