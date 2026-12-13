# Notes: combinatorics

## 2026-12-13 — Block partitions

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md`
- Summary: A182478 is a combinatorial condition on contiguous decimal blocks. Later notes should track leading-largest, trailing-largest, and middle-pivot truncations.

## 2026-12-13 — Leading-largest block counts

- Source: `Research/sessions/2026-12-13T1615-leading-largest/examinations/02-remaining-conjectures.md`
- Summary: The number of blocks is at most the decimal length. A leading-largest witness reconstructs as `m * M! + R`, with a proved remainder bound and weak dominance inequalities when the leading value is at least `2`. The block count can still grow with `M`, so those inequalities do not by themselves bound the leading value.

## 2026-12-13 — Canonical leading blocks

- Source: `Research/sessions/2026-12-13T1633-leading-value/examinations/01-leading-prefix.md`
- Summary: A positive leading block starts with a nonzero digit and equals the canonical decimal digits of its value. The leading block length is therefore the digit length of that value, and the remaining digits form the tail of the prefix window.

## 2026-12-13 — Tail remainder blocks

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: Remainder blocks lie in the tail of a leading-largest witness. Their factorials are bounded by the tail length times `(M - 1)!`, and more tightly by packing blocks of value `M - 1`. The remaining large-remainder comparison is `LargeRemainderResidual`.
