# Examination 01: A182478 encoding

- Session: 2026-12-13T1102-a182478
- Date: 2026-12-13T11:02:00-05:00
- Areas: lean-formalization, number-theory, literature, mathlib
- Request: Formalize the main statement that A182478 is a finite sequence or an infinite sequence.

## Question

How should A182478 membership be encoded in Lean so that finiteness and infiniteness can be stated cleanly?

## Prior notes consulted

- `Research/index.md`
- `Research/sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md`
- `Research/sessions/2026-12-13T1054-skill-setup/examinations/02-a182478-target.md`
- `Research/ideas/inbox.md`

## Evidence

- Sources inspected: [OEIS A182478](https://oeis.org/A182478), [OEIS A014080](https://oeis.org/A014080), `Project/Example.lean`, Mathlib `Nat.digits`, `Nat.ofDigits`, `Nat.factorial`, `Set.Finite`, `Set.Infinite`
- Searches: local Mathlib digit and factorial modules
- Commands: `just check-file Project/A182478.lean`, `just check`

## Findings

- A182478 members are positive-style decimal numbers whose digits split into contiguous blocks. The formalization uses most-significant-digit order via `(Nat.digits 10 n).reverse`.
- Internal leading zeros are allowed, matching `(02)!`.
- `blockValue b` is `Nat.ofDigits 10 b.reverse`.
- `IsMember n` means some valid truncation has factorial sum equal to `n`.
- `seq` is the set of members. `0` is excluded because `Nat.digits 10 0 = []`.
- `FiniteSequence` is `seq.Finite`. `InfiniteSequence` is `seq.Infinite`.
- `finite_or_infinite : seq.Finite ∨ seq.Infinite` is proved by cases on `seq.Finite`, using `Set.Infinite s = ¬ s.Finite`.
- Deciding which side holds remains open.
- Factorions are the one-digit-block case. `factorion_mem` proves that every factorion is a member.

## Literature step map

1. Read the OEIS definition of A182478. — [OEIS A182478](https://oeis.org/A182478)
2. Use the example `6402374184741226 = 6!+4!+(02)!+3!+7!+4!+18!+4!+7!+4!+12!+2!+6!` to fix block parsing. — OEIS example
3. Treat A014080 as the one-digit subsequence. — [OEIS A014080](https://oeis.org/A014080)

## Ideas generated

- Prove `FiniteSequence` or `InfiniteSequence` — `Research/ideas/constructions/prove-a182478-finite-or-infinite.md`
- Leading-largest members are finite — `Research/ideas/leading-bounds/leading-largest-finite.md`
- Trailing-largest members are finite — `Research/ideas/trailing-bounds/trailing-largest-finite.md`

## Open points

- Prove finiteness or infiniteness of `seq`.
- Prove the leading-largest and trailing-largest finiteness claims.
