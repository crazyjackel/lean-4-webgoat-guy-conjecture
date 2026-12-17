# Examination 02: Build cost of the middle-band proofs

- Session: 2026-12-13T2053-middle-band-tight
- Date: 2026-12-13
- Areas: lean-formalization, project-infrastructure, computation
- Request: Record why the middle-band proofs can exhaust the container, and pause before further builds.

## Question

Which parts of the middle-band development are expensive to elaborate, and what should stay disabled until a cheaper formalization is planned?

## Prior notes consulted

- `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/01-middle-band-discoveries.md`: the written exclusions and the open cases.
- `Research/areas/project-infrastructure/index.md`: `just check` builds `Project`, so an import from `Project.lean` elaborates every imported module.

## Evidence

- Sources inspected: `Project.lean`, `Project/A182478/MiddleBandTight.lean`, and the six modules under `Project/A182478/MiddleBandTight/`.
- Searches: `maxRecDepth`, `decide`, `norm_num`, and imports of the middle-band modules.
- Commands: no Lean build was run. The project import and the aggregator imports were commented out so a later project build does not elaborate these modules.

## Findings

- Each middle-band module sets `maxRecDepth 100000` and `maxHeartbeats 800000`. That limit lets kernel reduction recurse deeply, which is expensive on large unary numerals.
- Earlier elaboration already hit kernel deep recursion on `decide` for `10 ^ 6` and larger powers, on `decide` for products such as `(7 + 2) * 3628800`, and on `simpa` that unfolded multiplication by `3628800`. Powers of ten are now proved stepwise from `10 ^ 5 = 100000`.
- `omega` on the size-gap induction steps hit the maximum recursion depth. Those steps were rewritten with explicit natural-number inequalities.
- The leading-value `13` candidate check uses `decide` on `digitCount 1 (decimalDigits n)` for eleven-digit numbers, and `decide` on sums of factorials. Digit evaluation of those numerals is a likely source of deep kernel recursion.
- `digitLength (Nat.factorial 14)` is proved by rewriting the factorial and then using `decide`. That asks the kernel to compute the decimal length of `87178291200`.
- Factorial constants through `13!` are proved by `decide`. `14!` is proved by `norm_num [Nat.factorial]`.
- The modules are split so that a later check can elaborate one file at a time. The aggregator `Project/A182478/MiddleBandTight.lean` previously imported all six modules, and `Project.lean` imported that aggregator. Both imports are now commented out.
- `just check` runs `lake exe mk_all --check` and `lake build Project`. With the middle-band import commented out, a project build does not elaborate those modules. `mk_all --check` may still expect the root import file to list library modules. That interaction was not tested here, because no build was run.
- A direct `just check-file` of a split module would still elaborate that module. Such a check should wait until the proofs are rewritten and one small file is chosen.
- The current pause leaves the written proofs in place. They are not deleted, and they are not treated as a completed proof of `LargeRemainderMiddleBandTight`.

## Literature step map

Not applicable.

## Ideas generated

- Middle-band build isolation — `Research/ideas/leading-bounds/middle-band-build-isolation.md`

## Open points

- The middle-band proofs still need a cheaper formalization before they are elaborated again.
- `LargeRemainderMiddleBandTight` remains unproved.
- The next step waits for a plan that checks one rewritten module at a time, without raising the recursion limit as the first response.
