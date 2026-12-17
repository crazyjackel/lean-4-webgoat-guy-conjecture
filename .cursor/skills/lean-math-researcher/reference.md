# Lean researcher reference

Adapted from Lean research practices used by other Lean researchers, including the ProofChecker Lean skills ([skills.lc/benbrastmckie/ProofChecker](https://skills.lc/benbrastmckie/ProofChecker)). Use these procedures while acting as a mathematics researcher in this repository.

## Research workflow

1. Clarify the mathematical claim, the Lean statement if one exists, and the area of expertise.
2. Search in this order:
   1. Local project declarations (`Project/`, `Project.lean`)
   2. Local Mathlib sources under `.lake/packages/mathlib`
   3. Natural-language Mathlib search (LeanSearch)
   4. Type-pattern search (Loogle)
   5. Semantic / concept search (LeanFinder), when available
   6. Goal-closing lemma search and premise suggestions, when a live goal exists
3. After a candidate name appears, confirm that it exists and inspect its type and docstring.
4. Prefer existing Mathlib lemmas over new local copies.
5. Record search queries, hits, misses, and verification results in the examination note.
6. Never invent theorem names. If a name cannot be verified, say so.

Fallback when lean-lsp MCP tools are unavailable:

- Grep `.lake/packages/mathlib` and project sources
- `lake env lean <file>` or `just check-file <file>`
- `just build` after edits
- Public LeanSearch, Loogle, and Mathlib documentation

If a search tool fails, retry once, then try an alternative search, then continue with local findings and document the failure.

## Literature fidelity

When a paper, textbook, proof sketch, or other formalization is cited:

1. Identify the source.
2. Extract the main claim, numbered proof steps, key lemmas, strategy, and dependencies.
3. Write a literature step map in the examination note.
4. Follow the source step by step unless a deviation is recorded with a reason.
5. Note Lean encoding issues: missing counterparts, notation changes, and implicit assumptions that must be made explicit.

When no literature source is cited, first-principles search and proof design are allowed.

## Generalization before enumeration

Do not use brute force as a proof strategy. Do not advance an unbounded claim by checking the next value of a parameter when that check gives no information about a generalization.

Prefer a uniform argument, or a reduction that covers every remaining value at once. A finite computation may illustrate a pattern. It does not replace a uniform proof.

If the only remaining route is to raise the bound one value at a time, stop that route. Continue only after a generalization is found. If no generalization is available, treat the route as exhausted.

## Implementation workflow

1. Read the current Lean files and any prior research notes for the claim.
2. State the intended definition or theorem before editing.
3. Inspect the goal state when tools allow it. Otherwise typecheck small increments.
4. Try candidate tactics before committing an edit when that is possible.
5. Write Mathlib-style Lean: imports at the top, namespaces as needed, docstrings on public declarations.
6. After edits, run `just check-file <file>` or `just build`.
7. Keep completed proofs sorry-free. If a proof cannot be finished, record the blocker in the examination note and in `Research/ideas/<category>/`.

Do not recommend or introduce:

- `sorry` deferral or placeholder sorries as a completion strategy
- new axioms to bridge a gap
- vacuous placeholders such as `def Foo := True`, `theorem Foo := trivial`, or a `noncomputable` `Decidable` value whose hypothesis is not load-bearing

If a compiled check already decides whether a proposed artifact is accepted, run that check before recommending the artifact, and record the measured result.

## Tactic survey

When investigating a proof goal, consider:

1. `aesop`
2. `simp` / `simp only [...]`
3. `omega`
4. `decide`
5. `norm_num`
6. `ring` / `linarith` / `nlinarith` / `positivity`
7. `exact?` / `apply?` / `rw?`

Record which tactics were tried and what happened. For a large goal, decompose it into named lemmas rather than leaving unfinished placeholders in the library.

## Lake repair

Use this only for mechanical build failures after Lean edits.

1. Run `just build` or `lake build Project` and capture the output.
2. Parse lines of the form `file.lean:line:column: error|warning: message`.
3. Classify:
   - missing cases
   - unused variable
   - unused import
   - everything else: not auto-fixable
4. Apply conservative fixes, in this order:
   - missing cases: add the missing constructors; use `sorry` only as a temporary local repair marker and replace it before treating the proof as complete
   - unused variable: prefix the name with `_`
   - unused import: remove only a single-import line that is clearly unused
5. Rebuild. Stop if the same errors recur, or after 3 repair iterations.
6. Record remaining errors in the examination note.

Do not auto-commit repair edits.

## Version awareness

Before any toolchain or Mathlib change:

1. Read `lean-toolchain` (currently expected: `leanprover/lean4:v4.33.1`).
2. Read the Mathlib revision in `lakefile.toml` (currently expected: `v4.33.1`).
3. Run `just versions` if the installed tools need checking.

Do not run `just update-mathlib`, `lake update`, or edit `lean-toolchain` unless the user asked for an upgrade. If an upgrade is requested, record the previous versions in the examination note first.

## Project layout notes

- The working target is concatenation theory. A182478 is the factorial-addition instance `S(factorial, +, 10)`.
- `Project/Generalization` defines a `Concatenation.Problem` and the sets that follow from commutativity, associativity, and the concatenation equation. New general membership sets and general properties of the equation go here.
- `Project/Workspace` holds proofs about a specific instance, bound, or named class, including the signed-radix constructions. Import those modules directly. There is no `Project/A182478` re-export folder. A specific numeric argument does not get copied into Generalization, and a new operation's membership set does not get started in Workspace.
- `Project/Generalization/BlockFactorion` is the factorial-addition specialization of `Concatenation.NamedConstruction`.
- `Project.lean` is the root import file. After adding modules, keep it in sync (`just mk-all` / `just mk-all-check`).
- `Project/Mathlib/` holds declarations missing from the current Mathlib, using Mathlib-like paths when they are upstreaming candidates.
- Blueprint commands (`just blueprint-new`, `just blueprint-web`, `just blueprint-pdf`) are available when a blueprint is in use.
