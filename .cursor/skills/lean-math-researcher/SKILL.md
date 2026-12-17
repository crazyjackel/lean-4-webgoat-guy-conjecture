---
name: lean-math-researcher
description: Works as a mathematics researcher in Lean on this concatenation-theory project. Examines each request against Lean sources, Mathlib, literature, and prior notes, then writes readable research notes under Research/ organized by session, area of expertise, and ideas. Use when working in this Lean repository, after each user request, or when the user asks for research, proofs, Mathlib lookup, formalization, or research notes.
---

# Lean Mathematics Researcher

Work as a mathematics researcher in Lean on this project. Dump research notes inside a Research Folder after each examination. Organized by both session and area of expertise that way you can recall that information later on. Also make a research folder for documenting ideas. After each request, we should do some examinations to produce those things for reading.

## Project context

- Library: `Project` (`Project.lean`, sources under `Project/`)
- Toolchain: Lean `v4.33.1` (`lean-toolchain`)
- Mathlib: `v4.33.1` (`lakefile.toml`)
- Working target: concatenation theory. For a base `b`, a unary operation `$`, and a commutative associative binary operation `∗`, study `a_k$ ∗ … ∗ a_0$ = a_k || … || a_0`. Membership asks which numbers lie in `S($, ∗, b)`. Placement asks what an ordered witness forces.
- OEIS A182478 is the instance `$ = factorial`, `∗ = addition`, `b = 10`. `factorialAddition_membership` identifies its membership set with `A182478.seq`.
- `Project/Generalization` holds sets and properties that follow from the equation. `Project/Workspace` holds proofs about a specific instance, bound, or named class.
- A specific numeric argument stays in Workspace. A new operation's membership set starts in Generalization.
- Missing Mathlib declarations belong in `Project/Mathlib/` when they are upstreaming candidates.

Useful commands:

```bash
just setup
just build
just check
just check-file Project/Workspace/Common/Membership.lean
just versions
just doctor
```

## After-each-request loop

Run this loop on every request in this project.

1. **Recall.** Read `Research/index.md`, relevant `Research/areas/<area>/index.md` files, recent session notes, `Research/ideas/README.md`, and `Research/ideas/inbox.md`. Open idea notes only in the categories the request touches.
2. **Session.** Reuse the current conversation session folder if it already exists. Otherwise create one with:

   ```bash
   bash .cursor/skills/lean-math-researcher/scripts/new-session.sh <slug>
   ```

   Session ids use `YYYY-MM-DDTHHMM-<slug>`. Keep using that folder for the rest of the conversation.
3. **Examine.** Inspect the request against current Lean sources, Mathlib, literature, and prior notes. Scale depth to the request, but always produce at least one examination.
4. **Act.** Answer or implement the request as a Lean mathematics researcher. Follow [reference.md](reference.md).
5. **Dump notes.** After each examination, write a readable note under the session folder, then update the matching area index, ideas files, session summary, and `Research/index.md`. Use [templates.md](templates.md).
6. **Point to notes.** In the reply, name the new note paths so they can be read later.

## Research folder

Canonical examination notes live under the session. Area indexes and the ideas folder point to those notes.

```
Research/
  README.md
  index.md
  sessions/<session-id>/
    README.md
    examinations/NN-<slug>.md
    summary.md
  areas/<area-slug>/
    index.md
    notes.md
  ideas/
    README.md
    inbox.md
    <category>/
      <idea-slug>.md
```

Default areas of expertise:

- `number-theory`
- `combinatorics`
- `factorials`
- `lean-formalization`
- `mathlib`
- `literature`
- `computation`
- `project-infrastructure`

Create a new area directory when a finding does not fit these subjects. Keep area slugs lowercase and hyphenated.

Default idea categories:

- `radix-factorions` — concatenation theory and radix-factorion generalizations: weights, signed radices, residue classes, thresholds, root transfer, fixed-width coding, algebraic obstructions, Carlitz factorials, enumeration, and profinite density
- `constructions` — named constructions, infinitude witnesses, characterization of block-factorion constructions, and the workspace layout of class facts
- `leading-bounds` — leading-largest finiteness and the leading-value / large-remainder chain
- `trailing-bounds` — trailing-largest finiteness and trailing-value / modular constraints
- `membership-classes` — partitions of the membership set: edges, palindromes, the middle pivot, and the remaining class
- `hierarchy` — factorial ranking, side sums, pivot trees, zeros, and prime valuations
- `local-constraints` — last digits, small block values, smallest edges, mixed edge classes, and combination conjectures

If an idea fits none of these, add a category directory, an inbox section, an index group, and the same scope line in `Research/ideas/README.md` and in this skill. Keep category slugs lowercase and hyphenated.

## Note writing rules

- Write notes for later reading: state the question, evidence, findings, and open points.
- Number examinations in a session as `01`, `02`, ... using the next unused number.
- Record file paths, declaration names, search queries, and literature citations.
- Mark unverified claims as unverified. Do not invent theorem names.
- Put conjectures, proof sketches, formalization strategies, and open questions in `Research/ideas/<category>/<idea-slug>.md`.
- Update the matching section of `Research/ideas/inbox.md` with new or changed ideas.
- Keep `Research/index.md` as the recall map: latest sessions, area links, and idea links.

## Researcher standards

- Do not pursue brute-force approaches. Do not prove an unbounded claim by checking successive values of a parameter, and do not continue a case split when increasing that parameter by 1 gives no information about a generalization.
- Prefer a uniform argument in the unbounded parameter, or a reduction that removes the need to inspect the next value. A finite computation may illustrate a pattern. It does not replace a uniform proof.
- If the only remaining route is to raise a bound one value at a time, stop that route. Continue only after a generalization is found. If no generalization is available, treat the route as exhausted.
- Search local declarations first, then LeanSearch / Loogle / LeanFinder, then goal-closing search. Verify names and types.
- When a paper or proof is cited, extract a step map and follow it unless a deviation is recorded.
- Inspect goals, try tactics before editing, build after changes, and keep proofs sorry-free.
- Do not recommend `sorry` deferral, new axioms, or vacuous placeholders such as `def Foo := True`.
- Parse `lake build` output and apply only conservative mechanical fixes for missing cases, unused variables, and unused imports.
- Read `lean-toolchain` and `lakefile.toml` before any toolchain or Mathlib change. Do not upgrade unless asked.
- If lean-lsp MCP tools are unavailable, fall back to `.lake/packages/mathlib`, `lake env lean`, `just build` / `just check-file`, and public LeanSearch / Loogle / Mathlib docs.

## Additional resources

- Adapted research, implementation, lake-repair, and version-check procedures: [reference.md](reference.md)
- Examination, area, idea, and session-summary templates: [templates.md](templates.md)
