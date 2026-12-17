# Examination 01: Concatenation theory layout

- Session: 2026-12-15T2120-concatenation-theory-layout
- Date: 2026-12-15T21:20:00-00:00
- Areas: literature, combinatorics, lean-formalization, project-infrastructure
- Request: Reframe the project around concatenation theory, move the block-factorion constructions under Generalization, and point idea next checks at membership or placement.

## Question

How should the equation `a_k$ ∗ … ∗ a_0$ = a_k || … || a_0` sit in the library, and which existing proofs stay specific to `S(factorial, +, 10)`?

## Prior notes consulted

- `Research/index.md`: A182478 infinitude, the Bushuev family, and the signed-radix residue results are already proved.
- `Research/ideas/inbox.md`: placement bounds and membership infinitude are recorded as separate idea files.
- `Research/sessions/2026-12-14T2327-radix-factorions-paper/summary.md`: signed-radix factorial addition stays a specific instance.

## Evidence

- Sources inspected: `Project/Generalization/Concatenation/Basic.lean`, `Questions.lean`, `Factorial.lean`, `Project/Generalization/BlockFactorion/Construction.lean`, `Questions.lean`, `Project.lean`, `README.md`, `.cursor/skills/lean-math-researcher/SKILL.md`, `.cursor/skills/lean-math-researcher/reference.md`.
- Searches: imports of `Project.BlockFactorion` after the move.
- Commands: `lake build Project.Generalization.Concatenation.Factorial` succeeded. `lake build Project` completed successfully.

## Findings

- `Concatenation.Problem` records a base at least `2`, a unary `ℕ → ℕ`, and a binary operation with commutativity and associativity. `membership` is the set of numbers that have a nonempty legal block witness whose flattened digits are the base digits of the number and whose folded unary images equal the number. Verified by the module text.
- `factorialAddition` uses `Nat.factorial`, addition, and base `10`. `factorialAddition_membership` proves `membership factorialAddition = A182478.seq`. Verified by `lake build Project.Generalization.Concatenation.Factorial`.
- `Concatenation.NamedConstruction (S : Set ℕ)` keeps the field name `subset_seq`. `BlockFactorion.NamedConstruction` is that structure at `A182478.seq`. `CoveredBy`, `ClassifiedByFiniteness`, `RemainderAfter`, `RemainderInfinite`, and `InfiniteOutside` are abbreviations of the general statements at that set. The class files under `Project/Generalization/BlockFactorion/Classes` keep their existing proofs.
- `Project/BlockFactorion` is absent. The modules live under `Project/Generalization/BlockFactorion`, and `Project.lean` imports `Project.Generalization`. Specific decimal, palindromic, pivot, and signed-radix proofs stay in `Project/Workspace`.
- The README opening states the equation, the membership and placement questions, and the Workspace / Generalization split, then keeps the proved A182478 discoveries and the template sections.
- Every idea file under `Research/ideas/` except the inbox and the ideas README now has a next check that asks a membership question or a placement question inside `S(factorial, +, 10)`. Settled infinitude and small-value finiteness record that the original question is answered and name the placement question that remains.

## Literature step map

Not applicable.

## Ideas generated

- Concatenation theory — `Research/ideas/radix-factorions/concatenation-theory.md`

## Open points

- Placement coverage of `S(factorial, +, 10)` and infinitude of the remainders after the Bushuev family remain open.
- A membership proof for a unary other than factorial, or a binary other than addition, has not been started.
