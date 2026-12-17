# Area: project-infrastructure

## Scope

Repository layout, Lean toolchain, Lake, `just` recipes, and research-note organization.

## Current understanding

- Template project named `Project`, Lean `v4.33.1`, Mathlib `v4.33.1`.
- Research memory lives in `Research/`, organized by session, area of expertise, and ideas.
- Idea notes live in `Research/ideas/<category>/`. The categories are `radix-factorions`, `constructions`, `leading-bounds`, `trailing-bounds`, `membership-classes`, `hierarchy`, and `local-constraints`. `Research/ideas/inbox.md` and `Research/index.md` group the notes the same way. The researcher skill files a new idea in the matching category.
- The `lean-math-researcher` skill writes examination notes after each request.
- `Project.lean` imports `Project.A182478`, `Project.A182478.EdgeLink`, `Project.A182478.LargeRemainder`, `Project.A182478.LeadingLargest`, `Project.A182478.LeadingValue`, `Project.A182478.Palindromic`, `Project.A182478.PivotClass`, `Project.A182478.TrailingLargest`, and `Project.Example`.
- The palindromic module is split into `Project/A182478/Palindromic/Basic.lean`, `Suffix.lean`, `Leading.lean`, `Trailing.lean`, `TwoBlock.lean`, `ThreeBlock.lean`, `NBlock.lean`, and `BlockCount.lean`. `Project/A182478/Palindromic.lean` imports the block-count module.
- `.cursor/skills/split-large-files/SKILL.md` describes how to split a source file of 2500 lines or more.
- The middle-band proofs live under `Project/A182478/MiddleBandTight/`. `Project.lean` currently leaves `Project.A182478.MiddleBandTight` commented out, so a project build does not elaborate those modules.
- `Project.lean` imports `Project.A182478.FactorialRanking`, `Project.A182478.FactorialHierarchy`, and `Project.A182478.FactorialRankingPivot`. `lake build Project` succeeds with those modules. `just check` currently fails `mk_all --check` because the middle-band imports remain commented out.
- The installed toolchain is Lean `v4.33.1`. The external construction file targets Lean `v4.35.0`, which is not installed. Compilation of that file is unchecked. The project toolchain and Mathlib stay at `v4.33.1`.
- `Project.lean` imports the trailing-construction modules. `lake build Project` succeeds with those modules.
- `Project.lean` imports `Project.BlockFactorion`. The new modules live under `Project/BlockFactorion/`, and the existing `Project/A182478/` files stay in place.
- The class facts live under `Project/Workspace/`. `Project/A182478/` keeps the previous module paths as re-export umbrellas. `Project.lean` imports `Project.Workspace`. `lake build Project` succeeds with this layout.
- `Project/Workspace.lean` imports `Project.Workspace.Palindromic.Bushuev`. `lake build Project` succeeds with that module.
- `README.md` opens with concatenation theory, the membership and placement questions, and the Workspace / Generalization split, then keeps the proved A182478 discoveries and the template sections.
- `Project.lean` imports `Project.Generalization`. Block-factorion modules live under `Project/Generalization/BlockFactorion`. Specific proofs stay in `Project/Workspace`.
- The researcher skill and reference tell new general sets to start in `Project/Generalization` and specific numeric arguments to stay in `Project/Workspace`.
- `Project/A182478` is removed. Those files were import-only re-exports. Proofs are imported from `Project/Workspace`. `Project.lean` imports `Project.Workspace` and `Project.Generalization`. The middle-band imports stay commented under `Project.Workspace.LeadingLargest.MiddleBandTight`. `lake build Project` succeeds.

## Examination links

- 2026-12-13T1054-skill-setup / [01: Current project state](../../sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md)
- 2026-12-13T1054-skill-verify / [01: Skill and Research layout](../../sessions/2026-12-13T1054-skill-verify/examinations/01-skill-layout.md)
- 2026-12-13T1102-a182478 / [01: A182478 encoding](../../sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md)
- 2026-12-13T1652-large-remainder / [02: Packed remainder bound and residual comparison](../../sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md)
- 2026-12-13T1652-large-remainder / [14: Reversal transfer between the edge classes](../../sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md)
- 2026-12-13T1652-large-remainder / [16: Palindromic constraints and finite subclasses](../../sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md)
- 2026-12-13T1652-large-remainder / [28: Split of the palindromic module](../../sessions/2026-12-13T1652-large-remainder/examinations/28-palindromic-file-split.md)
- 2026-12-13T1652-large-remainder / [30: Palindromic finiteness from finite block counts](../../sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md)
- 2026-12-13T2053-middle-band-tight / [02: Build cost of the middle-band proofs](../../sessions/2026-12-13T2053-middle-band-tight/examinations/02-build-cost-and-pause.md)
- 2026-12-14T0137-factorial-ranking-side-sum / [06: Ranking on pivot-tree sides](../../sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/06-pivot-tree-link.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [04: Literature construction and definition check](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [06: Formalization of the trailing construction](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [07: Central questions for block factorions](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/07-blockfactorion-questions.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [09: Named constructions and the remainder](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/09-named-constructions-remainder.md)
- 2026-12-14T0224-bidirectional-pivot-construction / [10: Workspace layout for class facts](../../sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/10-workspace-folder-layout.md)
- 2026-12-14T0355-palindromic-bushuev-ideas / [01: Palindromic members from Bushuev ideas](../../sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md)
- 2026-12-14T2321-rewrite-project-readme / [01: README project explanation and discoveries](../../sessions/2026-12-14T2321-rewrite-project-readme/examinations/01-readme-project-discoveries.md)
- 2026-12-15T2120-concatenation-theory-layout / [01: Concatenation theory layout](../../sessions/2026-12-15T2120-concatenation-theory-layout/examinations/01-concatenation-layout.md)
- 2026-12-17T0018-categorize-ideas / [01: Idea categories](../../sessions/2026-12-17T0018-categorize-ideas/examinations/01-idea-categories.md)
- 2026-12-15T2120-concatenation-theory-layout / [03: Remove the A182478 re-export folder](../../sessions/2026-12-15T2120-concatenation-theory-layout/examinations/03-remove-a182478-reexports.md)
