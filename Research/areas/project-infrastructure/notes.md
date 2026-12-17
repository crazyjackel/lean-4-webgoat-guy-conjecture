# Notes: project-infrastructure

## 2026-12-17 — Idea categories

- Source: `Research/sessions/2026-12-17T0018-categorize-ideas/examinations/01-idea-categories.md`
- Summary: The 60 idea notes live in seven category folders. The inbox, the research index, and the researcher skill use those categories.

## 2026-12-14 — Project README rewrite

- Source: `Research/sessions/2026-12-14T2321-rewrite-project-readme/examinations/01-readme-project-discoveries.md`
- Summary: `README.md` now explains the A182478 project and its main proved discoveries, then keeps the Lean 4 template setup, layout, and blueprint material.

## 2026-12-14 — Palindromic Bushuev module

- Source: `Research/sessions/2026-12-14T0355-palindromic-bushuev-ideas/examinations/01-palindromic-bushuev-ideas.md`
- Summary: `Project/Workspace.lean` imports `Project.Workspace.Palindromic.Bushuev`. `lake build Project` succeeds with that module.

## 2026-12-14 — Trailing-construction modules imported

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/06-formalize-trailing-construction.md`
- Summary: `Project.lean` imports the translation, covering, construction, and infinitude modules. `lake build Project` succeeds. The toolchain remains Lean `v4.33.1`.

## 2026-12-14 — External construction toolchain left unchecked

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/04-literature-construction-definition-check.md`
- Summary: Only Lean `v4.33.1` is installed. The external construction targets Lean `v4.35.0` and Mathlib `v4.35.0`, so its compilation is unchecked. This project's toolchain and Mathlib were left unchanged.

## 2026-12-14 — Ranking modules imported

- Source: `Research/sessions/2026-12-14T0137-factorial-ranking-side-sum/examinations/06-pivot-tree-link.md`
- Summary: `Project.lean` imports the factorial ranking modules and keeps the middle-band imports commented out. `lake build Project` succeeds. `just check` fails `mk_all --check` because those commented imports differ from the generated root file.


## 2026-12-13 — Middle-band modules left out of the project build

- Source: `Research/sessions/2026-12-13T2053-middle-band-tight/examinations/02-build-cost-and-pause.md`
- Summary: `Project.lean` currently leaves `Project.A182478.MiddleBandTight` commented out, and the aggregator imports of the split middle-band modules are commented out, so a project build does not elaborate those proofs.


## 2026-12-13 — Research memory layout

- Source: `Research/sessions/2026-12-13T1054-skill-setup/examinations/01-project-state.md`
- Summary: Later sessions should start from `Research/index.md`, then read the relevant area indexes and recent session notes before examining a new request.

## 2026-12-13 — Skill layout verified

- Source: `Research/sessions/2026-12-13T1054-skill-verify/examinations/01-skill-layout.md`
- Summary: The researcher skill, session helper, and seeded Research layout can store examination notes for later recall.

## 2026-12-13 — Large remainder module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/02-packed-remainder-residual.md`
- Summary: `Project/A182478/LargeRemainder.lean` is imported from `Project.lean` after `just mk-all`. `just check` builds the project with that module.

## 2026-12-13 — Edge link module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/14-edge-reversal-transfer.md`
- Summary: `Project/A182478/EdgeLink.lean` is imported from `Project.lean`. `just check` builds the project with that module.

## 2026-12-13 — Palindromic module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/16-palindromic-constraints.md`
- Summary: `Project/A182478/Palindromic.lean` is imported from `Project.lean`. `just check` builds the project with that module.

## 2026-12-13 — Palindromic module split

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/28-palindromic-file-split.md`
- Summary: `Project/A182478/Palindromic.lean` is split into modules under `Project/A182478/Palindromic/`, each under 2500 lines. The original module imports the n-block module. The split procedure is recorded in `.cursor/skills/split-large-files/SKILL.md`.

## 2026-12-14 — Workspace class layout

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/10-workspace-folder-layout.md`
- Summary: The A182478 facts are grouped under `Project/Workspace/` by common use and by named construction. Previous `Project.A182478` paths re-export the moved modules. `lake build Project` succeeds.

## 2026-12-14 — BlockFactorion layer

- Source: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/07-blockfactorion-questions.md`
- Summary: `Project/BlockFactorion.lean` imports the characterization modules. `Project.lean` imports `Project.BlockFactorion`. Existing `Project/A182478` files remain in place. `lake build Project` succeeds with the new layer.

## 2026-12-13 — Palindromic block-count module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md`
- Summary: `Project/A182478/Palindromic/BlockCount.lean` holds the block-count declarations. `Project/A182478/Palindromic.lean` imports that module. `Project.lean` imports `Project.A182478.Palindromic.BlockCount`.
