# Notes: project-infrastructure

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

## 2026-12-13 — Palindromic block-count module

- Source: `Research/sessions/2026-12-13T1652-large-remainder/examinations/30-palindromic-block-count-implication.md`
- Summary: `Project/A182478/Palindromic/BlockCount.lean` holds the block-count declarations. `Project/A182478/Palindromic.lean` imports that module. `Project.lean` imports `Project.A182478.Palindromic.BlockCount`.
