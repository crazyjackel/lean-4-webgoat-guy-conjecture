# Examination 10: Workspace layout for class facts

- Session: 2026-12-14T0224-bidirectional-pivot-construction
- Date: 2026-12-14T02:49:00+00:00
- Areas: project-infrastructure, lean-formalization, combinatorics
- Request: Reorganize the A182478 facts into class-oriented folders, and place that layout under `Project/Workspace`.

## Question

How should the existing A182478 facts be grouped by the constructions they serve, and where should those modules live?

## Prior notes consulted

- `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/09-named-constructions-remainder.md`: the named constructions and the facts each class module imports.
- `Research/areas/project-infrastructure/index.md`: the previous layout under `Project/A182478/`.

## Evidence

- Sources inspected: `Project/A182478.lean`, `Project/A182478/`, `Project/BlockFactorion/`, `Project.lean`
- Searches: imports, mixed files, and declarations shared by several classes
- Commands: `lake build Project` succeeded after the move

## Findings

- The reorganized facts live under `Project/Workspace/`. The folder name is `Workspace`. Verified by the directory layout and the build.
- `Project/Workspace/Common/` holds membership, digit length, digit bounds, factorial comparison, modular constraints, reversal, least-significant witnesses, ranking, hierarchy, digit cost, and examples. Verified by the build.
- Class folders hold the facts for factorions, single-block members, small-value members, leading-largest members, trailing-largest members, the Bushuev construction, middle-pivot members, centered pivots, and palindromic members. Verified by the build.
- Shared folders hold the pivot split, the edge link, smallest-edge facts, prime-factorial moduli, last-digit classes, and combination results. Verified by the build.
- Declaration names, statements, proofs, and the `A182478` namespace are preserved. Verified by the successful build of the moved modules.
- The previous `Project.A182478` module paths remain as re-export umbrellas. `Project.lean` still imports those paths, and it also imports `Project.Workspace`. Verified by the build.
- BlockFactorion class modules import the matching Workspace folders. Verified by the build.
- The middle-band imports remain commented out. The paused modules now live under `Project/Workspace/LeadingLargest/MiddleBandTight/`.
- Every resulting source file is under 2500 lines. The largest moved file is `Project/Workspace/LeadingLargest/Remainder.lean` at 2272 lines.

## Literature step map

Not applicable.

## Ideas generated

- Workspace layout for class facts — `Research/ideas/constructions/workspace-class-layout.md`

## Open points

- The old module paths remain as umbrellas so existing imports continue to compile.
- Middle-band modules remain paused.
