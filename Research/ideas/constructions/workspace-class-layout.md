# Idea: Workspace layout for class facts

- Status: formalized
- Areas: project-infrastructure, lean-formalization, combinatorics
- Origin: `Research/sessions/2026-12-14T0224-bidirectional-pivot-construction/examinations/10-workspace-folder-layout.md`

## Statement

Group the A182478 facts by the constructions they serve. Shared facts belong in common folders. Class-specific facts belong beside the named construction that uses them. The reorganized modules live under `Project/Workspace/`.

## Motivation

The BlockFactorion classes need facts grouped by construction, including the facts shared by more than one class.

## Current status

The Workspace layout is in place. Old `Project.A182478` paths re-export the moved modules. `lake build Project` succeeds.

## Next check

Keep a specific placement proof in `Project/Workspace`. Put a new membership set, or a property that follows from the concatenation equation alone, in `Project/Generalization`.
