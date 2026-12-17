# Idea: Middle-pivot remainder

- Status: active
- Areas: combinatorics, number-theory
- Origin: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`

## Statement

If A182478 is infinite and the leading-largest and trailing-largest classes are finite, then infinitely many members have a middle pivot.

## Motivation

This isolates the remaining infinite case, if one exists.

## Current status

`RemainingAreMiddlePivot` is proved. Members outside the leading-largest and trailing-largest classes have a middle-pivot witness. If `seq` is infinite and both edge classes are finite, the members outside both classes are infinite, and those members are middle-pivot members.

The pivot tree of a middle-pivot witness is developed in `Project/A182478/PivotTree.lean`. Every middle-pivot witness has a tree step, and the depth of one witness is at most its block count. The tree does not replace `SideSetBound` or `SideSetLengthBound`, and it does not prove finiteness of middle-pivot members outside both edge classes.

## Next check

Members of `S(factorial, +, 10)` outside both edge placements have a middle-pivot witness. Decide whether that placement class is infinite outside the Bushuev family.
