# Idea: Centered pivot construction

- Status: active
- Areas: combinatorics, computation
- Origin: `Research/sessions/2026-12-13T1102-a182478/examinations/02-pivot-statements.md`

## Statement

Study members whose largest block is in the exact center, with equally many blocks on each side. The example `6402374184741226` has repeated factorial values on both sides of the pivot.

## Motivation

A centered construction could produce many members, or show that such patterns are rigid.

## Current status

The witness `6|4|02|3|7|4|18|4|7|4|12|2|6` of `6402374184741226` is a centered pivot. Verified by `centeredPivot_A5`. Both sides are middle-pivot, so the pivot tree branches. The left side has maximum `7!`, and the right side has maximum `12!`. The value `4` occurs on both sides of the pivot. The branches end at leading-largest, trailing-largest, or singleton sides.

On this witness, the two sides share `6` once, `4` twice, `7` once, and `2` once. The unmatched values are `3` on the left and `12` on the right. The left sum minus `3!` equals the right sum minus `12!`. This subtraction is proved by `sideSum_subtraction_A5`. The multiplicity of the maximal value `18` equals `6402374184741226 / 18!`.

## Next check

The centered-pivot construction is named in `Project/BlockFactorion/Classes/CenteredPivot.lean`, and `6402374184741226` is recorded by `mem_centeredPivot_A5`. Compare left and right block values around the largest block in known centered examples, and decide whether a centered pivot forces a rigid side-set pattern.
