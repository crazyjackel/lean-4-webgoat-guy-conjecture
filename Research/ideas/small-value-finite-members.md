# Idea: Small-value finite members

- Status: formalized
- Areas: combinatorics, factorials, number-theory, lean-formalization
- Origin: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/09-small-value-finite-members.md`

## Statement

A member belongs to `SmallValueMembers B` when some witnessing truncation has every block value at most `B`. A witnessing truncation whose block values are all at most `9` satisfies `n ≤ digitLength n * 9!`, even when the blocks carry padding zeros. The digit length is then bounded, so `SmallValueMembers 9` is finite.

The same argument with `4! = 24` shows that `SmallValueMembers 4` is finite, and that class is contained in `SmallValueMembers 9`. Every one-digit-block member belongs to `SmallValueMembers 9`.

A member outside `SmallValueMembers 9` has, in every witnessing truncation, a block of value at least `10`. The intersections of `SmallValueMembers 9` with the named categories, and with each last-digit class of `seq`, are finite.

## Motivation

The one-digit-block bound already uses `n ≤ digitLength n * 9!`. The same inequality holds whenever every block value is at most `9`, including padded blocks. This isolates the members that can still be infinite: those whose every witnessing truncation contains a block of value at least `10`.

## Next check

Study the remaining members whose every witnessing truncation contains a block of value at least `10`, and formalize the inclusions of maximal-value-at-most-`9` witnesses into `SmallValueMembers 9`.
