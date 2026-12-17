# Idea: Last-digit classes and finite partitions

- Status: active
- Areas: number-theory, combinatorics
- Origin: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md`

## Statement

The last digit takes one of ten values. If every last-digit class of a category is finite, then the category is finite. The same implication holds for residue classes modulo a fixed positive modulus, for the last two digits, for the first digit, and for the count-residue classes of the surviving values.

A palindrome does not end in `0`, so palindromic finiteness follows from finiteness of the last-digit classes `1` through `9`. For a palindrome, the first-digit classes coincide with the last-digit classes.

The partitions that help bounding are those whose slices inherit a constraint on a value, a length, or a count. Last digit constrains the counts of values less than `5`. Last two digits constrain the counts of values less than `10`. A bounded leading value, trailing value, or digit length turns the corresponding slices into a finite union.

## Motivation

A category whose finiteness is open can be studied one last-digit class at a time. The last digit fixes the required count class of the surviving values.

## Next check

Finiteness of every last-digit class of a placement inside `S(factorial, +, 10)` implies finiteness of that placement. The last-digit classes of the whole membership set are already infinite, so the next check is one last-digit class of a named placement.
