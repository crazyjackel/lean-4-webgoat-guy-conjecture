# Idea: Last-digit control by values underneath 5!

- Status: active
- Areas: number-theory, factorials
- Origin: `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md`

## Statement

A block value underneath `5!` is a value less than `5`. Those factorials are less than `5!`, and every value at least `5` has factorial at least `5!`.

Values less than `5` control the last digit completely: a witnessing truncation satisfies `n % 10 = smallFactorialSum bs % 10`. A block of value at least `5` contributes `0` to the last digit.

If every block value is at least `5`, then `smallFactorialSum bs = 0` and the last digit is `0`. A member whose last digit is not `0` therefore has a block of value less than `5` in every witnessing truncation.

A last digit of `0` means the values less than `5` contribute a multiple of `10`. That control does not by itself force such a block to occur.

For last digit `L`, if `A` counts blocks of value `0` or `1`, `B` counts value `2`, `C` counts value `3`, `D` counts value `4`, and `E` counts value `5`, then `A + 2B + 6C + 4D ≡ L (mod 10)`. The count `A` matters modulo `10`, and `B`, `C`, and `D` matter modulo `5`. Each last digit is produced by `125` residue classes.

The same counts occupy modular classes. Modulo `2`, `n ≡ A`. Modulo `3`, `n ≡ A + 2B`. Modulo `4`, `n ≡ A + 2B + 2C`. Modulo `5`, `n ≡ A + 2B + C + 4D`. Modulo `6`, `n ≡ A + 2B`. Modulo `8`, `n ≡ A + 2B + 6C`. Modulo `9`, `n ≡ A + 2B + 6C + 6D + 3E`. Modulo `10`, `n ≡ A + 2B + 6C + 4D`. The last digit is the class modulo `10`. Its classes modulo `2` and modulo `5` are the two factors of that class. These classes limit the counts of the surviving values.

## Motivation

The last digit is the part of the member controlled by the small factorials. A nonzero last digit cannot be produced by blocks of value at least `5`.

## Next check

Decide whether a member with last digit `0` must contain a block of value less than `5`. The modular classes limit the counts of the surviving values, and they do not bound those counts. If every last-digit class of a category is finite, then the category is finite.
