# Session summary: 2026-12-13T2144-last-digit-under-five-factorial

## Examinations

- [01: Last-digit control by values underneath 5!](examinations/01-last-digit-control.md) — values less than `5` control the last digit completely
- [02: Nonzero last digit requires a value less than 5](examinations/02-nonzero-last-digit.md) — a nonzero last digit requires a block of value less than `5`
- [03: Last digit zero](examinations/03-last-digit-zero.md) — last digit `0` is still controlled by values less than `5`, and that control does not by itself force such a block
- [04: Combinations for each last digit](examinations/04-last-digit-combinations.md) — the counts of values `0` or `1`, `2`, `3`, and `4` are limited by a congruence modulo `10` and by the parity of the count of values `0` or `1`
- [05: Modular classes for last-digit combinations](examinations/05-modular-classes.md) — the surviving-value counts occupy a residue class modulo `2`, `3`, `4`, `5`, `6`, `8`, `9`, and `10`
- [06: Last-digit classes modulo 10, 2, and 5](examinations/06-last-digit-classes.md) — the last digit is the class modulo `10`, and it determines the classes modulo `2` and modulo `5`
- [07: Last-digit classes and finite partitions](examinations/07-last-digit-finite-classes.md) — finiteness of every last-digit class implies finiteness of the category
- [08: Other finite partitions for bounding](examinations/08-other-finite-partitions.md) — residue, last-two-digit, first-digit, value, length, and count partitions share the finite-union pattern
- [09: Finite members with block values at most 9](examinations/09-small-value-finite-members.md) — members with a witness whose block values are all at most `9` are finite, and a member outside that class has a block of value at least `10` in every witnessing truncation
- [10: Small-value intersections with the named categories](examinations/10-small-value-class-intersections.md) — the intersections of `SmallValueMembers 9` with the named categories and with each last-digit class of `seq` are finite

## Areas touched

- number-theory
- factorials
- combinatorics
- lean-formalization
- mathlib
- computation

## Ideas

- Last-digit control by values underneath 5!
- Last-digit classes and finite partitions
- Small-value finite members

## Carry forward

- Values less than `5` control the last digit completely.
- A nonzero last digit requires a block of value less than `5`.
- Last digit `0` does not by itself force such a block.
- Every listed OEIS term has a block of value less than `5` in every witnessing truncation. This is computational evidence for those terms.
- For last digit `L`, the counts satisfy `A + 2B + 6C + 4D ≡ L (mod 10)`, and `A` has the same parity as `L`. Each digit is produced by `125` residue classes.
- The surviving-value counts occupy a residue class modulo `2`, `3`, `4`, `5`, `6`, `8`, `9`, and `10`. Those classes limit the counts.
- The last digit is the class modulo `10`. Its classes modulo `2` and modulo `5` are the two factors of that class.
- If every last-digit class of a category is finite, then the category is finite. A palindrome does not end in `0`.
- Residue classes, last-two-digit classes, first-digit classes, and count-residue classes share the finite-union pattern. The partitions that help bounding also constrain a value, a length, or a count.
- Members with a witness whose block values are all at most `9` are finite, including padded blocks. A member outside that class has a block of value at least `10` in every witnessing truncation.
- `SmallValueMembers 4` is finite and is contained in `SmallValueMembers 9`. One-digit-block members belong to `SmallValueMembers 9`.
- The intersections of `SmallValueMembers 9` with the named categories and with each last-digit class of `seq` are finite. This does not prove finiteness of those categories.
