# Examination 06: Last-digit classes modulo 10, 2, and 5

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:52:00+00:00
- Areas: number-theory, factorials, lean-formalization
- Request: Record the last-digit classes modulo `10`, and the classes modulo `2` and modulo `5`.

## Question

How does a last digit determine the modular class of the member, and which counts of the surviving values must occupy that class?

## Prior notes consulted

- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`: the surviving-value congruences for each modulus.

## Evidence

- Sources inspected: `Project/A182478/PrimeFactorialModuli.lean`
- Searches: last-digit residues modulo `2` and modulo `5`
- Commands: `just check-file Project/A182478/PrimeFactorialModuli.lean`, `just check`

## Findings

- The last digit is the class modulo `10`. For a witnessing truncation, that class is `smallFactorialSum bs % 10`. This is proved as `last_digit_class_mod10`.
- Each last digit `L` is the class `A + 2B + 6C + 4D ≡ L (mod 10)`.
- The last digit determines the class modulo `2`, because `2` divides `10`. This is proved as `last_digit_mod2_eq`.
- The class modulo `2` is the parity of `A`. An even last digit requires `A` even. An odd last digit requires `A` odd. This is proved as `last_digit_class_mod2` and `last_digit_class_mod2_of_last_digit`.
- The last digit determines the class modulo `5`, because `5` divides `10`. This is proved as `last_digit_mod5_eq`.
- The class modulo `5` is `smallFactorialSum bs % 5`, and it equals `(A + 2B + C + 4D) % 5`. This is proved as `last_digit_class_mod5` and `last_digit_class_mod5_eq_counts`.
- A last digit determines this class: digits `0` and `5` are class `0`, digits `1` and `6` are class `1`, digits `2` and `7` are class `2`, digits `3` and `8` are class `3`, and digits `4` and `9` are class `4`.
- The last-digit class modulo `5` read from the last digit is recorded as `last_digit_class_mod5_of_last_digit`.
- The classes modulo `2` and modulo `5` are the two factors of the class modulo `10`. The classes modulo `3`, `4`, `6`, `8`, and `9` constrain the member itself, and they limit the same counts.
- These classes limit the counts of the surviving values. They do not bound those counts.

## Literature step map

Not applicable.

## Ideas generated

- Last-digit control by values underneath 5! — `Research/ideas/local-constraints/last-digit-under-five-factorial.md`

## Open points

- The last-digit classes limit the counts. They do not decide whether a member with last digit `0` must contain a block of value less than `5`.
