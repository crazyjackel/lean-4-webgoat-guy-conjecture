# Examination 05: Modular classes for last-digit combinations

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:52:00+00:00
- Areas: number-theory, factorials, lean-formalization, mathlib
- Request: Classify the last-digit combinations by modular classes modulo `2`, `3`, `4`, `5`, `6`, `8`, `9`, and `10`.

## Question

Which residue class must the counts of the surviving block values occupy for each of these moduli, and how do those classes limit the combinations that can produce a last digit?

## Prior notes consulted

- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/01-last-digit-control.md`: values less than `5` control the last digit completely.
- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/04-last-digit-combinations.md`: the counts satisfy `A + 2B + 6C + 4D ≡ L (mod 10)`.

## Evidence

- Sources inspected: `Project/A182478/PrimeFactorialModuli.lean`, `Project/A182478/TrailingLargest.lean`
- Searches: factorial residues of the small block values
- Commands: `just check-file Project/A182478/PrimeFactorialModuli.lean`, `just check`

## Findings

- A positive modulus `m` divides `k!` whenever `m ≤ k`, by `Nat.dvd_factorial`. A block whose value is at least `m` therefore contributes `0` modulo `m`. This is proved as `blockFactorial_mod_eq_zero_of_le_value`.
- For a witnessing truncation, the member is congruent modulo `m` to the sum of the factorials of blocks whose value is less than `m`. This is proved as `member_mod_eq_valueLtFactorialSum`.
- Let `A` count blocks of value `0` or `1`, `B` count value `2`, `C` count value `3`, `D` count value `4`, and `E` count value `5`.
- Modulo `2`, values at least `2` vanish, and `n ≡ A (mod 2)`. The class `n ≡ 0 (mod 2)` requires `A` even. The class `n ≡ 1 (mod 2)` requires `A` odd. This is proved as `member_mod_two_eq_count`.
- Modulo `3`, values at least `3` vanish, and `n ≡ A + 2B (mod 3)`. The classes are `A + 2B ≡ 0, 1, 2 (mod 3)`. This is proved as `member_mod_three_eq_counts`.
- Modulo `4`, values at least `4` vanish, and `n ≡ A + 2B + 2C (mod 4)`, because `3! = 6 ≡ 2 (mod 4)`. The classes are the four residues of that sum. This is proved as `member_mod_four_eq_counts`.
- Modulo `5`, values at least `5` vanish, and `n ≡ A + 2B + 6C + 24D (mod 5)`. Since `3! ≡ 1` and `4! ≡ 4 (mod 5)`, this is the same class as `A + 2B + C + 4D (mod 5)`. This is proved as `member_mod_five_eq_counts` and `last_digit_class_mod5_eq_counts`.
- Modulo `6`, values at least `3` vanish from the residue, because `3!`, `4!`, and `5!` are divisible by `6`. The member satisfies `n ≡ A + 2B (mod 6)`. This is proved as `member_mod_six_eq_counts`.
- Modulo `8`, values at least `4` vanish from the residue, because `4!` through `7!` are divisible by `8`. The member satisfies `n ≡ A + 2B + 6C (mod 8)`. This is proved as `member_mod_eight_eq_counts`.
- Modulo `9`, values at least `6` vanish from the residue, because `6!`, `7!`, and `8!` are divisible by `9`. The member satisfies `n ≡ A + 2B + 6C + 24D + 120E (mod 9)`. Since `4! ≡ 6` and `5! ≡ 3 (mod 9)`, this is the same class as `A + 2B + 6C + 6D + 3E (mod 9)`. This is proved as `member_mod_nine_eq_counts`.
- Modulo `10`, values at least `5` vanish from the last digit, and `n ≡ A + 2B + 6C + 24D (mod 10)`, which is `A + 2B + 6C + 4D ≡ n (mod 10)`. This is proved as `member_mod_ten_eq_counts`.
- These classes limit the counts of the surviving values. They do not bound those counts, and they do not exclude a residue that the small-value sums can reach.
- `FiniteSequence`, `InfiniteSequence`, `TrailingValueBounded`, `TrailingLargestFinite`, and `TrailingModularBound` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Last-digit control by values underneath 5! — `Research/ideas/local-constraints/last-digit-under-five-factorial.md`

## Open points

- The modular classes limit the counts of the surviving values. They do not bound the number of blocks of those values.
