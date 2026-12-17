# Examination 08: Other finite partitions for bounding

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:56:00+00:00
- Areas: number-theory, combinatorics, factorials
- Request: Examine which other characteristics partition a category into finitely many classes whose finiteness implies finiteness of the category, and which of those partitions help bounding.

## Question

Which characteristics take only finitely many values, and which of those characteristics also constrain a value, a length, or a count?

## Prior notes consulted

- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/07-last-digit-finite-classes.md`: finiteness of every last-digit class implies finiteness of the category.

## Evidence

- Sources inspected: `Project/A182478/LastDigitClasses.lean`, `Project/A182478/LeadingLargest.lean`, `Project/A182478/TrailingLargest.lean`, `Project/A182478/EdgeSmallest.lean`, `Project/A182478/Palindromic/BlockCount.lean`
- Searches: existing finite slices by value, length, and block count
- Commands: `just check-file Project/A182478/LastDigitClasses.lean`, `just check`

## Findings

- Residue modulo a fixed positive `m` gives `m` classes. Last digit is the case `m = 10`. Last two digits are the case `m = 100`, and those digits are controlled by values less than `10`. Finiteness of the last-two-digit classes implies finiteness of the set. This is proved as `finite_of_lastTwoDigitClasses`.
- The first digit takes a value less than `10`. If every first-digit class is finite, then the set is finite. This is proved as `finite_of_firstDigitClasses`. For a palindrome, the first digit equals the last digit, so the first-digit classes coincide with the last-digit classes. This is proved as `palindromic_firstDigitClass_eq_lastDigitClass`.
- Last `k` digits and first `k` digits, for a fixed `k`, give finitely many classes. A fixed suffix length is controlled by a bounded set of small factorials when the surviving values for that modulus are small.
- Palindromic versus non-palindromic is a partition into two classes. This split is already used for the leading-largest and trailing-largest classes.
- Leading value or trailing value gives finitely many slices when that value is bounded. Each fixed leading-value slice of the leading-largest class is finite, and each fixed trailing-value slice of the trailing-largest class is finite. A bound on the value therefore implies finiteness.
- A trailing-smallest witness has trailing value at most `4`, so the trailing-smallest class is a union of five value slices. Those slices are not known to be finite.
- Digit length, when a bound is known, gives finitely many length classes. Each fixed digit length contains only finitely many natural numbers, so a digit-length bound implies finiteness.
- Block count, when a bound is known, gives finitely many count classes. A fixed block count is not finite by the length argument alone, because blocks may contain leading zeros and grow in length.
- The count residues of `A`, `B`, `C`, and `D` give finitely many residue tuples. A further bound on the counts would be needed to make a slice finite.
- Digit length modulo a fixed `m`, and block count modulo a fixed `m`, give finitely many classes. Each such class still contains members of unbounded size, so the partition alone does not bound the members.
- The partitions that help bounding are those that take finitely many values and whose slices inherit a constraint on a value, a length, or a count. Last digit constrains the counts of values less than `5`. Last two digits constrain the counts of values less than `10`. A bounded leading value, trailing value, or digit length turns the corresponding slices into a finite union.

## Literature step map

Not applicable.

## Ideas generated

- Last-digit classes and finite partitions — `Research/ideas/local-constraints/last-digit-finite-classes.md`

## Open points

- A bound on the counts of the surviving values, inside one last-digit class, would make that class finite when the remaining block values are also constrained.
