# Examination 07: Last-digit classes and finite partitions

- Session: 2026-12-13T2144-last-digit-under-five-factorial
- Date: 2026-12-13T21:56:00+00:00
- Areas: number-theory, combinatorics, lean-formalization
- Request: Formalize the last-digit modular classes, show that finiteness of those classes implies finiteness of each category, and examine other characteristics that partition a category into finitely many classes.

## Question

If every last-digit class of a category is finite, is the category finite? Which other characteristics split a category into finitely many classes in the same way?

## Prior notes consulted

- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/05-modular-classes.md`: the surviving-value counts occupy a residue class for each modulus.
- `Research/sessions/2026-12-13T2144-last-digit-under-five-factorial/examinations/06-last-digit-classes.md`: the last digit is the class modulo `10`.

## Evidence

- Sources inspected: `Project/A182478/LastDigitClasses.lean`, `Project/A182478/PrimeFactorialModuli.lean`, `Project/A182478/EdgeLink.lean`, `Project/A182478/EdgeSmallest.lean`
- Searches: category definitions and finite-union lemmas
- Commands: `just check-file Project/A182478/LastDigitClasses.lean`, `just check`

## Findings

- The residue class of a set `s` modulo `m` is the subset whose residue is a fixed value. The last-digit class is the residue class modulo `10`.
- For a positive modulus `m`, every element lies in the residue class of its own residue, and that residue is less than `m`.
- If every residue class modulo `m` is finite, then the set is finite, by a finite union over the residues less than `m`. This is proved as `finite_of_residueClasses`.
- If every last-digit class is finite, then the set is finite. This is proved as `finite_of_lastDigitClasses`. The converse also holds, because each last-digit class is a subset of the set. Last-digit class finiteness is equivalent to finiteness of the set.
- The same implication is applied to `seq`, `LeadingLargestMembers`, `TrailingLargestMembers`, `MiddlePivotMembers`, `LongerLeadingLargestMembers`, `LeadingSmallestMembers`, `TrailingSmallestMembers`, `LeadingLargestTrailingSmallestMembers`, `LeadingLargestAndTrailingSmallestMembers`, `PalindromicMembers`, `PalindromicLeadingLargestMembers`, `PalindromicTrailingLargestMembers`, `NonPalindromicLeadingLargestMembers`, and `NonPalindromicTrailingLargestMembers`.
- A palindrome does not end in `0`. The last-digit class `0` of `PalindromicMembers`, of `PalindromicLeadingLargestMembers`, and of `PalindromicTrailingLargestMembers` is empty. Palindromic finiteness follows from finiteness of the classes of last digits `1` through `9`.
- The classes modulo `2` and modulo `5` are coarser finite partitions. Finiteness of those classes also implies finiteness of the set.
- A count-residue class consists of members that have a witnessing truncation whose counts satisfy `A % 10`, `B % 5`, `C % 5`, and `D % 5` equal to chosen residues. These classes cover every member, and there are finitely many residue tuples. If every count-residue class of a set of members is finite, then the set is finite. This is proved as `finite_of_countResidueClasses`.
- A last digit selects the count residues whose weighted sum matches that digit modulo `10`. The counts of a witnessing truncation satisfy that congruence.
- None of these classes is claimed to be finite. `FiniteSequence`, `LeadingLargestFinite`, `TrailingLargestFinite`, and `PalindromicMembersFinite` are not claimed.

## Literature step map

Not applicable.

## Ideas generated

- Last-digit classes and finite partitions — `Research/ideas/local-constraints/last-digit-finite-classes.md`

## Open points

- Finiteness of a last-digit class remains open for each category whose finiteness is open.
- The count-residue classes limit the counts. A further bound on those counts would be needed to make a class finite.
