# Examination 01: Paper step map

- Session: 2026-12-14T2327-radix-factorions-paper
- Date: 2026-12-14
- Areas: literature, number-theory, combinatorics
- Request: Formalize extended factorions in positive, negative, and complex bases.

## Question

What does the paper prove, and which steps does the formalization need to follow?

## Prior notes consulted

- `Research/ideas/constructions/literature-construction-near-factorials.md`: the decimal construction places `M` as the trailing block near `M!`.
- `Research/ideas/constructions/bushuev-construction.md`: the existing infinite family is trailing.

## Evidence

- Sources inspected: Lev Bushuev, *Extended Factorions in Positive, Negative, and Complex Bases*, alphaXiv, 10 December 2026. The PDF used for the step map is `extended-factorions-bases-and-rings.pdf` from `levbush-math/extended_factorions_generalised`.
- The accompanying files named in the paper are not in the public repository listing, which contains the PDF. The formalization follows the paper text.

## Findings

- Theorem 1 gives a general-weight correction for radix `s = ±b`, with a final block `M`, other blocks of length at most `max(h, 2)`, and a correction congruent to `M` modulo a fixed positive modulus.
- Corollary 2 says that every residue class modulo every positive integer contains infinitely many extended factorions in every integer radix with absolute value at least `2`.
- Theorem 3 transports an identity to a root by zero insertion or fixed-width substitution, including the binary code of `-1 + i`.
- Proposition 4 and the surrounding obstruction restrict integer-valued strings in certain non-integer radices to a single digit.
- Section 3 maps integer identities into unital rings and gives a Carlitz-factorial construction in `F_q[T]`.
- Proposition 5 gives the explicit threshold `M ≥ b^E`.
- Proposition 6 bounds enumeration by multiplicity vectors and derives density from residue coverage.

## Literature step map

1. Define signed-radix evaluation, admissible partitions, and weighted solutions — Section 1.
2. Prove the general-weight correction by fixed-width alternatives, a zero-pair reservoir, and a reserved suffix — Theorem 1.
3. Specialize to the factorial, compare pairs in positive bases and groups of four in negative bases, and obtain residue-class infinitude — Corollary 2.
4. Insert zeros or substitute fixed-width codes to transfer an identity to a root — Theorem 3.
5. Record the transcendental, conjugate-size, and pointed-cone obstructions — Section 2 and Proposition 4.
6. Record the Carlitz construction and the `F_2[T]` example — Section 3.
7. Record the explicit threshold — Proposition 5.
8. Record multiplicity counting and density from residue coverage — Proposition 6.

## Ideas generated

- The paper's ideas are listed in examination 03.

## Open points

- The superfactorial and factorial-power weights remain available for a later construction.
