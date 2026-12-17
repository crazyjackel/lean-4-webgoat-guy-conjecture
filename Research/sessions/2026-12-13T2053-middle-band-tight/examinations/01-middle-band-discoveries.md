# Examination 01: Middle-band discoveries so far

- Session: 2026-12-13T2053-middle-band-tight
- Date: 2026-12-13
- Areas: combinatorics, factorials, number-theory, computation, lean-formalization
- Request: Summarize the middle-band discoveries as research, then pause before any further build.

## Question

What has been found about `LargeRemainderMiddleBandTight`, which cases are excluded, and what remains open?

## Prior notes consulted

- `Research/ideas/leading-bounds/large-remainder-middle-band-tight.md`: the claim is still open, and the next check is the comparison of a remaining remainder with blocks of value `M - 1` and the prefix window.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/07-middle-band-hunt.md`: the remaining large-remainder claim is `LargeRemainderMiddleBandTight`.
- `Research/sessions/2026-12-13T1652-large-remainder/examinations/08-remainder-tightness.md`: the tighter packed bound is attained, and equality with that bound does not identify the block counts of an arbitrary witness.
- `Research/sessions/2026-12-13T2054-leading-value-bound/summary.md`: `LeadingValueBounded` is assembled from `LeadingPartBounded` and `LargeRemainderMiddleBandTight`, and both inputs remain open.

## Evidence

- Sources inspected: `Project/A182478/LargeRemainder.lean`, `Project/A182478/MiddleBandTight.lean`, `Project/A182478/MiddleBandTight/Basic.lean`, `EightToTen.lean`, `ElevenTwelve.lean`, `Fourteen.lean`, `DigitCount.lean`, `Thirteen.lean`, `Project/A182478/LeadingValueBound.lean`, `Project.lean`.
- Searches: declarations named `large_remainder_impossible_of_leading_*`, `LargeRemainderMiddleBandTight`, and imports of `MiddleBandTight`.
- Commands: no Lean build was run for this examination. The middle-band import in `Project.lean` was commented out before any later check.

## Findings

- `LargeRemainderMiddleBandTight` is still an unproved named `Prop`. It is not claimed.
- `LeadingPartBounded` was left untouched. `LeadingValueBounded` and `LeadingLargestFinite` are not claimed.
- Large remainders are already impossible for leading values `2` through `7`.
- Written exclusions, stronger than the middle-band claim because they rule out every large remainder for that leading value:
  - `large_remainder_impossible_of_leading_eight`
  - `large_remainder_impossible_of_leading_nine`
  - `large_remainder_impossible_of_leading_ten`
  - `large_remainder_impossible_of_leading_eight_to_ten`
  - `large_remainder_impossible_of_leading_eleven`
  - `large_remainder_impossible_of_leading_twelve`
  - `large_remainder_impossible_of_leading_fourteen`
  - `large_remainder_impossible_of_leading_thirteen`
- The exclusions for `8` through `12` and for `14` compiled earlier in this session, before the file was split. The leading-value `13` theorem was written afterwards. Its current source has not been rechecked in this pause, so that exclusion stays unverified until a later controlled check.
- For `8 ≤ M ≤ 10`, `digitLength (M - 1) = 1`, the leftover packed term vanishes, and the tighter packed bound equals `t * (M - 1)!`. The written proofs use the size gap for long tails and a multiplicity split for the remaining short tail.
- For `M = 8`, the tail length is at least `4`. Tail length at least `5` contradicts the window by `size_gap_eight`. Tail length `4` has place value `10000`, window `[80000, 90000)`, and remainder at most `20160`. Multiplicity `1` gives `n ≤ 60480`. Multiplicity at least `2` gives `n ≥ 90640`.
- For `M = 9`, the tail length is at least `5`. Tail length at least `6` contradicts the window by `size_gap_nine`. Tail length `5` has place value `100000` and remainder at most `201600`. Multiplicity `1` gives `n ≤ 564480`. Multiplicity `2` forces remainder at least `174240`, while the available-digit bound gives remainder at most `161280`. Multiplicity at least `3` gives `n ≥ 1188640`.
- For `M = 10`, the tail length is at least `5`. Tail length at least `7` contradicts the window by `size_gap_ten`. Tail length `5` puts the window below `10!`. Tail length `6` has place value `1000000` and remainder at most `2177280`. Multiplicity `1` gives `n ≤ 5806080`. Multiplicity `2` gives `n ≤ 9434880`. Multiplicity at least `3` gives `n ≥ 11886400`.
- For `M = 11`, the tail length is at least `6`. Tail length at least `8` contradicts the window. Tail length `6` puts the window below `11!`. Tail length `7` has place value `10000000` and remainder at most `11249280`. Multiplicity `1` gives `n ≤ 51166080`. Multiplicity `2` gives `n ≤ 91082880`. Multiplicity at least `3` gives `n ≥ 129750400`.
- For `M = 12`, the tail length is at least `7`. Tail length at least `9` contradicts the window. Tail length `7` puts the window below `12!`. Tail length `8` has place value `100000000` and remainder at most `159667200`. Multiplicity `1` gives `n ≤ 638668800`. Multiplicity `2` gives `n ≤ 1117670400`. Multiplicity at least `3` gives `n ≥ 1537004800`.
- For `M = 14`, the tail length is at least `9`. Tail length at least `11` contradicts the window. Tail length `9` puts the window below `14!`. Tail length `10` has place value `10000000000` and remainder at most `31135104000`. Multiplicity `1` gives `n ≤ 118313395200`. Multiplicity at least `2` gives `n ≥ 184356582400`.
- The leading-value `13` argument, as written, reduces a large remainder to tail length `9`, multiplicity `2`, and digit length `11`. Tail length at least `8`; tail length `8` puts the window below `13!`; tail length at least `10` fails the size gap. Multiplicity `1` gives `n ≤ 8182944000`, below the window lower bound `13000000000`. Multiplicity at least `3` gives `n ≥ 19681062400`, above the window upper bound `14000000000`.
- In that remaining `13` case, zero, one, or two blocks of value `12` leave the remainder below `1000000000`. Four or more blocks of value `12` need more digits than the length allows. Exactly three blocks of value `12` leave one spare digit, so the sum is `13891046400` or `13891046400 + v!` for `v ≤ 9`. Each such candidate has at most three digit `1`s, while the blocks contribute at least five digit `1`s.
- A nonzero block with decimal digits is leading zeros followed by `decimalDigits` of its value. That representation is `block_eq_zeros_append_decimalDigits`.
- No certified counterexample was found. A bounded search is planning evidence only.
- A C search of leading-largest block sequences for leading value `13` and digit length `11` reported `found=0` after `726388290` nodes. That search is computational evidence only, and it is not a Lean certificate.
- Earlier searches of size-feasible lengths for leading values `8` through `14` found no leading-largest witness at those lengths. Digit-multiset matching found no matching multiset for several of those pairs. These searches are computational evidence only.
- Among the 53 terms listed by OEIS A182478, a search of witnessing truncations found no leading-largest truncation except for `1` and `2`. This is computational evidence only, and it does not rule out unlisted members.
- A numerical filter of the middle-band inequalities left surviving pairs for many leading values, including `13`, `15`, `21`, `26`, and larger values through at least `200`. The surviving tail lengths sit close to `digitLength (M!)`. This filter is planning evidence only. A finite case split cannot cover unbounded `M`.
- For `M = 15`, the numerical filter leaves tail length `11` and multiplicity `1`. Two or three blocks of value `14` remain numerically possible. Four such blocks exceed the window. Digit-`1` counts exclude the two-block configuration if that configuration is forced, but some three-block configurations can match the digit-`1` count of their factorial sum. Exact digit matching for those configurations was not completed.
- For `M ≥ 15`, the uniform comparison of the reconstructed remainder with blocks of value `M - 1`, the leftover slack, and the prefix window is still open.
- If the exclusion is proved later, the existing implications give `LargeRemainderCannotChangeLeadingDigits` and `PrefixWindowLargeRemainderBounded`. `LeadingValueBounded` still needs `LeadingPartBounded`.

## Literature step map

Not applicable. The OEIS entry A182478 lists 53 terms and records 2-digit truncations for some of them. Those truncations are not leading-largest witnesses.

## Ideas generated

- Keep `LargeRemainderMiddleBandTight` open until a sorry-free proof or a certified counterexample exists.
- Rewrite the middle-band proofs so kernel evaluation does not recurse deeply on large numerals.

## Open points

- `LargeRemainderMiddleBandTight` remains unproved.
- The leading-value `13` exclusion is written and unverified in the current split modules.
- Leading value `15` and every leading value at least `15` remain open.
- The implications through `LargeRemainderCannotChangeLeadingDigits` and `PrefixWindowLargeRemainderBounded` are not applied, because the claim is not proved.
