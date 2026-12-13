# Examination 03: Known A182478 examples

- Session: 2026-12-13T1102-a182478
- Date: 2026-12-13T11:02:00-05:00
- Areas: computation, number-theory, lean-formalization
- Request: Formalize A182478 and check the recorded examples.

## Question

Do the recorded early terms satisfy the Lean membership definition?

## Prior notes consulted

- `Research/sessions/2026-12-13T1102-a182478/examinations/01-a182478-encoding.md`

## Evidence

- Sources inspected: OEIS examples and the user notes
- Searches: none
- Commands: `just check-file Project/A182478.lean`, `just check`

## Findings

- `mem_one` proves `1` with truncation `[[1]]`.
- `mem_two` proves `2` with truncation `[[2]]`.
- `mem_145` proves `145` with truncation `[[1], [4], [5]]`.
- `trailing_largest_145` proves that this truncation of `145` is trailing-largest.
- `mem_40585` proves `40585` with one-digit blocks.
- `mem_6402374184741226` proves the OEIS example with blocks `6|4|02|3|7|4|18|4|7|4|12|2|6`.
- `factorion_one`, `factorion_two`, `factorion_145`, and `factorion_40585` prove the one-digit factorion cases.
- `example_145_mod10` checks that the truncation sum of `145` is congruent to `5` modulo `10`.
- `just check` succeeded after these proofs.

## Literature step map

1. Check `1 = 1!`. — user notes and OEIS
2. Check `2 = 2!`. — user notes and OEIS
3. Check `145 = 1! + 4! + 5!`. — user notes and OEIS
4. Check `40585 = 4! + 0! + 5! + 8! + 5!`. — user notes
5. Check the block split of `6402374184741226`. — OEIS example

## Ideas generated

- None beyond the existing A182478 ideas.

## Open points

- Later computational work can certify more OEIS terms if needed.
