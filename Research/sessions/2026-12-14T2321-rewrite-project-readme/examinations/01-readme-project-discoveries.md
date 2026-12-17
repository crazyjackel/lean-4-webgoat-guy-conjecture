# Examination 01: README project explanation and discoveries

- Session: 2026-12-14T2321-rewrite-project-readme
- Date: 2026-12-14T23:21:57+00:00
- Areas: project-infrastructure, number-theory, lean-formalization, literature
- Request: Rewrite the README to explain the project and the main discoveries, then keep the regular template material.

## Question

What should the repository README say about A182478, the current characterization goal, and the proved discoveries, while retaining the Lean 4 template setup sections?

## Prior notes consulted

- `Research/index.md`: latest sessions and the characterization goal.
- `Research/ideas/constructions/prove-a182478-finite-or-infinite.md`: `infiniteSequence` proves `InfiniteSequence`.
- `Research/ideas/constructions/characterize-block-factorion-constructions.md`: the current goal is a characterization of the constructions that generate block factorions.
- `Research/ideas/constructions/bushuev-construction.md`: `bushuevMembers_infinite` proves that the Bushuev family is infinite.
- `Research/ideas/constructions/remaining-constructions-after-bushuev.md`: remaining candidates after Bushuev exclusion.
- `Research/areas/number-theory/index.md`: proved class facts and open bounds.
- `Research/areas/literature/index.md`: OEIS A182478, OEIS A014080, and the Bushuev construction.
- `Research/areas/project-infrastructure/index.md`: repository layout.

## Evidence

- Sources inspected: `README.md`, `Project/Workspace/Common/Membership.lean`, `Project/Workspace/Common/Examples.lean`, `Project/BlockFactorion/Questions.lean`, `Project/BlockFactorion/Bushuev.lean`, `Project/BlockFactorion/Remainder.lean`, `Project/BlockFactorion/Classes/*.lean`, `Project/Workspace/Bushuev/InfiniteFromFactorials.lean`, `Project/Workspace/SingleBlock/Basic.lean`, `Project/Workspace/Palindromic/TwoBlockBase.lean`, `Project/Workspace/Palindromic/Bushuev.lean`, `Project/Workspace/Intersections/Combination.lean`, `Project.lean`, `lakefile.toml`, `lean-toolchain`
- Literature: [OEIS A182478](https://oeis.org/A182478), [OEIS A014080](https://oeis.org/A014080), Lev Bushuev, *Extended Factorions Near Every Sufficiently Large Factorial*
- Searches: `infiniteSequence`, `bushuevMembers_infinite`, `not_trailingLargestFinite`, `palindromicTwoBlockMembers_empty`, `palindromic_leading_smallest_value_le_four`
- Commands: documentation change only; no Lean rebuild was required

## Findings

- The previous README was the Lean 4 project template and did not describe A182478. Verified by reading the file before the rewrite.
- `README.md` now opens with the block-factorion definition, the example `145 = 1! + 4! + 5!`, the settled infinitude result, and the characterization goal. Verified by reading the rewritten file.
- The discoveries section records proved facts only, and marks open claims as open. Named constructions and their finiteness status are listed in a table.
- Two-block palindromic members are empty by `palindromicTwoBlockMembers_empty`, which includes the two-block palindromic leading-largest members.
- Combination facts cited in the README are `even_last_digit_of_forall_blockValue_ge_two`, `odd_member_zeroOneBlockCount_odd`, and `palindromic_leading_smallest_value_le_four`.
- `Project/Workspace/Palindromic/BushuevZeros.lean` is present and is not imported by `Project/Workspace.lean`. Its conditional palindromic Bushuev statements were left out of the README.
- The template sections for installation, containers, commands, cloning, customization, GitHub Pages, repository layout, and blueprints remain after the project sections.
- No Lean sources changed.

## Literature step map

1. Define A182478 as numbers that can be truncated so that the sum of the factorials of the truncations equals the number — OEIS A182478.
2. Ordinary factorions are the one-digit case — OEIS A014080.
3. Construct a member near `m!` with trailing block `m` — Bushuev construction, formalized as `IsBushuevWitness`.
4. The constructed members are unbounded — `bushuevMembers_infinite` and `infiniteSequence`.

## Ideas generated

- None. The rewrite documents existing results.

## Open points

- Coverage of every member by the named constructions remains open.
- The remainders after Bushuev exclusion are not classified as finite or infinite.
- `LeadingValueBounded`, `LeadingLargestFinite`, `PalindromicMembersFinite`, and `LargeRemainderMiddleBandTight` remain open.
