# Examination 28: Split of the palindromic module

- Session: 2026-12-13T1652-large-remainder
- Date: 2026-12-13
- Areas: lean-formalization, project-infrastructure
- Request: Implement the n-block palindromic induction, split `Palindromic.lean`, and add a skill for splitting files of 2500 lines or more.

## Question

How should the palindromic development be split so that each source file stays under 2500 lines?

## Prior notes consulted

- `Research/sessions/2026-12-13T1652-large-remainder/examinations/27-three-block-palindromic.md`: the three-block declarations were added to `Project/A182478/Palindromic.lean`, which had grown past 2500 lines.

## Evidence

- Sources inspected: `Project/A182478/Palindromic.lean`, `Project.lean`, `justfile`
- Searches: declaration boundaries in the palindromic module
- Commands: `wc -l Project/A182478/*.lean`; `lake build Project.A182478.Palindromic.ThreeBlock` succeeded; `just check` succeeded

## Findings

- Verified: `Project/A182478/Palindromic.lean` had 3815 lines before the split.
- Verified: the declarations now live in `Project/A182478/Palindromic/Basic.lean`, `Suffix.lean`, `Leading.lean`, `Trailing.lean`, `TwoBlock.lean`, `ThreeBlock.lean`, and `NBlock.lean`.
- Verified: `Project/A182478/Palindromic.lean` imports `Project.A182478.Palindromic.NBlock`, so the original module still exposes the palindromic declarations.
- Verified: every resulting palindromic source file is under 2500 lines. The largest part is `TwoBlock.lean` at 1345 lines.
- Verified: `.cursor/skills/split-large-files/SKILL.md` records the split procedure for files of 2500 lines or more.
- The split preserves declaration names, statements, and proofs.

## Literature step map

Not applicable.

## Ideas generated

- Palindromic block-factorion finiteness — `Research/ideas/membership-classes/palindromic-members-finite.md`

## Open points

- Split any later source file that reaches 2500 lines.
