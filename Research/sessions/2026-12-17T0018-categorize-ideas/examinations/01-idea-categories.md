# Examination 01: Idea categories

- Session: 2026-12-17T0018-categorize-ideas
- Date: 2026-12-17T00:18:12+00:00
- Areas: project-infrastructure
- Request: Split `Research/ideas` into categories and update the researcher skill to file and recall ideas by those categories.

## Question

The ideas folder held about 60 notes in one directory. How should those notes be grouped so later recall can open one category instead of the whole folder?

## Prior notes consulted

- `Research/index.md`: the flat idea list and the latest-session map
- `Research/ideas/inbox.md`: status lines for every idea
- `Research/areas/project-infrastructure/index.md`: the research-folder layout
- `.cursor/skills/lean-math-researcher/SKILL.md`: the recall loop and the old flat idea path

## Evidence

- Sources inspected: `Research/ideas/`, `Research/index.md`, `Research/sessions/`, `.cursor/skills/lean-math-researcher/`
- Searches: path strings `Research/ideas/<slug>.md` and markdown links to idea notes
- Commands: `git mv` for tracked notes; `mv` for the twelve untracked radix-factorion notes; a link check over `Research/`

## Findings

- The 60 idea notes now live in seven folders: `radix-factorions` (12), `constructions` (7), `leading-bounds` (11), `trailing-bounds` (4), `membership-classes` (7), `hierarchy` (6), and `local-constraints` (13). Filenames are unchanged.
- `Research/ideas/inbox.md` and the Ideas section of `Research/index.md` are grouped by those categories. Inbox lines keep their previous status text.
- Path strings and markdown links under `Research/` that named a moved note now include the category. A check of 678 markdown links under `Research/` found every target.
- The twelve radix-factorion notes were not yet tracked, so they were moved with `mv`. The tracked notes were moved with `git mv`.
- The researcher skill, its templates, its reference, and `scripts/new-session.sh` tell later sessions to read `Research/ideas/README.md` and the inbox, then open only the categories the request touches. A new idea goes in `Research/ideas/<category>/<idea-slug>.md`. A note that fits no category adds a category in the folder, the inbox, the index, the ideas README, and the skill.

## Literature step map

Not applicable.

## Ideas generated

- No new conjecture. Existing idea notes were relocated.

## Open points

- None. The next idea is filed under one of the seven categories, or a new category is added when none of them fits.
