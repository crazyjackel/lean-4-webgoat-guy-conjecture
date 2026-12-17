# Research note templates

Use these templates when writing files under `Research/`.

## Session README

Path: `Research/sessions/<session-id>/README.md`

```markdown
# Session <session-id>

- Started: <ISO-8601>
- Focus: <short description>
- Areas: <area-slug>, ...

## Request log

- <request summary>
```

## Examination note

Path: `Research/sessions/<session-id>/examinations/NN-<slug>.md`

```markdown
# Examination NN: <title>

- Session: <session-id>
- Date: <ISO-8601>
- Areas: <area-slug>, ...
- Request: <user request summary>

## Question

<What was examined and why.>

## Prior notes consulted

- <path>: <what was reused>

## Evidence

- Sources inspected: <files, Mathlib modules, papers, URLs>
- Searches: <queries and tools>
- Commands: <lake/just commands and outcomes>

## Findings

- <finding with verification status>

## Literature step map

Use this section when a source is cited. Otherwise write `Not applicable`.

1. <step> — <source location>

## Ideas generated

- <idea title> — `Research/ideas/<category>/<idea-slug>.md` or inbox

## Open points

- <unresolved question or next examination>
```

## Session summary

Path: `Research/sessions/<session-id>/summary.md`

```markdown
# Session summary: <session-id>

## Examinations

- [NN: <title>](examinations/NN-<slug>.md) — <one-line result>

## Areas touched

- <area-slug>

## Ideas

- <idea title>

## Carry forward

- <what the next session should recall>
```

## Area index

Path: `Research/areas/<area-slug>/index.md`

```markdown
# Area: <area-slug>

## Scope

<What belongs in this area.>

## Current understanding

- <stable finding>

## Examination links

- <session-id> / [NN: <title>](../../sessions/<session-id>/examinations/NN-<slug>.md)
```

## Area notes

Path: `Research/areas/<area-slug>/notes.md`

```markdown
# Notes: <area-slug>

## <date> — <short title>

- Source: `Research/sessions/<session-id>/examinations/NN-<slug>.md`
- Summary: <readable synthesis for later recall>
```

## Idea note

Path: `Research/ideas/<category>/<idea-slug>.md`

```markdown
# Idea: <title>

- Status: inbox | active | parked | rejected | formalized
- Areas: <area-slug>, ...
- Origin: `Research/sessions/<session-id>/examinations/NN-<slug>.md`

## Statement

<Conjecture, sketch, strategy, or question.>

## Motivation

<Why this may help the project.>

## Next check

<The examination that would confirm, refine, or discard the idea.>
```

## Ideas inbox

Path: `Research/ideas/inbox.md`

```markdown
# Ideas inbox

## <category>

- [<title>](<category>/<idea-slug>.md) — <status> — <one-line summary>
```

## Research index

Path: `Research/index.md`

```markdown
# Research index

Recall map for later sessions. Canonical notes live under `sessions/`. Area and idea files point back to those notes.

## Latest sessions

- [<session-id>](sessions/<session-id>/summary.md) — <focus>

## Areas

- [<area-slug>](areas/<area-slug>/index.md)

## Ideas

- [inbox](ideas/inbox.md)

### <category>

- [<title>](ideas/<category>/<idea-slug>.md)
```
