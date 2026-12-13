#!/usr/bin/env bash
# Create or reuse a Research session folder and ensure indexes exist.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"
RESEARCH="${ROOT}/Research"
SLUG="${1:-session}"
SLUG="$(printf '%s' "$SLUG" | tr '[:upper:]' '[:lower:]' | sed -E 's/[^a-z0-9]+/-/g; s/^-+//; s/-+$//')"
if [ -z "$SLUG" ]; then
  SLUG="session"
fi

mkdir -p \
  "${RESEARCH}/sessions" \
  "${RESEARCH}/areas" \
  "${RESEARCH}/ideas"

ensure_file() {
  local path="$1"
  local contents="$2"
  if [ ! -f "$path" ]; then
    printf '%s\n' "$contents" > "$path"
  fi
}

ensure_file "${RESEARCH}/README.md" "# Research

Durable notes for Lean mathematics research on this project.
Canonical examination notes live under \`sessions/\`. Area indexes and \`ideas/\` point back to those notes."

ensure_file "${RESEARCH}/index.md" "# Research index

Recall map for later sessions. Canonical notes live under \`sessions/\`. Area and idea files point back to those notes.

## Latest sessions

## Areas

## Ideas

- [inbox](ideas/inbox.md)"

ensure_file "${RESEARCH}/ideas/README.md" "# Ideas

Research folder for documenting ideas: conjectures, proof sketches, formalization strategies, and open questions."

ensure_file "${RESEARCH}/ideas/inbox.md" "# Ideas inbox
"

DEFAULT_AREAS=(
  number-theory
  combinatorics
  factorials
  lean-formalization
  mathlib
  literature
  computation
  project-infrastructure
)

for area in "${DEFAULT_AREAS[@]}"; do
  mkdir -p "${RESEARCH}/areas/${area}"
  ensure_file "${RESEARCH}/areas/${area}/index.md" "# Area: ${area}

## Scope

Findings for ${area}.

## Current understanding

## Examination links
"
  ensure_file "${RESEARCH}/areas/${area}/notes.md" "# Notes: ${area}
"
done

SESSION_ID="${SESSION_ID:-}"
if [ -z "$SESSION_ID" ]; then
  SESSION_ID="$(date +%Y-%m-%dT%H%M)-${SLUG}"
fi

SESSION_DIR="${RESEARCH}/sessions/${SESSION_ID}"
mkdir -p "${SESSION_DIR}/examinations"

ensure_file "${SESSION_DIR}/README.md" "# Session ${SESSION_ID}

- Started: $(date -Iseconds)
- Focus: ${SLUG}
- Areas:

## Request log
"

ensure_file "${SESSION_DIR}/summary.md" "# Session summary: ${SESSION_ID}

## Examinations

## Areas touched

## Ideas

## Carry forward
"

printf '%s\n' "$SESSION_DIR"
