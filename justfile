# Common commands for this Lean 4 project.
# Run `just` or `just --list` to see available recipes.

project := "Project"
image := "lean4-webgoat-devcontainer"
python := if os() == "windows" { "python" } else { "python3" }

# Show available recipes.
default:
    @just --list

# Fetch the Mathlib cache and build the project.
setup: cache build

# Print Lean, Lake, and elan versions.
versions:
    lean --version
    lake --version
    elan --version

# Check that the tools needed for local development are available.
doctor:
    #!/usr/bin/env bash
    set -euo pipefail
    missing=0
    for cmd in just elan lean lake git curl {{ python }}; do
      if command -v "$cmd" >/dev/null 2>&1; then
        printf 'ok   %s\n' "$cmd"
      else
        printf 'miss %s\n' "$cmd"
        missing=1
      fi
    done
    for cmd in leanblueprint latexmk dot; do
      if command -v "$cmd" >/dev/null 2>&1; then
        printf 'ok   %s\n' "$cmd"
      else
        printf 'skip %s (optional)\n' "$cmd"
      fi
    done
    exit "$missing"

# Download Mathlib build artifacts.
cache:
    lake exe cache get

# Force a fresh Mathlib cache download.
cache-force:
    lake exe cache get!

# Build the default library target.
build *args:
    lake build {{ project }} {{ args }}

# Build every Lake target.
build-all *args:
    lake build {{ args }}

# Rebuild from a clean Lake build directory.
rebuild: clean cache build

# Remove Lake build artifacts.
clean:
    lake clean

# Update Lake dependencies.
update:
    lake update

# Update Mathlib and the Lean toolchain from Mathlib master.
update-mathlib:
    bash scripts/update.sh

# Regenerate the root import file from the library sources.
mk-all:
    lake exe mk_all

# Fail if the root import file is out of date.
mk-all-check:
    lake exe mk_all --check

# Run the same checks used by CI.
check: mk-all-check build

# Alias for `check`.
test: check

# Typecheck a Lean file with the project environment.
check-file file:
    lake env lean {{ file }}

# Rename the template project.
customize name:
    {{ python }} scripts/customize_template.py {{ name }}

# Create a blueprint for the project.
blueprint-new:
    leanblueprint new

# Build the blueprint website.
blueprint-web:
    leanblueprint web

# Build the blueprint PDF.
blueprint-pdf:
    leanblueprint pdf

# Check that blueprint declarations exist in the Lean sources.
blueprint-checkdecls:
    leanblueprint checkdecls

# Build the development container image.
container-build:
    docker build -t {{ image }} -f .devcontainer/Dockerfile .

# Run container setup: Mathlib cache and project build in the mounted workspace.
container-setup: container-build
    docker run --rm -v "{{ justfile_directory() }}:/workspaces/project" -w /workspaces/project {{ image }} bash -lc "lake exe cache get && lake build Project"

# Open an interactive shell in the development container.
container-shell: container-build
    docker run --rm -it -v "{{ justfile_directory() }}:/workspaces/project" -w /workspaces/project {{ image }} bash

# Run a command inside the development container.
container-run *args: container-build
    docker run --rm -v "{{ justfile_directory() }}:/workspaces/project" -w /workspaces/project {{ image }} {{ args }}
