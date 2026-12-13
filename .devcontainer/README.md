# Development container

This folder defines a containerized Lean 4 environment for the project.

The image installs:

- `elan` and the toolchain from `lean-toolchain`
- Lake and a warmed Mathlib download cache
- Python 3 and `leanblueprint`
- Graphviz, for blueprint dependency graphs
- TeX Live and `latexmk`, for blueprint PDFs
- `just`, for the recipes in the repository `justfile`
- the Lean 4, LaTeX Workshop, and Python VS Code extensions

## Open the container

1. Install Docker and the Dev Containers extension.
2. Open the repository in VS Code or Cursor.
3. Run **Dev Containers: Reopen in Container**.

The image build installs the pinned Lean toolchain. The first start downloads the Mathlib cache into the workspace and builds `Project`.

## Useful commands

```bash
just setup
just build
just check
just cache
just blueprint-web
just blueprint-pdf
```

GitHub Codespaces can use the same configuration.
