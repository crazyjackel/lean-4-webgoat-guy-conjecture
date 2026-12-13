---
name: split-large-files
description: Splits source files of 2500 lines or more into smaller modules while preserving declarations and imports. Use when a file has 2500 lines or more, when adding material would push a file to 2500 lines or more, or when the user asks to split a large file.
---

# Split Large Files

Split a source file when it has 2500 lines or more. Also split before adding material that would push a file to 2500 lines or more.

## When to split

- Count lines with `wc -l`.
- Split every project source file whose length is at least 2500 lines.
- Leave files under 2500 lines unchanged unless the user asks for a split.

## How to split

1. Read the file and list declaration boundaries: `def`, `theorem`, `lemma`, `structure`, `inductive`, and attached docstrings.
2. Group consecutive declarations by topic. Keep a definition and the theorems that use it in the same part when that keeps each part coherent.
3. Split only between declarations. Keep each resulting file under 2500 lines, and leave room for later additions when a part would otherwise sit just under the limit.
4. Preserve declaration names, statements, proofs, and comments. Change only module boundaries, imports, and namespace wrappers required by the split.
5. Keep the original module path as an umbrella that imports the parts, so existing imports continue to see the same declarations.
6. Give each part the same namespace as the original file. Import the preceding part so later declarations can use earlier ones.
7. If the build system records library modules, regenerate or update that import list after the split.
8. Typecheck the new files and the project build. Fix import or namespace errors caused by the split without changing the mathematics.

## Lean files

- Place parts beside the original module or in a directory named after it.
- Keep `namespace` and `end` balanced in every part.
- Re-export through the original file with `import` lines only.
- Run `just check-file` on the umbrella file and `just check` after the split.

## After the split

- Confirm every resulting source file is under 2500 lines.
- Confirm the original module still imports successfully.
- Do not drop declarations during the move.
