# Clean de-obfuscated Lean 4 source — Deobfs Alpöge

Warning: this project has been built predominantly by an LLM orchestrator. Human expert review of its content is underway. This is a work in progress; please check the site and its GitHub repository for updates.

This directory contains the clean, fully de-obfuscated source of all 15 Lean 4 projects in the
Alpöge library, produced by the Heterarchic deobfuscation work.

## Layout

```
source/<project>/
  lakefile.toml
  lake-manifest.json
  lean-toolchain
  src/
    Proofs/        (renamed from P)
    Auxiliary/     (renamed from Q)
    Background/    (renamed from R)
    Statements/    (unchanged readable paths)
    Main.lean, Main2.lean
```

The earlier Stage 2b work de-obfuscated declarations, namespaces, statements and meanings in the
reading edition. This tree additionally applies the complete de-obfuscation to the source itself:

- every file and module path (`P/M#####.lean` → `Proofs/<readable>.lean`, etc.);
- all `import`, `public import`, `import all` and `open private ... from <Module>` references;
- `lakefile.toml` library names, globs and default targets;
- every namespace, declaration, field, constructor, local binder and section label;
- Lean-generated names that embed old names (for example `extends` projection fields and
  auto-generated instance names), macro/syntax tokens in strings, and old module/identifier
  fragments inside glossary-derived names.

The mapping is injective per project, avoids readable source identifiers, keywords and Mathlib
constant names, and was cleaned so that no old opaque token remains in any of the 15 trees.

## Crosswalk maps

The corresponding maps are in `../deobfuscation/` and in the site's Files tab:
`module_map.jsonl.gz`, `token_map_final.jsonl.gz`, `glossary_full_deobf.jsonl.gz`,
`namespace_map_by_project.jsonl.gz`.

## Validation

The original library builds with Lean 4.34.1 and Mathlib `d13f23b7`. The clean de-obfuscated trees
were built on the same toolchain and Mathlib revision; build results and the small number of
project-specific layout/ordering fixes are recorded in the repository history and the Meta page.
Names in the source are LLM-assisted and editorial; the original Lean source remains the
authoritative object.
