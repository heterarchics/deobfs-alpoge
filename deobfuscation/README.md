# Deobfuscation crosswalk maps — Deobfs Alpöge

Warning: this project has been built predominantly by an LLM orchestrator. Human expert review of its content is underway. This is a work in progress; please check the site and its GitHub repository for updates.

These maps record the complete, applied de-obfuscation of the Alpöge Lean 4 library by Heterarchic.
They are the crosswalks behind the clean source tree in `../source/` and the Files tab of the
static site under `../site/`.

## Files

- `module_map.jsonl.gz` — 100,481 rows (one per file):
  `project`, `old_relpath`, `old_module`, `new_relpath`, `new_module`, `group_old`,
  `group_new`, `sha`.
- `token_map_final.jsonl.gz` — 1,208,029 project-token mappings:
  `project`, `old_token`, `new_token`. Names are injective per project and avoid readable
  identifiers, keywords and Mathlib constant names.
- `glossary_full_deobf.jsonl.gz` — 358,842 rows tying each declaration's glossary entry to its
  final source name and path: `uid`, `sha`, `project`, `kind`, `old_full_name`,
  `new_full_name`, `old_name`, `new_name`, `old_ns`, `new_ns`, `old_relpath`, `new_relpath`,
  `old_module`, `new_module`, `glossary_name` and related fields.
- `namespace_map_by_project.jsonl.gz` — per-project namespace paths: `project`, `old_ns`,
  `new_ns` (174,465 rows).
- `full_deobf_artifacts_stats.json` — row counts for the maps.

## Method summary

1. All unique opaque file/module contents were named from their declarations and structure;
   duplicate contents share the same readable module name; collisions are suffixed.
2. Directory groups were renamed `P` → `Proofs`, `Q` → `Auxiliary`, `R` → `Background`
   (`Statements`, `Main`, `Main2` kept). All imports and lakefile targets were rewritten.
3. Namespaces and declarations were de-obfuscated from the Stage 2b glossary and hierarchical
   namespace proposals; fields, constructors, local binders and section labels left without
   candidates were named from usage context. Old module/identifier fragments and trailing
   collision suffixes were cleaned from generator proposals.
4. Names colliding with Mathlib constants were suffix-disambiguated; embedded generated names
   (`to`-projection fields, `*_assoc`, instance/macro names) were rewritten as well.
5. After renaming, identifier-length changes were checked for Lean layout sensitivity and affected
   continuation lines were re-aligned; the final trees contain zero residual old opaque tokens.
6. The resulting trees were built with Lean 4.34.1 and Mathlib `d13f23b7`; build validation
   results are summarized on the site's Meta page and in the repository history.
