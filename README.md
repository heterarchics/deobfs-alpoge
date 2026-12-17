# Deobfs Alpöge (deobfs_alpoege)

Deobfuscated, documented reading edition of the Alpöge Lean 4 proof library.
Deobfuscation work by Heterarchic.

Warning: this project has been built predominantly by an LLM orchestrator. Human expert review of its content is underway. This is a work in progress; please check this site and its GitHub repository for updates.

## Repository layout

- `site/` — the publishable static site.
- `source/` — the clean, fully de-obfuscated Lean 4 source of all 15 projects (100,481 files),
  with renamed files/modules, namespaces, declarations, fields, constructors, locals and imports.
- `deobfuscation/` — the crosswalk maps behind the applied de-obfuscation
  (`module_map.jsonl.gz`, `token_map_final.jsonl.gz`, `glossary_full_deobf.jsonl.gz`,
  `namespace_map_by_project.jsonl.gz`).

The site is previewed from `site/`:

```sh
cd site
python3 -m http.server 8000
# open http://127.0.0.1:8000/
```

The site contains:

- **Info** — overview, top statements and About us
- **Meta** — methodology, replication, verification and the FOSS software stack
- **HL** — human-language reading material (work in progress; warning shown on all HL subtabs)
- **Docstr** — Mathlib-style module documentation for 100,481 modules
- **Srcexp** — all-project Lean source explorer
- **Glossary** — Mapping, Files and DAG
- **Search** — unified search over declarations, modules, docstrings, files and pages

Built entirely with free and open-source software: Lean 4, Mathlib, Python 3, Node.js,
marked, Cytoscape.js, vLLM, LaTeX (TeX Live/pdflatex), Linux, GNU Bash/coreutils, gzip, tar,
Git, rsync and OpenSSH.
