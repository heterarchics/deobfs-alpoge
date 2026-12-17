# Deobfs Alpöge (deobfs_alpoege)

Deobfuscated, documented reading edition of the Alpöge Lean 4 proof library.
Deobfuscation work by Heterarchic.

This directory contains the publishable static site under `site/`.

```sh
cd site
python3 -m http.server 8000
# open http://127.0.0.1:8000/
```

The site contains:

- **Info** — overview, top statements and About us
- **Meta** — methodology, replication, verification and the FOSS software stack
- **HL** — human-language reading material (work in progress)
- **Docstr** — Mathlib-style module documentation for 100,481 modules
- **Srcexp** — all-project Lean source explorer
- **Glossary** — Mapping, Files and DAG
- **Search** — unified search over declarations, modules, docstrings, files and pages

Built entirely with free and open-source software: Lean 4, Mathlib, Python 3, Node.js,
marked, Cytoscape.js, vLLM, LaTeX (TeX Live/pdflatex), Linux, GNU Bash/coreutils, gzip, tar,
Git, rsync and OpenSSH.
