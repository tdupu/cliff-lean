# Lean companion to *The Basic Theory of Clifford-Bianchi Groups for Hyperbolic n-Space*

This repository contains the Lean 4 formalization accompanying the manuscript by Taylor Dupuy, Anton Hilado, Colin Ingalls, and Adam Logan. It is a copy of the tracked Lean source in the manuscript's `lean-auto` directory, with one portability change: the Stacks dependency is pinned to a public Git revision instead of a local checkout. Scratch files, build output, and an unimported work-in-progress proof are excluded.

## Build

The project uses Lean 4.35.0 via `lean-toolchain`. With [elan](https://github.com/leanprover/elan) installed, run:

```sh
lake build CliffAuto
```

`lakefile.toml` and `lake-manifest.json` pin [Tau Ceti](https://github.com/tdupu/TauCeti), the [Stacks fork](https://github.com/tdupu/Stacks/tree/cliff-mathlib-0740637), Mathlib, and their transitive dependencies. The build has a large dependency graph and may take considerable time and disk space.

## Scope and dependencies

The manuscript's formalization inventory contains 314 theorem-type items. The 209 items selected for the Lean port have checked proofs conditional on explicit hypotheses for background results; 105 items were outside the port's scope. Those background results include arithmetic-group theorems, maximal-order and local-field results, and the fppf `G_m`-torsor/Picard-group identification. The manuscript's Formalization subsection gives the precise citations and scope.

The source also retains older and auxiliary declarations containing `sorry`. A successful build alone therefore does not certify every declaration in this repository. Inspect the types and axiom dependencies of the particular manuscript-facing theorems when using them; the external assumptions are represented as propositions passed explicitly to the relevant results, rather than introduced as new Lean axioms.

The written proofs in the manuscript stand independently of this formalization. The authors reviewed the manuscript, including changes prompted by the Lean port.
