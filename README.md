# Terminal Geometry and Sharp Minimal Self-Adjoint Word Realizations

**The Blank Beyond · preliminary preprint · v1.0.0**

How many dimensions must be reachable from a single probe to realize prescribed terminal data for self-adjoint operators? We study finite-dimensional real symmetric and complex Hermitian systems. Each chronological word produces a scalar probe reading. The model retains full complex amplitudes, requires same-inventory agreement on all proper subalphabets and through length $2m-1$, and requires a genuine first contrast at $2m$. Earlier numerical readings are free subject to these observation promises.

For a positive semidefinite absolute terminal Gram with positive terminal difference rank, the exact minimum reachable dimension is $2^m-2^z+r$. Here $m$ is the number of labels, $r$ is the dimension of the span of the terminal differences, and $z$ counts terminals whose orthogonal projection onto that span is zero. The paper constructs attaining operators and establishes the prescribed-difference inverse, the positive-rank hierarchy, the rank-zero law, and the penultimate-layer inequality. The finite four-label result requires at least seventeen dimensions under its short observation assumptions and a positive definite difference Gram of rank three.

- [Manuscript PDF](manuscript/manuscript.pdf) and [canonical LaTeX source](manuscript/manuscript.tex)
- [Lean correspondence](mathematics/LEAN_CORRESPONDENCE.md) and [theorem inventory](mathematics/theorem_inventory.json)
- [Exact computational examples](verification/REPRODUCTION.md)
- [Citation](CITATION.cff), [licenses](LICENSES/README.md), and [integrity manifest](integrity-manifest.json)

All nine numbered results are formalized in Lean over the real and complex fields. The formalization includes a rational-function proof of the penultimate-layer theorem. An independent rebuild audited 9 baseline and 136 new declarations using only `propext`, `Classical.choice`, and `Quot.sound`. The exact fixture programs verify concrete examples, including attainment in the supplied constructions. The mathematical proofs establish the general lower bounds and optimality.

Version 1.0.0 is archived at [Zenodo](https://doi.org/10.5281/zenodo.24915162). Use the [GitHub prerelease](https://github.com/TheBlankBeyond/terminal-geometry/releases/tag/v1.0.0) for the sealed reproduction archive and checksums. This branch carries updated citation metadata. The tag and sealed files remain the release snapshot.

## Build and verify

Use Bash, Git, Python 3 and Elan. The project pins Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The Lake lock also pins transitive packages.

```sh
bash scripts/setup-cloud.sh
```

With the pinned toolchain and dependencies already provisioned, run `bash scripts/build-lean.sh` to build the project and check the transitive axiom reports. Set `GENESIS_SKIP_CACHE=1` when the Mathlib cache is unavailable and a source build is feasible. Use `bash scripts/build-manuscript.sh` with latexmk, pdfLaTeX and BibTeX to rebuild the PDF. The exact examples use CPython 3.13 and python-flint 0.9.0.

**Acknowledgment.** AI systems assisted in mathematical discovery, proof development, formalization, manuscript preparation, and computational verification. The mathematical results underwent independent adversarial review by AI systems.
