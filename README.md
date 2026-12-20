# JSP-000571 · Chvátal's star theorem

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean proof](lean/Solution.lean) · [Specification and provenance](lean/PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md) · [Build](evidence/build.log) · [Axioms](evidence/axioms.log)

For every hereditary family of subsets of a finite nonempty ground set, there is **one** coordinate whose star is at least as large as every intersecting subfamily. This is [Erdős 701](https://www.erdosproblems.com/701). The declaration `Erdos701.erdos_701` uses `Set (Set X)` and cardinal numbers.

The proof fixes the coordinate before considering a subfamily. It groups ordered pairs on the complement of the hereditary family by symmetric difference. Each nonzero difference pairs sets that disagree on a chosen coordinate. The resulting upper bound combines directly with the midpoint kernel estimate of [Chang, Liu and Liu](https://arxiv.org/abs/2609.19123). An explicit completion rule decides complementary pairs using the fixed coordinate.

## Reproduction

The Lake project is in [lean/](lean/README.md). With elan available, run from this directory:

```sh
cd lean
lake exe cache get
bash scripts/verify.sh
```

The local build used the pinned mathlib cache. The generated Lake directories are ignored. For the manuscript run `tectonic main.tex` from `paper/`.

The public type was also compared with a local copy of the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/701.lean). [Statement log](evidence/statement.log).

## Sources

The four analytic foundation files under `lean/Chvatal` adapt code from [boonsuan/chvatal](https://github.com/boonsuan/chvatal/tree/c19ed3aa) under its MIT license. The exposition, matching and extension arguments and the set-valued endpoint were prepared with Codex. The statement is adapted under Apache-2.0. See the [file-by-file description](lean/PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md) and the license notices in this directory.

## Local checks

The [ten local modules](evidence/modules.log) passed replay from their imports. The [fresh replay of Solution](evidence/kernel.log) also passed and covered its transitive imports. These checks use Lean's own kernel.
