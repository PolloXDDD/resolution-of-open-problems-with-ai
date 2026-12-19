# 001 · Clique–stable set separation for perfect graphs

**Open question.** Are there fixed natural numbers C and d such that every
perfect n-vertex graph has at most C(n+1)^d cuts sufficient to separate
every disjoint clique and stable set pair? Here a cut names a set A. It
separates K from S when it contains K and avoids S. Either input may be
empty. Perfect means the chromatic number and maximum clique size agree
on every induced subgraph.

A cut is a public certificate for two parties to check disjointness with
only their own inputs. The problem connects communication complexity,
graph structure and the support of slack matrices. Known general lower
bounds do not settle the perfect case. The question is formalized as
`CS.PerfectCS` in [Model.lean](lean/Separator/Model.lean).

* [Current mathematical status](STATUS.md)
* [Manuscript](paper/main.pdf), [LaTeX](paper/main.tex) and [bibliography](paper/references.bib)
* [Literature and search limits](literature/README.md)
* [Derivation, unsuccessful approaches and next questions](research-notes/derivation.md)
* [Proof review](checkpoints/review.md) and [checkpoint](checkpoints/2026-12-19-tree.md)
* [Experiments](experiments/README.md)

## Reproduce

See the [root setup](../../README.md). From the repository root run
`scripts/verify.sh 001-clique-stable-set`. To isolate Lean, enter this
project's lean directory and run the following commands.

```sh
lake build
lake env lean Audit.lean
```

Lean 4.19.0 and Mathlib v4.19.0 are pinned. The Mathlib commit is
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The manifest pins transitive
dependencies as well. All formal proofs are local to this project.
