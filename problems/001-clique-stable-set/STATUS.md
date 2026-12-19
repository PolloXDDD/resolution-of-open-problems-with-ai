# 001 · Open with verified partial results

19 December 2026 · [Paper](paper/main.pdf) · [Audit](checkpoints/axioms.txt)

| Scope | Proven conclusion |
|---|---|
| An order forbids an induced four-vertex path with both endpoints before both internal vertices | At most 1 + n + n(n−1)/2 cuts. Applies to a perfect order in Chvátal's sense. |
| The largest induced matching of cross nonedges from an early stable set to a late clique has size at most d across all prefixes | At most the sum of binomial coefficients from 0 through d+1, bounded by (n+1)^(d+1). Width one is equivalent to the first hypothesis. |
| A covering binary tree of m nodes has no pair giving opposite path crossings at the same node | At most m(2n+2)^3 cuts. The input pair is fixed when testing both directions. |
| The 3 by 3 rook graph | Perfect, yet every order violates the first hypothesis. |

The bounds require the stated structural hypotheses. Polynomial growth
in the second row needs fixed d. In the third it needs polynomially many
nodes. No theorem here supplies either for every perfect graph. The rook
obstruction rules out a universal width-one strategy only.

All 32 named theorems passed Lean and the dependency audit. The general
question is a proposition without a proof. Experiments are regression
checks. No external referee or independent priority determination is
available. Continue at the [checkpoint](checkpoints/2026-12-19.md).
