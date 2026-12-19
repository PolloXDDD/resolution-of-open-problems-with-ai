# Proof and scope review · 001

This is a second pass by the originating AI session. Lean checked the
proof terms. The human meaning of the definitions, relevance to the
literature and originality require separate judgment. There has been
no independent external review.

## Specification audit

* The vertex type is Fin n, with no restriction on the symmetric irreflexive
  relation. The order is separately quantified. The input labels do not
  have to be a good order. A set denotes the first side of a cut.
* In [Model](../lean/Separator/Model.lean), `Perfect` asks for a clique and
  a proper coloring bounded by that clique's size on every vertex subset.
  A proper coloring is injective on the clique, which gives the reverse
  inequality in the standard characterization. Colors outside the subset
  impose no constraints. Zero colors on the empty subset are permitted.
* `PerfectCS` places both polynomial constants before n and the graph.
  It assumes neither an order nor a tree. `Separator` quantifies over
  both inputs, with disjointness, completeness and stability as the only
  promises. Empty inputs, zero vertices and both trivial cuts are allowed.
* `Path4` specifies all six pairs. Loops rule out coincidence on edges.
  Identifying nonconsecutive vertices forces some pair to be both an edge
  and a nonedge. A perfect order uses the two endpoint comparisons in
  Chvátal's criterion. Perfect graphs need not have a perfect order.

## Statement-by-statement comparison with the paper

| Paper | File and declarations | Scope check |
|---|---|---|
| Lemma 2.1 | [Threshold](../lean/Separator/Threshold.lean), commonCore and commonMiss | The late clique is nonempty. The empty early set is a base case. |
| Theorem 2.2 | crossing in the Threshold file, [Count](../lean/Separator/Count.lean), family_works, pairs_card, family_card, ordered_bound and perfectly_orderable_bound | In the edge case the boundary excludes the stable witness from the left. In the nonedge case it includes the clique witness. Distinct ranks and disjoint inputs justify the two strict comparisons. The no-inversion case uses initial segments. |
| Lemma 3.2 | [Width](../lean/Separator/Width.lean), width_one_iff | Both implications use an induced path. The cross matching is in the nonedges. |
| Theorem 3.3 | Width file, minimal_hits, decode_insert, small_code, codes_card, width_bound and volume_le | The set B hits every early stable vertex by a nonedge. Deletion forces private witnesses. Empty B is legal. The earliest code member is the stable witness. An empty code decodes to all vertices. The partial sum stops at d+1, including when d exceeds n. |
| Lemma 4.1 | [Obstruction](../lean/Separator/Obstruction.lean), firstGap | The first prefix with a nonedge enforces the clique of possible second vertices. |
| Theorem 4.2 | Obstruction file, Rook.elbows and Rook.no_order, [Perfection](../lean/Separator/Perfection.lean), Rook.perfect | The proof excludes every ranking. It does not depend on the Python enumeration. The certificate checks the same labelled graph, all nine membership bits and every proposed coloring and clique. |
| Theorem 5.2 | [Tree](../lean/Separator/Tree.lean), one_side, combine, assemble, library_size, catalog_size and tree_bound | The same disjoint input pair is used in both directions. Region overlap uses left precedence. A leaf is a singleton. The root covers all vertices. The bound charges all nodes. No height or balance premise is implicit. |
| Theorem 5.3 | [TreeWidth](../lean/Separator/TreeWidth.lean), pool_size, local_width and tree_width_bound | One orientation can be chosen for each pair at each node, before quantifying over all candidate subsets B. The local library is independent of these choices. The empty intersection gives the full cut. No order or unproved graph structure theorem enters the proof. |

Lean declarations are in namespace CS, with the grid-specific declarations
under CS.Rook. The file names in this table identify modules, not additional
namespace prefixes. See the [exact dependency report](axioms.txt).

## Adversarial checks

The two Python programs use different representations and coverage checks.
The path test and the triple test do not invoke the Lean definitions.
Failures outside the hypotheses are retained. Comparing a separator size
to a communication bound does not establish a deterministic protocol,
a nonnegative factorization or an efficient recognition procedure.

The [literature review](../literature/README.md) identifies earlier
neighborhood, induced matching and decomposition techniques. The candidate
contributions are the specific recovery rules, bounds, obstruction and
composition theorem. No novelty claim rests on a search returning no hits.
The key unresolved gap is the absence of an order or tree argument giving
a uniform polynomial bound over all perfect graphs.
