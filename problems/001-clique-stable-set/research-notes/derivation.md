# Derivation and abandoned routes

1. The unrestricted CS question fails. A lower bound in that setting does
   not produce a perfect graph. Focus on perfect graphs and state sufficient
   hypotheses independently so that all dependence is visible.
2. Combining separators for two induced subgraphs by taking every union
   gives a product of sizes. When iterated this loses the desired polynomial
   bound. An arbitrary clique and stable set can both straddle a partition.
   The useful local question is whether one side can be settled using the
   opposite side alone.
3. For earlier stable vertices versus later clique vertices, an induced
   two-by-two matching is exactly a path with both ends early. Without it,
   a shared non-neighbor is available unless a single early vertex sees
   all late clique vertices. This gives an order sweep. Sending an arbitrary
   change position along with two witnesses would waste one index.
4. Minimize the rank at which some stable vertex already encountered sees
   the strictly later clique. Keep a clique vertex at or beyond that rank
   missing every strictly earlier stable vertex. The edge between the two
   witnesses recovers which one sits at the change. A strict inversion is
   necessary to demand two witnesses. Otherwise one initial segment suffices.
5. The rook graph defeats every order. The first non-clique prefix produces
   an ordered nonedge whose possible second vertices along induced paths
   must be pairwise adjacent. Two paths around the grid violate that.
   This obstruction concerns the order method alone.
6. A binary tree avoids committing to one direction at each cut. For a
   fixed pair, descend into a child with no local separator. The complementary
   side must have one. Stop when both children can be handled locally.
   Three local cuts at this node suffice even on an unbalanced tree.
   The tree theorem leaves existence of a suitable small tree open.

## Restart points

* Test for unavoidable opposite paths on perfect graphs with large cliques
  and stable sets. Opposite crossings must use the same input pair.
* Replace the one-vertex neighborhood family by several witnesses per side.
  The composition proof accepts arbitrary finite local families containing
  the two constant cuts. Bound both the size of the family and the number
  of tree nodes before asserting a polynomial result.
* Search for earlier versions of the ordered bound under terminology from
  greedy coloring, rectangle covers, split subgraphs and extended formulations.

## Extension by private neighbors

Minimize a set of late clique vertices such that every early stable vertex
misses one. Each surviving vertex has a private non-neighbor. This converts
an ordered induced matching bound into a size bound. The stable witness
precedes every surviving clique witness, so an unordered subset suffices.
When the set is empty the decoder gives an initial segment. If an extra
prefix is needed it comes from a late witness missed by the stable vertex.
This proves the sum of binomial coefficients in Section 3.

A failed converse idea was to take a split graph with all stable vertices
first and the cross nonedges forming a matching. A putative lower bound
counted only codes with the first vertex in the stable set and the rest
in the clique. The public family permits arbitrary subsets. Thus the
counting argument does not establish necessity, even for this decoder.
The experimental failures outside width two should not be extrapolated.

## Questions for the next checkpoint

Can the width test be replaced by a small collection of orders that cover
different input pairs? Can a tree of cuts use the subset witnesses on
both sides while retaining the single-node composition bound? Track which
sets are stable or complete at the step where a witness is selected.

## Combining the two arguments

Theorem 5.3 answers the second question above. Fix the input and an
oriented node cut X. Take the stable vertices inside X and the clique
vertices outside. If any of the former sees all of the latter, its open
neighborhood is correct outside X. Otherwise delete redundant clique
vertices until each remaining vertex has a private miss. The new bound
on their number controls the size of a closed-neighborhood intersection
that works inside X. The local library includes both constant cuts, so
the previous descent proof needs no change. No common orientation for
different inputs is required.

The unresolved question for this approach is whether one can choose a
covering tree with polynomially many nodes and fixed d for every nonempty
perfect graph. To obstruct a candidate tree one needs a node and a
single pair of inputs that produce large matchings in both directions.
Two different pairs forcing opposite orientations do not suffice.
