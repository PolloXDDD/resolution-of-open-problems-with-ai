# Exhaustive check

Run `python3 run.py` with Python 3.10 or newer. Compare stdout byte for byte
with results.json. The search is deterministic and uses no third-party packages.
Bit i denotes vertex i. Graph codes follow the lexicographic order of unordered
pairs. For every labelled graph on 0 through 6 vertices, use the identity order,
enumerate induced paths, construct the cuts in the paper and check every
disjoint pair. Each cut gets its own bit in the acceptance masks. The count
tested_pairs restricts to orders satisfying the hypothesis. outside_failures
counts graphs whose fixed order violates the hypothesis and for which the
particular family actually misses at least one pair. It is not a lower bound
on arbitrary separators. perfect_order refers to the Chvátal obstruction test.

The last check visits every rank assignment of the nine cells of the 3 by 3
rook graph. It tests only the order condition. These are regression data,
independent of the Lean proof.

## Kernel-checked certificates

Run `python3 certificates.py` to regenerate the text of
`lean/Separator/Perfection.lean` on stdout. The generator enumerates
maximal cell sets missing a member of every row and column and searches
for two stable color classes on each. Lean checks the covering disjunction
for all nine membership bits and the coloring conditions. The generator
is outside the trust boundary. No native computation is imported as proof.

## Width two

Run `python3 width.py` and compare stdout with width.json. This second
implementation uses adjacency matrices, explicit Python sets and
three-by-three cross matrices instead of path enumeration. For each labelled
graph through six vertices it tests every subset code of size at most three
against disjoint inputs. A violation of the width-two hypothesis is detected
by three private non-neighbors of a late clique triple in an early stable
triple. Larger violations contain such triples. As in run.py, outside_failures
counts orders, not hard graphs or optimal separator sizes.
