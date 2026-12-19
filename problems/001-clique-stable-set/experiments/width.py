"""Alternative decoder and input representation for the width theorem."""
from itertools import combinations, permutations, product
import json


def decode(V, adj, C):
    if not C:
        return V
    a, *B = C
    q = max([a] + [1 + b for b in B if not adj[a][b]])
    return frozenset(x for x in V if (x >= q and adj[a][x]) or
                     (x < q and all(x == b or adj[x][b] for b in B)))


def run(n):
    V = frozenset(range(n))
    pairs = list(combinations(range(n), 2))
    masks = [s for m in range(n+1) for s in combinations(range(n), m)]
    triples = [s for s in masks if len(s) == 3]
    passing = tested = outside_failures = 0
    for bits in product((0,1), repeat=len(pairs)):
        adj = [[0]*n for _ in range(n)]
        for (x,y),e in zip(pairs,bits):
            adj[x][y] = adj[y][x] = e
        def mono(C, value):
            return all(adj[x][y] == value for x,y in combinations(C,2))

        # Look for three earlier independent vertices and three later clique
        # vertices whose cross nonedges are exactly a perfect matching.
        bad = any(all(adj[b][a] == (i != j) for i,b in enumerate(B)
                      for j,a in enumerate(W))
                  for B in triples if mono(B,1) for T in triples
                  if max(T) < min(B) and mono(T,0) for W in permutations(T))
        passing += int(not bad)
        family = {decode(V, adj, C) for C in masks if len(C) <= 3}
        cliques = [frozenset(C) for C in masks if mono(C,1)]
        stables = [frozenset(C) for C in masks if mono(C,0)]
        failed = False
        for K in cliques:
            choices = [A for A in family if K <= A]
            for S in stables:
                if K.isdisjoint(S):
                    tested += int(not bad)
                    if not any(A.isdisjoint(S) for A in choices):
                        if not bad:
                            raise AssertionError((n, bits, K, S))
                        failed = True
        outside_failures += int(failed)
    return dict(n=n, passing=passing, tested_pairs=tested, outside_failures=outside_failures)


if __name__ == '__main__':
    print(json.dumps([run(n) for n in range(7)], indent=2, sort_keys=True))
