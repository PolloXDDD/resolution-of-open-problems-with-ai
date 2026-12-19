"""Exhaustive reference check. Uses only the Python standard library."""
from itertools import combinations, permutations
import json


def graph(n, code):
    g = [0] * n
    for bit, (i, j) in enumerate(combinations(range(n), 2)):
        if code & (1 << bit):
            g[i] |= 1 << j
            g[j] |= 1 << i
    return g


def members(m):
    while m:
        bit = m & -m
        yield bit.bit_length() - 1
        m ^= bit


def paths(g):
    """Enumerate induced paths in both directions, independent of the cuts."""
    for a, row in enumerate(g):
        for b in members(row):
            for c in members(g[b] & ~row & ~(1 << a)):
                for d in members(g[c] & ~row & ~g[b] & ~(1 << a) & ~(1 << b)):
                    yield a, b, c, d


def cuts(g):
    n = len(g)
    yield from ((1 << i) - 1 for i in range(n + 1))
    for a, b in combinations(range(n), 2):
        p = a if g[a] & (1 << b) else b + 1
        left = (1 << p) - 1
        yield ((g[b] | 1 << b) & left) | (g[a] & ~left)


def check(n):
    full = (1 << n) - 1
    total = 1 << (n * (n-1) // 2)
    stats = dict(n=n, labelled=total, perfect_order=0, block_free=0,
                 tested_pairs=0, max_distinct_cuts=0, outside_failures=0)
    for code in range(total):
        g = graph(n, code)
        ps = list(paths(g))
        ok = not any(max(a, d) < min(b, c) for a, b, c, d in ps)
        strong = not any(a < b and d < c for a, b, c, d in ps)
        F = set(cuts(g))
        if ok:
            stats['block_free'] += 1
            stats['perfect_order'] += int(strong)
            stats['max_distinct_cuts'] = max(stats['max_distinct_cuts'], len(F))
        # A bit represents a cut in F. Compute all cuts accepting K or avoiding S.
        yes = [sum(1 << i for i, cut in enumerate(F) if cut & (1 << v))
               for v in range(n)]
        cliques = {0: (1 << len(F)) - 1}
        stables = {0: (1 << len(F)) - 1}
        for mask in range(1, full + 1):
            v = (mask & -mask).bit_length() - 1
            rest = mask ^ (1 << v)
            if rest in cliques and not rest & ~g[v]:
                cliques[mask] = cliques[rest] & yes[v]
            if rest in stables and not rest & g[v]:
                stables[mask] = stables[rest] & ~yes[v]
        failed = False
        for k, accept in cliques.items():
            for s, avoid in stables.items():
                if k & s:
                    continue
                if ok:
                    stats['tested_pairs'] += 1
                if not accept & avoid:
                    if ok:
                        raise AssertionError((n, code, k, s))
                    failed = True
        stats['outside_failures'] += int(failed)
    return stats


def rook():
    g = [sum(1 << y for y in range(9) if x != y and
             (x // 3 == y // 3 or x % 3 == y % 3)) for x in range(9)]
    ps = list(paths(g))
    count = sum(not any(max(r[a], r[d]) < min(r[b], r[c]) for a, b, c, d in ps)
                for r in permutations(range(9)))
    return dict(vertices=9, rankings_checked=362880, block_free=count)


if __name__ == '__main__':
    print(json.dumps(dict(ordered_graphs=[check(n) for n in range(7)], rook=rook()),
                     indent=2, sort_keys=True))
