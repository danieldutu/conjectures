"""Exact balanced-subdivision comparisons on every connected simple cubic of order ten.

Python 3.9+, standard library. Run with assertions enabled. No data files needed.
The subset sums adapt checks/petersen.py, evaluating directly at b=1+2**32.
The Petersen masks use the edge order of petersen/search.py.
"""

from collections import Counter
from itertools import combinations, permutations
from math import comb

SIZE = 1 << 15
POP = [bin(mask).count("1") for mask in range(SIZE)]
RADIX = 1 << 32
PAIRS = list(combinations(range(5), 2))
P = tuple((u, v) for u, v in combinations(range(10), 2)
          if set(PAIRS[u]).isdisjoint(PAIRS[v]))
# Include r=15 as the redundant case b+1, r=0.
A = (0, 1, 9, 73, 649, 5393, 683, 747, 1771, 6043, 15261, 7647, 4095,
     8191, 16383, 32767)
B = {5: 651, 6: 603, 7: 731, 9: 1759}
# C_k(A)-C_k(B), k=3,...,6. Each tuple lists powers of b in ascending order.
DELTA = {
    5: ((0, 1), (0, 3, 8), (-1, -2, 11, 25), (0, -9, -34, -20, 20)),
    6: ((0, 1), (0, 2, 6), (0, 0, 6, 11), (1, 2, -13, -36, -20)),
    7: ((0, 1), (0, 3, 8), (-1, -1, 16, 25), (-1, -8, -16, 4, 20)),
    9: ((1, 1), (4, 10, 6), (5, 21, 27, 11), (2, 0, -25, -44, -20)),
}


def by_discovery():
    """Process vertices in discovery order. New neighbors get consecutive labels."""
    degree = [0] * 10

    def visit(u, known, edges):
        if u == 10:
            yield edges
            return
        if u == known:  # no discovered vertex left, but fewer than ten vertices
            return
        available = [v for v in range(u + 1, known) if degree[v] < 3]
        need = 3 - degree[u]
        for n_old in range(need + 1):
            end = known + need - n_old
            if end > 10:
                continue
            for old in combinations(available, n_old):
                vs = old + tuple(range(known, end))
                for v in vs:
                    degree[v] += 1
                yield from visit(u + 1, end, edges + tuple((u, v) for v in vs))
                for v in vs:
                    degree[v] -= 1

    yield from visit(0, 1, ())


def adjacency(edges):
    nbr = [set() for _ in range(10)]
    for u, v in edges:
        assert 0 <= u < v < 10
        nbr[u].add(v)
        nbr[v].add(u)
    assert len(edges) == 15 and all(len(row) == 3 for row in nbr)
    return nbr


def isomorphic(g, h):
    """Try injections preserving every edge. Both graphs have 15 edges."""
    def extend(images):
        u = len(images)
        if u == 10:
            return True
        required = [images[v] for v in g[u] if v < u]
        choices = h[required[0]] if required else range(10)
        return any(extend(images + (v,)) for v in choices
                   if v not in images and all(w in h[v] for w in required))

    return extend(())


def cores():
    representatives = []
    count = 0
    for edges in by_discovery():
        count += 1
        g = adjacency(edges)
        if not any(isomorphic(g, h) for _, h in representatives):
            representatives.append((edges, g))
    assert count == 639 and len(representatives) == 19
    assert sum(isomorphic(g, adjacency(P)) for _, g in representatives) == 1
    print(count, "discovery orders,", len(representatives), "isomorphism classes")
    return [P] + [e for e, g in representatives if not isomorphic(g, adjacency(P))]


def orbit(mask):
    result = set()
    for perm in permutations(range(5)):
        image = [PAIRS.index(tuple(sorted((perm[i], perm[j])))) for i, j in PAIRS]
        result.add(sum(1 << P.index(tuple(sorted((image[u], image[v]))))
                       for i, (u, v) in enumerate(P) if mask & (1 << i)))
    return result


def attains_bounds(mask):
    """The degree and high-end incidence conditions in near-zero.md, on P."""
    r = POP[mask]
    q = r // 5
    degree = [0] * 10
    for i, (u, v) in enumerate(P):
        if mask & (1 << i):
            degree[u] += 1
            degree[v] += 1
    if not all(d in (q, q + 1) for d in degree):
        return False
    h = degree.count(q + 1)
    both = [0, 0]
    for i, (u, v) in enumerate(P):
        if degree[u] == degree[v] == q + 1:
            both[(mask >> i) & 1] += 1
    return both == [max(0, (2 - q) * h - (15 - r)), max(0, (q + 1) * h - r)]


def cut_counts(edges):
    # All proper shores avoiding vertex 9, once per complementary pair.
    return Counter(sum(((s >> u) ^ (s >> v)) & 1 for u, v in edges)
                   for s in range(1, 1 << 9))


def polynomials(edges):
    """Yield the base-RADIX encoding of C_k(1+t) for each placement, k=3..6."""
    adj = [[] for _ in range(10)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, 1 << i))
        adj[v].append((u, 1 << i))

    def connected(failures):
        seen = {0}
        queue = [0]
        for u in queue:
            for v, bit in adj[u]:
                if v not in seen and not (failures & bit):
                    seen.add(v)
                    queue.append(v)
        return len(queue) == 10

    for k in range(3, 7):
        assert comb(15, k) * 3**k < RADIX
        a = [int(size == k and connected(f)) for f, size in enumerate(POP)]
        for i in range(15):
            bit = 1 << i
            for start in range(0, SIZE, 2 * bit):
                for s in range(start, start + bit):
                    a[s] += a[s + bit]
        # a[S] now counts connected k-deletions F containing S.
        powers = [(1 + RADIX)**(k - j) for j in range(k + 1)]
        for s, count in enumerate(a):
            if count:
                a[s] *= powers[POP[s]]
        for i in range(15):
            bit = 1 << i
            for start in range(0, SIZE, 2 * bit):
                for s in range(start, start + bit):
                    a[s + bit] += a[s]
        yield a


def shift(poly, base):
    return [sum(c * comb(i, j) * base**(i - j)
                for i, c in enumerate(poly) if i >= j) for j in range(len(poly))]


def check_crossings(p):
    # Lower endpoints in millionths of failure probability, b=1.
    brackets = {5: 508847, 6: 349077, 7: 975174, 9: 497742}
    for r, rows in DELTA.items():
        for k, poly in enumerate(rows, 3):
            # Compare the two digit vectors explicitly, including trailing zeros.
            diff = [(p[k][A[r]] >> (32 * j)) % RADIX -
                    (p[k][B[r]] >> (32 * j)) % RADIX for j in range(k + 1)]
            expected = shift(poly, 1)
            assert diff == expected + [0] * (k + 1 - len(expected))
            if k < 6:
                assert min(expected) >= 0 and expected[0] > 0
            elif r in (5, 7):
                assert expected[0] < 0 and min(shift(poly, 2)) > 0
            else:
                assert max(expected) < 0
        delta = [sum(c) for c in rows]
        for n, sign in ((brackets[r], 1), (brackets[r] + 1, -1)):
            # Multiply F(p/(1-p)) by (10**6-n)**3, p=n/10**6.
            assert sign * sum(d * n**j * (10**6 - n)**(3 - j)
                              for j, d in enumerate(delta)) > 0
        print("r =", r, "A minus B at b=1:", delta)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    leaders = set().union(*(orbit(m) for m in A))
    rivals = set().union(*(orbit(m) for m in B.values()))
    assert not leaders & rivals
    assert all(POP[m] == r for r, m in enumerate(A))
    assert all(POP[m] == r for r, m in B.items())
    assert leaders == {m for m in range(SIZE) if attains_bounds(m)}
    print("Petersen leaders by r:", [sum(POP[m] == r for m in leaders)
                                      for r in range(16)])
    p = dict(enumerate(polynomials(P), 3))
    assert [row[0] % RADIX for row in p.values()] == [445, 1230, 2172, 2000]
    check_crossings(p)
    graphs = cores()
    connectivity = Counter()
    squares = Counter()
    for i, edges in enumerate(graphs):
        cuts = cut_counts(edges)
        connectivity[min(cuts)] += 1
        if min(cuts) == 3 and cuts[3] == 10:
            squares[cuts[4] - 15] += 1
        rows = p.values() if edges == P else polynomials(edges)
        for k, row in enumerate(rows, 3):
            reference = [p[k][mask] for mask in A]
            for mask, value in enumerate(row):
                r = POP[mask]
                if edges == P and mask in rivals:
                    assert value == p[k][B[r]]
                    if k == 6:
                        continue  # the only possible reversals, checked above
                best = reference[r]
                for j in range(k + 1):
                    assert best % RADIX >= value % RADIX, (i, k, mask, j)
                    best //= RADIX
                    value //= RADIX
                assert best == value == 0
    assert connectivity[3] == 14 and connectivity[0] == 0
    assert squares == {0: 1, 2: 1, 3: 1, 5: 2}
    print("Edge connectivity:", sorted(connectivity.items()))
    print("Square counts after the three-cut test:", sorted(squares.items()))
    print("Verified", len(graphs) * SIZE, "placements including redundant r=15")


if __name__ == "__main__":
    main()
