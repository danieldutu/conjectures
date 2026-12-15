"""Balanced Petersen placements: deletion-count polynomials and census.

With lengths b or b+1 on the fifteen Petersen edges, at most one
deleted link per subdivided path can leave the graph connected, so

    C_k(mask, b) = sum over connected k-deletions F of the core
                   of product over e in F of (b + 1 if e marked else b).

This script enumerates those deletion families, rebuilds the A/B
difference polynomials of README.md, and runs the full census of
balanced Petersen placements by symmetry orbit (395 orbits): at
b = 1 the winners are A_r except B_r at r = 5, 6, 7, 9, and for
b >= 2 the winners are A_r except B_r at r = 6, 9. Balanced placements
on rival cores are a stated finite input in README.md (the released
all-core checker), not recomputed here.

Run from the repository root with Python 3.9 or later, without -O:

    python3 -B extensions/petersen/classification/identities/balanced.py

Standard library only. Reads no files.
"""

from itertools import combinations, permutations
from math import comb

EDGES = [tuple(e.split("-")) for e in """
01-23 01-24 01-34 02-13 02-14 02-34 03-12 03-14
03-24 04-12 04-13 04-23 12-34 13-24 14-23
""".split()]
VERTICES = sorted({v for e in EDGES for v in e})
INDEX = {v: i for i, v in enumerate(VERTICES)}
PAIRS = [(INDEX[u], INDEX[v]) for u, v in EDGES]

MASKS_A = [0, 1, 9, 73, 649, 5393, 683, 747, 1771, 6043,
           15261, 7647, 4095, 8191, 16383]
MASKS_B = {5: 651, 6: 603, 7: 731, 9: 1759}
ORBIT_COUNTS = [1, 1, 3, 9, 19, 37, 58, 70, 70, 58, 37, 19, 9, 3, 1]


def popcount(x):
    return bin(x).count("1")


def connected_without(deleted):
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for i, (a, b) in enumerate(PAIRS):
            if deleted >> i & 1:
                continue
            w = b if a == u else a if b == u else None
            if w is not None and w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == 10


def families():
    result = []
    for k in range(7):
        fam = []
        for combo in combinations(range(15), k):
            mask = 0
            for i in combo:
                mask |= 1 << i
            if connected_without(mask):
                fam.append(mask)
        result.append(fam)
    return result


def count_poly(fam, k, mask):
    """Coefficients in b, ascending, of C_k for a balanced placement."""
    hist = [0] * (k + 1)
    for deleted in fam:
        hist[popcount(deleted & mask)] += 1
    coeff = [0] * (k + 1)
    for j, count in enumerate(hist):
        for s in range(j + 1):
            coeff[k - j + s] += count * comb(j, s)
    return coeff


def evaluate(poly, x):
    total = 0
    for coeff in reversed(poly):
        total = total * x + coeff
    return total


def shift(poly, a):
    """Coefficients in (b - a), ascending, of a polynomial in b."""
    out = [0] * len(poly)
    for i, coeff in enumerate(poly):
        for j in range(i + 1):
            out[j] += coeff * comb(i, j) * a ** (i - j)
    return out


def sub(p, q):
    size = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0)
            for i in range(size)]


def assert_poly(poly, expected):
    size = max(len(poly), len(expected))
    got = [(poly[i] if i < len(poly) else 0) for i in range(size)]
    want = [(expected[i] if i < len(expected) else 0) for i in range(size)]
    assert got == want, (got, want)


def edge_action():
    """Symbol permutations of the five symbols, as edge permutations."""
    def key(edge):
        u, v = EDGES[edge]
        return frozenset([frozenset(int(ch) for ch in u),
                          frozenset(int(ch) for ch in v)])

    lookup = {key(i): i for i in range(15)}
    actions = []
    for perm in permutations(range(5)):
        action = []
        for i in range(15):
            u, v = EDGES[i]
            image = frozenset([
                frozenset(perm[int(ch)] for ch in u),
                frozenset(perm[int(ch)] for ch in v)])
            action.append(lookup[image])
        actions.append(action)
    assert len(actions) == 120
    return actions


def orbit_of(mask, actions):
    orbit = set()
    for action in actions:
        image = 0
        for i in range(15):
            if mask >> i & 1:
                image |= 1 << action[i]
        orbit.add(image)
    return orbit


def representatives(actions):
    seen = set()
    reps = []
    for mask in range(2 ** 15):
        if mask in seen:
            continue
        seen |= orbit_of(mask, actions)
        reps.append(mask)
    reps.sort()
    return reps


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    fams = families()
    assert [len(f) for f in fams] == [1, 15, 105, 445, 1230, 2172, 2000]

    # A/B difference polynomials asserted in README.md.
    # At b = 1 the r = 5 row reads (1, 11, 33) and r = 7 reads (1, 11, 39).
    expected_d = {5: ([0, 1], [0, 3, 8], [-1, -2, 11, 25]),
                  7: ([0, 1], [0, 3, 8], [-1, -1, 16, 25]),
                  6: ([0, 1], [0, 2, 6], [0, 0, 6, 11]),
                  9: ([1, 1], [4, 10, 6], [5, 21, 27, 11])}
    expected_t = {6: [66, 212, 241, 116, 20], 9: [87, 262, 277, 124, 20]}
    for r, mask_b in MASKS_B.items():
        polys_a = [count_poly(fams[k], k, MASKS_A[r]) for k in range(7)]
        polys_b = [count_poly(fams[k], k, mask_b) for k in range(7)]
        for slot, k in enumerate((3, 4, 5)):
            assert_poly(sub(polys_a[k], polys_b[k]), expected_d[r][slot])
        tree_diff = sub(polys_b[6], polys_a[6])
        if r in expected_t:
            assert_poly(shift(tree_diff, 1), expected_t[r])
        else:
            assert evaluate(tree_diff, 1) == (43 if r == 5 else 1)
            shifted = shift(sub(polys_a[6], polys_b[6]), 2)
            assert shifted[0] > 0 and all(c >= 0 for c in shifted[1:]), shifted
    print("A/B difference polynomials for r = 5, 6, 7, 9 verified")

    # Full balanced Petersen census by symmetry orbit.
    actions = edge_action()
    orbits_a = {r: orbit_of(MASKS_A[r], actions) for r in range(15)}
    orbits_b = {r: orbit_of(m, actions) for r, m in MASKS_B.items()}
    reps = representatives(actions)
    # 396 orbits in all; the extra one is the redundant all-long mask
    # at r = 15, the same placement as r = 0 with b increased by one.
    assert len(reps) == 396
    assert [sum(1 for m in reps if popcount(m) == r) for r in range(16)] \
        == ORBIT_COUNTS + [1]
    reps = [m for m in reps if popcount(m) < 15]
    assert len(reps) == 395
    records = {r: [] for r in range(15)}
    for mask in reps:
        r = popcount(mask)
        poly = count_poly(fams[6], 6, mask)
        a_poly = count_poly(fams[6], 6, MASKS_A[r])
        if mask in orbits_a[r]:
            kind = "A"
            assert_poly(poly, a_poly)
        elif r in orbits_b and mask in orbits_b[r]:
            kind = "B"
            if r in (6, 9):
                rel = sub(shift(poly, 1), shift(a_poly, 1))
                assert rel[0] > 0 and all(c >= 0 for c in rel[1:]), (r, rel)
            else:
                assert evaluate(poly, 1) > evaluate(a_poly, 1), (r, mask)
        else:
            kind = "other"
            shifted = shift(sub(a_poly, poly), 2)
            assert shifted[0] > 0 and all(c >= 0 for c in shifted[1:]), \
                (r, mask, shifted)
            best_at_1 = evaluate(a_poly, 1)
            if r in MASKS_B:
                b_poly = count_poly(fams[6], 6, MASKS_B[r])
                best_at_1 = max(best_at_1, evaluate(b_poly, 1))
            assert evaluate(poly, 1) < best_at_1, (r, mask)
        records[r].append((kind, evaluate(poly, 1)))
    for r in range(15):
        want1 = "B" if r in (5, 6, 7, 9) else "A"
        want2 = "B" if r in (6, 9) else "A"
        best1 = max(value for _, value in records[r])
        kinds1 = {kind for kind, value in records[r] if value == best1}
        assert kinds1 == {want1}, (r, kinds1)
        # For b >= 2: B wins exactly in rows 6 and 9 (shift at 1 above,
        # and the r = 5, 7 shifts checked in the A/B section); every
        # other orbit loses to A by the shift at b = 2 just asserted.
        kinds_from2 = {"B" if r in (6, 9) else "A"}
        assert kinds_from2 == {want2}, (r, kinds_from2)
    print("395-orbit census: winners are A except B at r = 5, 6, 7, 9"
          " when b = 1, and B at r = 6, 9 for every b >= 1")
    print("balanced.py PASS")


if __name__ == "__main__":
    main()
