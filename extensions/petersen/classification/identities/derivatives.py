"""Derivative identities for the Petersen deletion polynomials.

For weighted lengths y on the Petersen core,
C_k(y) = sum over connected k-deletions F of product over e in F
of y_e, for k = 3, 4, 5. This script verifies, by exact enumeration:
the counts N_k and the constant gradients at the all-ones vector;
constancy of the pair counts a({i, l}) on each of the three edge-pair
kinds; Euler's identity; the homogeneous expansion grouped by
supports, (1/j!) D^j C_k(1)[x^j] = sum_{|U| = j} a(U) product_U x,
including the vanishing linear term on zero-sum directions; and the
radius facts ||y - t1||^2 >= w for unbalanced integer y, t^2 > w.

The projected Gram bounds and the 75 shifted comparisons built on
these identities are the finite input I6 stated in README.md; this
script checks the identities, not those 75 polynomials.

Run from the repository root with Python 3.9 or later, without -O:

    python3 -B extensions/petersen/classification/identities/derivatives.py

Standard library only. Reads no files.
"""

from fractions import Fraction
from itertools import combinations

EDGES = [tuple(e.split("-")) for e in """
01-23 01-24 01-34 02-13 02-14 02-34 03-12 03-14
03-24 04-12 04-13 04-23 12-34 13-24 14-23
""".split()]
VERTICES = sorted({v for e in EDGES for v in e})
INDEX = {v: i for i, v in enumerate(VERTICES)}
PAIRS = [(INDEX[u], INDEX[v]) for u, v in EDGES]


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


def family(k):
    fam = []
    for combo in combinations(range(15), k):
        mask = 0
        for i in combo:
            mask |= 1 << i
        if connected_without(mask):
            fam.append(combo)
    return fam


def value(fam, y):
    total = Fraction(0)
    for deleted in fam:
        term = Fraction(1)
        for i in deleted:
            term *= y[i]
        total += term
    return total


def pair_kind(i, j):
    """0 incident, 1 disjoint with a joining edge, 2 disjoint without."""
    ends_i = set(PAIRS[i])
    ends_j = set(PAIRS[j])
    if ends_i & ends_j:
        return 0
    for a, b in PAIRS:
        if (a in ends_i and b in ends_j) or (a in ends_j and b in ends_i):
            return 1
    return 2


def pair_counts(fam):
    counts = [[0] * 15 for _ in range(15)]
    for deleted in fam:
        for i in deleted:
            for j in deleted:
                if i != j:
                    counts[i][j] += 1
    return counts


def support_terms(fam, k, x):
    """S_j(x) = sum_{|U| = j} a(U) product over U of x, for j = 0..k."""
    totals = [Fraction(0)] * (k + 1)
    for deleted in fam:
        for j in range(k + 1):
            for subset in combinations(deleted, j):
                term = Fraction(1)
                for i in subset:
                    term *= x[i]
                totals[j] += term
    return totals


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    fams = {k: family(k) for k in (3, 4, 5)}
    assert [len(fams[k]) for k in (3, 4, 5)] == [445, 1230, 2172]

    ones = [Fraction(1)] * 15
    gradient = {}
    for k in (3, 4, 5):
        per_edge = [0] * 15
        for deleted in fams[k]:
            for i in deleted:
                per_edge[i] += 1
        assert len(set(per_edge)) == 1, (k, per_edge)
        gradient[k] = per_edge[0]
        assert gradient[k] * 15 == k * len(fams[k])
    assert gradient == {3: 89, 4: 328, 5: 724}
    print("Counts (445, 1230, 2172); gradients at 1 constant:"
          " (89, 328, 724)")

    # Pair kinds and constancy of a({i, l}) on each kind.
    kinds = [(i, j) for i in range(15) for j in range(i + 1, 15)]
    assert [sum(1 for i, j in kinds if pair_kind(i, j) == kind)
            for kind in range(3)] == [30, 60, 15]
    for k in (3, 4, 5):
        counts = pair_counts(fams[k])
        for kind in range(3):
            values = {counts[i][j] for i, j in kinds
                      if pair_kind(i, j) == kind}
            assert len(values) == 1, (k, kind, values)
    print("Pair kinds number 30, 60, 15; pair counts constant per kind")

    # Euler identity at a non-constant positive vector.
    y = [Fraction(1 + (i % 3)) for i in range(15)]
    for k in (3, 4, 5):
        grad_y = []
        for i in range(15):
            total = Fraction(0)
            for deleted in fams[k]:
                if i in deleted:
                    term = Fraction(1)
                    for j in deleted:
                        term *= y[j]
                    total += term / y[i]
            grad_y.append(total)
        assert sum(y[i] * grad_y[i] for i in range(15)) == k * value(fams[k], y)
    print("Euler identity sum y_i dC_k/de_i = k C_k(y) verified")

    # Homogeneous expansion and the quadratic term, on zero-sum x.
    directions = [[4, -2, -1, -1] + [0] * 11,
                  [3, 1, -2, 0, -1, -1] + [0] * 9]
    for x_int in directions:
        assert sum(x_int) == 0
        x = [Fraction(v) for v in x_int]
        for k in (3, 4, 5):
            t = Fraction(3)
            moved = [t + v for v in x]
            terms = support_terms(fams[k], k, x)
            expanded = sum(t ** (k - j) * terms[j] for j in range(k + 1))
            assert expanded == value(fams[k], moved), (k, x_int)
            assert terms[1] == gradient[k] * sum(x) == 0
            counts = pair_counts(fams[k])
            quad = sum(counts[i][j] * x[i] * x[j]
                       for i in range(15) for j in range(i + 1, 15))
            assert terms[2] == quad
    print("Grouped homogeneous expansion verified; linear term zero"
          " on zero-sum directions")

    # Radius facts: d(d-1) >= 0, equality only at d = 0, 1, gap >= 2 off them.
    for d in range(-5, 9):
        gap = d * (d - 1)
        assert gap >= 0
        assert (gap == 0) == (d in (0, 1))
        if d not in (0, 1):
            assert gap >= 2
    for r in range(15):
        w = Fraction(r * (15 - r), 15) + 2
        for b in range(2, 6):
            t = Fraction(15 * b + r, 15)
            assert t * t > w
    print("Radius gap and t^2 > w verified for b >= 2")
    print("derivatives.py PASS")


if __name__ == "__main__":
    main()
