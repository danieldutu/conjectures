"""Small independent check of the four spanning-tree obstructions.

A cofactor on the ten core vertices suffices by the weighted matrix-tree theorem.
No imports from the enumeration or its data. Run with Python 3.9+ and assertions.
"""

from math import prod

# Edge order of petersen/README.md. Vertices are pairs of symbols.
EDGES = [tuple(e.split("-")) for e in """
01-23 01-24 01-34 02-13 02-14 02-34 03-12 03-14
03-24 04-12 04-13 04-23 12-34 13-24 14-23
""".split()]
VERTICES = sorted({v for e in EDGES for v in e})

# r, A, B and coefficients of C6(B)-C6(A) in t=b-1.
# Only b=1 is needed for r=5,7.
CASES = [(5, 5393, 651, (43,)),
         (6, 683, 603, (66, 212, 241, 116, 20)),
         (7, 747, 731, (1,)),
         (9, 6043, 1759, (87, 262, 277, 124, 20))]


def determinant(a):
    """Fraction-free elimination. Positive definite cofactors need no pivoting."""
    previous = 1
    for i in range(len(a) - 1):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                num = pivot * a[j][k] - a[j][i] * a[i][k]
                assert num % previous == 0
                a[j][k] = num // previous
        previous = pivot
    return a[-1][-1]


def trees(mask, b):
    lengths = [b + ((mask >> i) & 1) for i in range(15)]
    scale = b * (b + 1)
    lap = [[0] * 10 for _ in range(10)]
    for (u, v), length in zip(EDGES, lengths):
        i, j = VERTICES.index(u), VERTICES.index(v)
        w = scale // length
        lap[i][i] += w
        lap[j][j] += w
        lap[i][j] -= w
        lap[j][i] -= w
    cofactor = determinant([row[:-1] for row in lap[:-1]])
    count, remainder = divmod(prod(lengths) * cofactor, scale**9)
    assert remainder == 0
    return count


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    assert len(VERTICES) == 10 and len(set(EDGES)) == 15
    assert all(u < v and set(u).isdisjoint(v) for u, v in EDGES)
    assert trees(0, 1) == 2000
    for r, a, b_mask, delta in CASES:
        assert all(0 <= m < 2**15 and bin(m).count("1") == r for m in (a, b_mask))
        assert min(delta) > 0
        # The difference has degree at most six, so seven evaluations suffice.
        for t in range(7 if r in (6, 9) else 1):
            first, second = trees(a, t + 1), trees(b_mask, t + 1)
            assert second - first == sum(c * t**i for i, c in enumerate(delta))
            if t == 0:
                print("r =", r, "trees at b=1:", first, second, "gap", second - first)
    print("Both degree-six identities and both isolated cases verified")


if __name__ == "__main__":
    main()
