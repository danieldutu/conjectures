"""Spanning-tree comparisons at 15 to 29 links: exact finite checks.

Recomputes the balanced Petersen tree counts A_r and B_r from the
weighted matrix-tree theorem, the unbalanced Petersen interpolation
margins, and every tangent comparison against the thirteen rival-core
ceilings listed in README.md (Table 2). The balanced census over all
cores and the two closed-ball certificates at core 5, links 21 and 22,
are stated finite inputs in README.md and are not recomputed here.

Run from the repository root with Python 3.9 or later, without -O:

    python3 -B extensions/petersen/classification/identities/small.py

Standard library only. Reads no files.
"""

from fractions import Fraction
from math import isqrt

# Edge order of the Petersen graph as two-subsets of five symbols.
EDGES = [tuple(e.split("-")) for e in """
01-23 01-24 01-34 02-13 02-14 02-34 03-12 03-14
03-24 04-12 04-13 04-23 12-34 13-24 14-23
""".split()]
VERTICES = sorted({v for e in EDGES for v in e})
INDEX = {v: i for i, v in enumerate(VERTICES)}

# Balanced Petersen masks A_r by remainder r; B_r where a challenger exists.
MASKS_A = [0, 1, 9, 73, 649, 5393, 683, 747, 1771, 6043,
           15261, 7647, 4095, 8191, 16383]
MASKS_B = {5: 651, 6: 603, 7: 731, 9: 1759}

# Rival-core tangent ceilings U_H in millionths (README.md, Table 2),
# keyed by the census labels of the companion reduction note.
CEILINGS = {2: 1736111112, 3: 1647954175, 4: 1809474582, 5: 1937078886,
            6: 1902987678, 7: 1766063555, 8: 1647974799, 9: 1736122771,
            11: 1736121950, 12: 1828989484, 15: 1647990020,
            16: 1849546806, 17: 1828402926}
EASY_CORES = (2, 3, 7, 8, 9, 11, 15)
FAILING = {5: range(16, 29), 6: range(16, 27), 16: range(18, 24),
           12: range(19, 23), 17: range(19, 23), 4: (20, 21)}


def determinant(a):
    """Fraction-free Bareiss elimination; pivots asserted positive."""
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
    """Spanning-tree count of the balanced Petersen subdivision."""
    lengths = [b + ((mask >> i) & 1) for i in range(15)]
    scale = b * (b + 1)
    lap = [[0] * 10 for _ in range(10)]
    for (u, v), length in zip(EDGES, lengths):
        i, j = INDEX[u], INDEX[v]
        w = scale // length
        lap[i][i] += w
        lap[j][j] += w
        lap[i][j] -= w
        lap[j][i] -= w
    cofactor = determinant([row[:-1] for row in lap[:-1]])
    count, remainder = divmod(_product(lengths) * cofactor, scale ** 9)
    assert remainder == 0
    return count


def _product(values):
    result = 1
    for value in values:
        result *= value
    return result


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    assert len(VERTICES) == 10 and len(set(EDGES)) == 15
    assert all(bin(m).count("1") == r for r, m in enumerate(MASKS_A))
    assert all(bin(m).count("1") == r for r, m in MASKS_B.items())

    counts_a = [trees(MASKS_A[r], 1) for r in range(15)]
    assert counts_a == [2000, 2800, 3920, 5488, 7488, 10125, 13623, 18095,
                        23903, 31125, 40500, 51408, 65536, 81920, 102400], counts_a

    gaps_b = {}
    for r, mask_b in MASKS_B.items():
        gaps_b[r] = trees(mask_b, 1) - counts_a[r]
    assert gaps_b == {5: 43, 6: 66, 7: 1, 9: 87}, gaps_b
    # At b = 2 the r = 5 and r = 7 challengers already lose on trees.
    for r in (5, 7):
        assert trees(MASKS_B[r], 2) < trees(MASKS_A[r], 2)
    print("A counts at b=1 verified; B gaps at b=1:", gaps_b)

    # Unbalanced Petersen vectors: interpolation bound with a rounded down.
    margins = []
    for r in range(15):
        t = Fraction(15 + r, 15)
        u = 2 + Fraction(r * (15 - r), 15)
        scaled = Fraction(10000 ** 2) * u / 300
        a = Fraction(isqrt(scaled.numerator // scaled.denominator), 10000)
        assert 0 < a < t and 300 * a * a <= u
        bound = 2000 * (t + 5 * a) * (t - a) ** 5
        assert bound < counts_a[r]
        margins.append((counts_a[r] - bound.numerator // bound.denominator, 15 + r))
    smallest = min(margins)
    assert smallest == (149, 16), smallest
    print("Unbalanced Petersen margins: minimum", smallest,
          "at m =", smallest[1], "; all fifteen positive")

    # Tangent ratios C6(A_m) / t^6 and their minimum on 15 <= m <= 29.
    ratios = {}
    for m in range(15, 30):
        t = Fraction(m, 15)
        ratios[m] = Fraction(counts_a[m - 15]) / t ** 6
    m_min = min(ratios, key=ratios.get)
    assert m_min == 20 and ratios[20] == Fraction(7381125, 4096), ratios[20]
    print("Minimum tangent ratio at m=20:", ratios[20],
          "=", float(ratios[20]))

    # Tangent comparison per rival core, 15 <= m <= 28, and at m = 29.
    for core, ceiling in CEILINGS.items():
        limit = Fraction(ceiling, 1000000)
        failing = [m for m in range(15, 29)
                   if limit * Fraction(m, 15) ** 6 >= counts_a[m - 15]]
        if core in EASY_CORES:
            assert not failing, (core, failing)
        else:
            assert failing == list(FAILING[core]), (core, failing)
        assert limit * Fraction(29, 15) ** 6 < counts_a[14], core
    print("Tangent alone excludes seven rival cores at every size;"
          " failing sets for the other six match Table 2 of README.md")
    print("small.py PASS")


if __name__ == "__main__":
    main()
