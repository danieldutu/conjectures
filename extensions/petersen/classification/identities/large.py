"""Spanning-tree comparisons from 30 links: exact finite checks.

Recomputes the fifteen witness polynomials C6(A_r) by interpolation,
their t^4 coefficients J_r and tail bounds, the Petersen sphere
constants used in README.md (Section 6), and the tangent-ceiling
comparisons for non-Petersen cores against the ceilings of Table 2.
Balanced dominance over all cores and the core-5 branch bounds at
35 to 37 links are stated finite inputs in README.md.

Run from the repository root with Python 3.9 or later, without -O:

    python3 -B extensions/petersen/classification/identities/large.py

Standard library only. Reads no files.
"""

from fractions import Fraction

EDGES = [tuple(e.split("-")) for e in """
01-23 01-24 01-34 02-13 02-14 02-34 03-12 03-14
03-24 04-12 04-13 04-23 12-34 13-24 14-23
""".split()]
VERTICES = sorted({v for e in EDGES for v in e})
INDEX = {v: i for i, v in enumerate(VERTICES)}
MASKS_A = [0, 1, 9, 73, 649, 5393, 683, 747, 1771, 6043,
           15261, 7647, 4095, 8191, 16383]

CEILINGS = {2: 1736111112, 3: 1647954175, 4: 1809474582, 5: 1937078886,
            6: 1902987678, 7: 1766063555, 8: 1647974799, 9: 1736122771,
            11: 1736121950, 12: 1828989484, 15: 1647990020,
            16: 1849546806, 17: 1828402926}

# J_r is minus the t^4 coefficient of C6(A_r) in t = b + r/15.
J_TABLE = [Fraction(0), Fraction(400, 3), Fraction(640, 3), Fraction(240),
           Fraction(940, 3), Fraction(1000, 3), Fraction(380),
           Fraction(1180, 3), Fraction(1180, 3), Fraction(380),
           Fraction(1000, 3), Fraction(940, 3), Fraction(240),
           Fraction(640, 3), Fraction(400, 3)]
TAIL_MAXIMA = [Fraction(1000, 27), Fraction(877, 45),
               Fraction(250, 81), Fraction(23903, 91125)]


def determinant(a):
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
    result = 1
    for length in lengths:
        result *= length
    for (u, v), length in zip(EDGES, lengths):
        i, j = INDEX[u], INDEX[v]
        w = scale // length
        lap[i][i] += w
        lap[j][j] += w
        lap[i][j] -= w
        lap[j][i] -= w
    cofactor = determinant([row[:-1] for row in lap[:-1]])
    count, remainder = divmod(result * cofactor, scale ** 9)
    assert remainder == 0
    return count


def interpolate(xs, ys):
    """Exact coefficients, ascending powers, through the given points."""
    n = len(xs)
    rows = [[x ** j for j in range(n)] + [y] for x, y in zip(xs, ys)]
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col] != 0)
        rows[col], rows[pivot] = rows[pivot], rows[col]
        for i in range(n):
            if i != col and rows[i][col] != 0:
                factor = rows[i][col] / rows[col][col]
                for k in range(col, n + 1):
                    rows[i][k] -= factor * rows[col][k]
    return [rows[i][n] / rows[i][i] for i in range(n)]


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    assert len(VERTICES) == 10 and len(set(EDGES)) == 15

    # Witness polynomials in t = b + r/15, from values at b = 1..7.
    tail_seen = [Fraction(0)] * 4
    for r in range(15):
        xs = [Fraction(b) + Fraction(r, 15) for b in range(1, 8)]
        ys = [Fraction(trees(MASKS_A[r], b)) for b in range(1, 8)]
        coeff = interpolate(xs, ys)
        assert coeff[6] == 2000 and coeff[5] == 0, (r, coeff)
        assert coeff[4] == -J_TABLE[r], (r, coeff[4])
        for slot, power in enumerate((3, 2, 1, 0)):
            tail_seen[slot] = max(tail_seen[slot], abs(coeff[power]))
    for seen, bound in zip(tail_seen, TAIL_MAXIMA):
        assert seen == bound, (seen, bound)
    assert Fraction(38, 2) + Fraction(20, 4) + Fraction(4, 8) + Fraction(1, 16) \
        == Fraction(393, 16) < 25
    print("Witness polynomials, J_r table and tail maxima verified")

    # Sphere constants at b >= 2: t^2 > w, bracket, and the minimum gap.
    gaps = {}
    for r in range(15):
        w = Fraction(r * (15 - r), 15) + 2
        for b in range(2, 7):
            t = Fraction(15 * b + r, 15)
            assert t * t > w
        t2 = Fraction(30 + r, 15)
        gaps[r] = 76 * w - J_TABLE[r]
    assert min(gaps.values()) == Fraction(212, 5)
    assert [r for r, g in gaps.items() if g == Fraction(212, 5)] == [7, 8]
    assert Fraction(2, 45) < Fraction(43, 200) ** 2
    assert 1 - Fraction(1, 40) - Fraction(43, 200) == Fraction(19, 25)
    print("Sphere bracket exceeds 19/25; minimum of 76w - J_r is 212/5"
          " at r = 7, 8")

    # Common-ceiling comparison from 39 links onward.
    umax = Fraction(max(CEILINGS.values()), 1000000)
    for r in range(15):
        t0 = Fraction(39, 15) if r >= 9 else Fraction(45 + r, 15)
        assert 2000 - (J_TABLE[r] + 25) / t0 ** 2 > umax, r
    print("Common ceiling cannot reach A_r from 39 links onward")

    # Direct comparisons at 30 to 38 links (b = 2): the common ceiling
    # fails only for core 5 at 35, 36 and 37 links, as stated in README.md.
    failures = []
    for m in range(30, 39):
        r = m - 30
        t = Fraction(m, 15)
        witness = trees(MASKS_A[r], 2)
        for core, ceiling in CEILINGS.items():
            if Fraction(ceiling, 1000000) * t ** 6 >= witness:
                failures.append((core, m))
    assert failures == [(5, 35), (5, 36), (5, 37)], failures
    print("At 30 to 38 links the tangent ceiling fails only for core 5"
          " at 35, 36, 37 links")
    print("large.py PASS")


if __name__ == "__main__":
    main()
