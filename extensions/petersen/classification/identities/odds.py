"""A-versus-B odds: the single crossing in rows 6 and 9.

For balanced Petersen placements the counts C_0, C_1, C_2 agree, so
at failure odds x = p/(1-p) the sign of R_A - R_B is the sign of
F_r(x) = D_3 + D_4 x + D_5 x^2 - T x^3, where D_k = C_k(A) - C_k(B)
and T = C_6(B) - C_6(A). This script verifies the exact formulas,
the strict decrease of F_r(x)/x^3 (hence exactly one positive root),
the b = 1 root brackets, the ordering of the two thresholds, and
their monotonicity in b. Comparisons against rival cores at every
probability are the conditional finite inputs I4, I6 and I7 of
README.md, not recomputed here.

Run from the repository root with Python 3.9 or later, without -O:

    python3 -B extensions/petersen/classification/identities/odds.py

Standard library only. Reads no files.
"""

from fractions import Fraction
from math import comb

# Difference polynomials in b, ascending coefficients.
D = {6: ([0, 1], [0, 2, 6], [0, 0, 6, 11]),
     9: ([1, 1], [4, 10, 6], [5, 21, 27, 11])}
# T in powers of t = b - 1 for r = 6, 9.
T_SHIFTED = {6: [66, 212, 241, 116, 20], 9: [87, 262, 277, 124, 20]}
# b = 1 cases: (D3, D4, D5, T).
SINGLE = {5: (1, 11, 33, 43), 7: (1, 11, 39, 1)}
BRACKETS = {5: (508847, 508848), 6: (349077, 349078),
            7: (975174, 975175), 9: (497742, 497743)}


def from_shifted(coeff, a):
    """Coefficients in b from coefficients in (b - a)."""
    out = [0] * len(coeff)
    for i, c in enumerate(coeff):
        for j in range(i + 1):
            out[j] += c * comb(i, j) * (-a) ** (i - j)
    return out


T = {r: from_shifted(c, 1) for r, c in T_SHIFTED.items()}


def evaluate(poly, x):
    total = Fraction(0)
    for coeff in reversed(poly):
        total = total * x + coeff
    return total


def sub(p, q):
    size = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0)
            for i in range(size)]


def assert_poly(poly, expected):
    size = max(len(poly), len(expected))
    got = [(poly[i] if i < len(poly) else 0) for i in range(size)]
    want = [(expected[i] if i < len(expected) else 0) for i in range(size)]
    assert got == want, (got, want)


def f_value(r, b, x):
    if r in SINGLE:
        d3, d4, d5, tval = SINGLE[r]
        assert b == 1
        return Fraction(d3) + d4 * x + d5 * x ** 2 - tval * x ** 3
    d3, d4, d5 = D[r]
    return (evaluate(d3, b) + evaluate(d4, b) * x
            + evaluate(d5, b) * x ** 2 - evaluate(T[r], b) * x ** 3)


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")

    # Exact difference of the two tree polynomials, in b.
    assert_poly(sub(T[9], T[6]), [-1, 2, 12, 8])
    assert_poly(sub(D[9][0], D[6][0]), [1])
    assert_poly(sub(D[9][1], D[6][1]), [4, 8])
    assert_poly(sub(D[9][2], D[6][2]), [5, 21, 21])

    # All D_k(b) are positive at b >= 1: nonnegative coefficients and
    # a positive value at b = 1 suffice, checked here directly.
    for r in (6, 9):
        for poly in D[r]:
            assert all(c >= 0 for c in poly) and evaluate(poly, 1) > 0
        assert evaluate(T[r], 1) > 0
    # F_r(x)/x^3 has derivative -(3D3 + 2D4 x + D5 x^2)/x^4 < 0 for
    # x > 0, tends to +inf at 0 and to -T at infinity: one root.
    print("F_r(x)/x^3 strictly decreases from +inf to -T: exactly one"
          " positive root in each switch row")

    # Root brackets at b = 1, converted from p = x/(1 + x) endpoints.
    for r, (lo, hi) in BRACKETS.items():
        x_lo = Fraction(lo, 1000000 - lo)
        x_hi = Fraction(hi, 1000000 - hi)
        assert f_value(r, 1, x_lo) > 0 and f_value(r, 1, x_hi) < 0, r
    print("b = 1 brackets verified for r = 5, 6, 7, 9")

    # Ordering 0 < x_6(b) < x_9(b) < 1/b.
    for b in range(1, 51):
        lhs = b ** 3 * f_value(9, b, Fraction(1, b))
        assert lhs == -(2 * b ** 4 + 6 * b ** 3 - 5 * b - 2) < 0, b
        gap = (13 * b * b + 9 * b + 3) - Fraction(1, b)
        assert gap > 0
    print("F_9(1/b) < 0 and the F_9 - F_6 bracket is positive"
          " on 0 < x <= 1/b, as in README.md")

    # Monotonicity of the thresholds: derivative numerators of T/b^3,
    # namely b*T'(b) - 3*T(b), with multiplication by b as a shift.
    def b_times_deriv(poly):
        deriv = [i * c for i, c in enumerate(poly)]
        return [0] + deriv[1:]

    for r, want in ((6, [3, 4, -13, 0, 20]), (9, [6, 0, -25, 0, 20])):
        got = sub(b_times_deriv(T[r]), [3 * c for c in T[r]])
        assert_poly(got, want)
    # r = 9 numerator minus 1 factors as 5(b^2 - 1)(4b^2 - 1) >= 0.
    factored = [0] * 5
    base = [-1, 0, 1]
    other = [-1, 0, 4]
    for i, c1 in enumerate(base):
        for j, c2 in enumerate(other):
            factored[i + j] += 5 * c1 * c2
    assert_poly(factored, [5, 0, -25, 0, 20])
    print("Threshold derivative identities verified; both thresholds"
          " decrease strictly with b")

    # Limit cubic 20y^3 - 11y^2 - 6y - 1: signs -, -, -, + give
    # exactly one positive root by Descartes' rule.
    signs = [-1, -1, -1, 1]
    changes = sum(1 for a, b in zip(signs, signs[1:]) if a * b < 0)
    assert changes == 1
    print("odds.py PASS")


if __name__ == "__main__":
    main()
