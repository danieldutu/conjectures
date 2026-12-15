"""Exact rational check of the shifted three-letter row bound.

Evaluates the shifted estimate with shift d = 11/50 over 2500 cells
for the parameter b in [0, 1], at sizes N = 28, 31 (slice cap t = 1)
and N = 32, 33 (slice-cap values checked in cube.py).  Asserts, in
exact rational arithmetic, that the resulting maxima are below
(1551/scale)^48 at N = 28, below (1564/scale)^48 at N = 31 and 32,
and below (1566/scale)^48 at N = 33, where scale is an upper bound
for 1001 * alpha.  Transfer to smaller sizes is proved in README.md.

Standard library only.  Run with assertions enabled (not with -O).
Decimal values printed below are display only.
"""

if not __debug__:
    raise SystemExit("run without -O: assertions are load-bearing")

from fractions import Fraction as F
from math import comb, isqrt


def up(x):
    """Outward square root: up(x) >= sqrt(x) for rational x >= 0."""
    return F(1 + isqrt(x.numerator * 10**24 // x.denominator), 10**12)


def cubic(t):
    return 8 * t**3 - 4 * t**2 - 4 * t + 1


# Bracket for c = cos(pi/7): f(c0) < 0 < f(c1), f'(c0) > 0, f''(c0) > 0.
c0, c1 = F("0.900968867"), F("0.900968868")
assert cubic(c0) < 0 < cubic(c1)
assert 24 * c0**2 - 8 * c0 - 4 > 0
assert 48 * c0 - 8 > 0

beta0, beta1 = 2 * c0 - 1, 2 * c1 - 1
T0, T1 = [(7 * c / (1 + c)) ** 3 for c in (c0, c1)]
r0, r = 1 / (2 * c1 * beta1), 1 / (2 * c0 * beta0)
scale = 7007 * (c1 / (1 + c1)) ** 2

# Side conditions: rho in [r0, r] lies in (1/2, 1), so rho - rho^2 is
# maximal at r0; Z < 1 for N <= 33 because T0 > 33; the zero-multiplier
# endpoint bound (1 + 2 beta0)^3 / T1 is below 1.
assert F(1, 2) < r0 < r < 1
assert T0 > 33
assert (1 + 2 * beta0) ** 3 < T1


def shifted_c(d):
    """Endpoint upper bound for C_d, zero-multiplier term included."""
    total = d * d * (1 - (1 + 2 * beta0) ** 3 / T1)
    for j in (1, 2, 3):
        total += (
            comb(3, j)
            * (2 * beta1) ** j
            / T0
            * max((r**j - d) ** 2, (r0**j - d) ** 2)
            / (1 - r**j)
        )
    return total


d = F(11, 50)
small = F(85, 100)
c_d = shifted_c(d)
print("scale (display):", float(scale))
print("T0 (display):", float(T0), " C_d upper bound (display):", float(c_d))

cases = [
    (28, F(1), 1551),
    (31, F(1), 1564),
    (32, F("0.213724"), 1564),
    (33, F("0.140308"), 1566),
]
for n_size, t_cap, threshold in cases:
    best = up(F(n_size)) * small**16
    best_cell = -1
    for i in range(2500):
        b_up = F(i + 1, 2500)
        a_up = min(F(1), up(1 - F(i, 2500) ** 2))
        z_up = a_up * a_up * n_size / T0
        mu_bar = min(
            r + (1 - r) * z_up,
            z_up + r * r * (1 - z_up) + (r0 - r0 * r0) * (a_up * t_cap + b_up) ** 2,
        )
        if mu_bar < small:
            continue
        assert mu_bar < F("0.96")
        assert 15 - F(1, 3) / (small - F(1, 3)) > mu_bar / (2 * (1 - mu_bar))
        value = (
            mu_bar**16
            / (mu_bar - d)
            * ((1 - d) * z_up + a_up * up(n_size * c_d * (1 - mu_bar)))
            + r**16 * up(F(n_size)) * b_up
        )
        if value > best:
            best = value
            best_cell = i
    assert best < (F(threshold) / scale) ** 48, (n_size, threshold)
    print(
        "N =", n_size,
        "threshold =", threshold,
        "best (display):", float(best),
        "maximizing cell:", best_cell,
        "PASS",
    )

print("PASS: strict bounds 1551 through 28, 1564 through 32, 1566 through 33")
