"""Exact rational checks of the constants behind the length-three bound.

Certifies the bracket for c = cos(pi/7) and its consequences used in
README.md: the interval for rho, the lower bound for theta^3, the
positivity side conditions, the entrywise comparisons
1000 * S <= B <= 1001 * S at distances 0 through 3, the slice-cap
values at N = 32 and N = 33, and the deficit sums 70 - 2N.

This script does not reprove the cube maximum 33 or the two-letter
maximum 10; those are imported from Baumert et al. (1971).  It checks
only the displayed rational inequalities that depend on the bracket.

Standard library only.  Run with assertions enabled (not with -O).
Decimal values printed below are display only.
"""

if not __debug__:
    raise SystemExit("run without -O: assertions are load-bearing")

from fractions import Fraction as F


def cubic(t):
    return 8 * t**3 - 4 * t**2 - 4 * t + 1


# c = cos(pi/7) is the largest root of cubic; the other two roots lie
# below 1/2.  On this bracket cubic is strictly increasing because
# cubic'(c0) > 0 and cubic''(t) = 48 t - 8 > 0 throughout.
c0, c1 = F("0.900968867"), F("0.900968868")
assert cubic(c0) < 0 < cubic(c1)
assert 24 * c0**2 - 8 * c0 - 4 > 0
assert 48 * c0 - 8 > 0

beta0, beta1 = 2 * c0 - 1, 2 * c1 - 1
T0, T1 = [(7 * c / (1 + c)) ** 3 for c in (c0, c1)]
r0, r = 1 / (2 * c1 * beta1), 1 / (2 * c0 * beta0)

assert F(1, 2) < r0 < r < 1
assert T0 > F("36.5")
assert T1 < F("36.6")
assert (1 + 2 * beta0) ** 3 < T1

# Entrywise comparison 1000 * S <= B <= 1001 * S by distance.
# Distance 0: equality up to the factor 1001.  Distance 3: both zero.
assert F(1000) <= F(1001)
def s1(c):
    return 2 * c - 1


def s2(c):
    return (-2 * c * c + 2 * c + F(1, 2)) / (1 + c)


assert 1000 * s1(c1) <= 802 <= 1001 * s1(c0)
assert -2 * c0 * c0 - 4 * c0 + F(3, 2) < 0
assert 1000 * s2(c0) <= 357 <= 1001 * s2(c1)

# Slice caps from equation (2) in README.md, with safe endpoints:
# beta at its upper endpoint, theta^3 and c at their lower endpoints.
for n_size, cap in [(32, F("0.213724")), (33, F("0.140308"))]:
    t_squared = 6 * beta1 / (n_size * T0) * (F(70 - 2 * n_size) / (2 * c0)) ** 2
    assert t_squared < cap * cap, n_size
    print("N =", n_size, "t^2 upper bound (display):", float(t_squared), "PASS")

for n_size in (28, 31, 32, 33):
    assert 70 - 2 * n_size > 0

print("rho interval (display):", float(r0), float(r))
print("theta^3 lower bound (display):", float(T0))
print("PASS: bracket, rho interval, S comparison, and slice caps verified")
