"""Standalone exact-rational check for the shifted length-three row bound.

Run from the repository root:
    python3 -B extensions/seven/three/independent.py

Standard library only; no repository imports.  This file refuses to run
under -O because its inequalities are Python assertions.  All proof
comparisons use exact Fraction arithmetic; decimal output is for display.

Setting.  Let c = cos(pi/7), h = c/(1+c), theta = 7h, beta = 2c-1,
rho = 1/(2 c beta), T = theta^3, and alpha = 7h^2.  For a nonempty code F
in Z_7^3 of size N, the Fourier reduction gives H = U^* D U, and entrywise
W <= 1001 alpha H, where W is the restricted 16-step walk matrix.  Thus
it suffices to bound the row (H^16 1)_x.

Shifted row estimate.  With a fixed d = 11/50 and (H-dI)f = (mu-d)f,
weighted Cauchy-Schwarz with weights 1-D on every nonconstant frequency
(including the zero-multiplier sector) gives, for mu > d,

  (H^16 1)_x <= mu^16/(mu-d) *
        [(1-d) z + a sqrt(N C_d (1-mu))] + rho^16 b sqrt(N),

where a^2 + b^2 = 1, z = a^2 N / T, and

  C_d = d^2 (1 - (1+2 beta)^3 / T)
        + sum_{j=1}^3 binom(3,j) (2 beta)^j/T *
          (rho^j - d)^2 / (1 - rho^j).

If mu <= 0.85, the crude operator bound sqrt(N) 0.85^16 is used instead.
The script certifies the exact cosine bracket, all endpoint and side
conditions, 2500 closed cells of b in [0,1], the two mu ceilings, the
monotonicity assertions, and strict rational comparisons with the targets
(k/scale)^48 where scale = 7007 (c_hi/(1+c_hi))^2 >= 1001 alpha.

Certified thresholds (for the row estimate, hence for W <= 1001 alpha H):
  * N <= 28: 1551   (evaluated at N=28, t=1; transfer by fixed-cell monotonicity)
  * N <= 32: 1564   (N=31 t=1 covers N<=31; N=32 uses its slice cap)
  * N <= 33: 1566   (N=33 uses its slice cap; smaller sizes already covered)
A hypothetical tighter N=33 slice bound is also re-evaluated and leaves the threshold
at 1566.  The finite exclusion of codes of size at least 34 and the
Fourier reduction are inputs to this check, not proved here.  No claim is
made about rectangular/operator bounds, arbitrary lengths, or capacity.
"""

import sys

if not __debug__:
    raise SystemExit("Exact assertions are disabled by -O; run with python3 -B.")

from decimal import Decimal, getcontext
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt


CELLS = 2500
SCALE = 10**12
D = F(11, 50)
SMALL = F(85, 100)

# Exact rational bracket for c = cos(pi/7), the root of
# f(x) = 8x^3 - 4x^2 - 4x + 1 in this interval.
C0 = F(900968867, 10**9)
C1 = F(900968868, 10**9)


def f_cubic(x):
    return 8 * x**3 - 4 * x * x - 4 * x + 1


def f_prime(x):
    return 24 * x * x - 8 * x - 4


def f_second(x):
    return 48 * x - 8


def sqrt_upper(x):
    """Return a rational >= sqrt(x) for x >= 0, using exact integers."""
    assert x >= 0
    if x == 0:
        return F(0)
    target = x.numerator * SCALE * SCALE
    den = x.denominator
    n = isqrt(target // den)
    while n * n * den < target:
        n += 1
    assert n * n * den >= target
    return F(n, SCALE)


def check_cosine_bracket():
    assert 0 < C0 < C1 < 1
    assert f_cubic(C0) < 0 < f_cubic(C1)
    assert f_second(C0) > 0
    assert f_prime(C0) > 0
    # f'' > 0 on [C0,C1] and f'(C0) > 0 make f strictly increasing there,
    # so the root in (C0, C1) is unique; it is cos(pi/7).


def build_constants():
    beta0 = 2 * C0 - 1
    beta1 = 2 * C1 - 1
    T0 = (7 * C0 / (1 + C0)) ** 3
    T1 = (7 * C1 / (1 + C1)) ** 3
    # rho(c) = 1/(2c(2c-1)) decreases since (c(2c-1))' = 4c-1 > 0.
    r0 = F(1, 1) / (2 * C1 * beta1)
    r = F(1, 1) / (2 * C0 * beta0)
    scale = 7007 * (C1 / (1 + C1)) ** 2

    # Side conditions used by the cell bounds.
    assert 0 < beta0 < beta1 < 1
    assert 0 < T0 < T1
    assert T0 > F(365, 10)
    assert F(1, 2) < r0 < r < 1
    assert F(33, 1) / T0 < 1  # Z = a_upper^2 N / T0 < 1 for N <= 33
    assert F(1, 1) - (1 + 2 * beta0) ** 3 / T1 > 0
    assert D < r0
    assert all(1 - r**j > 0 for j in (1, 2, 3))
    assert r0 - r0 * r0 > 0

    # Upper bound for C_d from independent endpoint bounds on c in [C0,C1].
    zero_term = D * D * (1 - (1 + 2 * beta0) ** 3 / T1)
    weight_terms = []
    for j in (1, 2, 3):
        term = (comb(3, j) * (2 * beta1) ** j / T0 *
                max((r**j - D) ** 2, (r0**j - D) ** 2) / (1 - r**j))
        weight_terms.append(term)
    C_upper = zero_term + sum(weight_terms)
    assert zero_term > 0
    assert all(t > 0 for t in weight_terms)
    assert 0 < C_upper < F(15, 100)
    return {
        "beta0": beta0,
        "beta1": beta1,
        "T0": T0,
        "T1": T1,
        "r0": r0,
        "r": r,
        "scale": scale,
        "zero_term": zero_term,
        "weight_terms": weight_terms,
        "C_upper": C_upper,
    }


def evaluate_cells(N, t, K):
    """Evaluate the 2500-cell bound at size N and rational t upper bound."""
    T0 = K["T0"]
    r0 = K["r0"]
    r = K["r"]
    C_upper = K["C_upper"]
    delta = r0 - r0 * r0

    crude = sqrt_upper(F(N, 1)) * SMALL**16
    best = crude
    best_cell = None
    max_mu = F(0)

    for i in range(CELLS):
        b_low = F(i, CELLS)
        b_high = F(i + 1, CELLS)
        a = min(F(1, 1), sqrt_upper(1 - b_low * b_low))
        z = a * a * N / T0
        mu = min(r + (1 - r) * z,
                 z + r * r * (1 - z) + delta * (a * t + b_high) ** 2)
        if mu < SMALL:
            continue
        # Both shifted mu-factors increase on [0.85, mu_bar].
        assert mu < F(96, 100)
        assert 15 - F(1, 3) / (SMALL - F(1, 3)) > mu / (2 * (1 - mu))
        assert mu > D
        if mu > max_mu:
            max_mu = mu
        val = (mu**16 / (mu - D) *
               ((1 - D) * z +
                a * sqrt_upper(F(N, 1) * C_upper * (1 - mu))) +
               r**16 * sqrt_upper(F(N, 1)) * b_high)
        if val > best:
            best = val
            best_cell = {
                "index": i,
                "b_low": b_low,
                "b_high": b_high,
                "a": a,
                "z": z,
                "mu": mu,
            }

    return best, best_cell, max_mu


def target(k, scale):
    return (F(k, 1) / scale) ** 48


def dec(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def main():
    getcontext().prec = 36

    print("SHA-256(independent.py) =", sha256(open(__file__, "rb").read()).hexdigest())

    check_cosine_bracket()
    print("Cosine bracket exact:")
    print(f"  c in ({C0}, {C1})")
    print(f"  f(C0) = {dec(f_cubic(C0)):.12E} < 0 < f(C1) = {dec(f_cubic(C1)):.12E}")
    print(f"  f'(C0)>0 and f''(C0)>0")

    K = build_constants()
    scale = K["scale"]
    print(f"scale = 7007(C1/(1+C1))^2 = {dec(scale):.12f}")
    print(f"T0 = {dec(K['T0']):.12f}, T1 = {dec(K['T1']):.12f}")
    print(f"beta0 = {dec(K['beta0']):.12f}, beta1 = {dec(K['beta1']):.12f}")
    print(f"r0 = {dec(K['r0']):.12f}, r = {dec(K['r']):.12f}")
    print(f"zero-multiplier term = {dec(K['zero_term']):.12f}")
    print(f"weight terms = {[round(float(x), 12) for x in K['weight_terms']]}")
    print(f"C_d upper bound = {dec(K['C_upper']):.12f} < 0.15")

    # Exact rational slice-cap inputs at N=32,33, checked for compatibility
    # with the cosine bracket and the slice formula
    # t^2 <= 6 beta/(N T) * (35-N)^2/c^2.
    t32 = F(213724, 10**6)
    t33 = F(140308, 10**6)

    def t_sq_from_bracket(N):
        return F(6, 1) * K["beta1"] / (F(N, 1) * K["T0"]) * F((35 - N) ** 2, 1) / (C0 * C0)

    assert t_sq_from_bracket(32) <= t32 * t32
    assert t_sq_from_bracket(33) <= t33 * t33
    print("Slice caps t(32) <= 213724/10^6 and t(33) <= 140308/10^6")
    print("also dominate the exact bounds derived from the cosine bracket.")

    # Fixed-cell transfer across sizes (for t=1).  In each fixed b-cell,
    # Z = a_upper^2 N/T0 increases with N, and both mu ceilings are affine
    # increasing in Z, so mu_bar(N) is nondecreasing in N.  On [0.85,0.96]
    # both shifted prefactors increase, the z-term increases in Z and mu,
    # and the crude small-mu branch increases with N.  Hence the ideal
    # cell majorant (without the harmless sqrt-rounding overestimate)
    # increases with N.  Therefore N=28 at t=1 covers every N<=28, and
    # N=31 at t=1 covers every N<=31; the t=1 norm cap needs no slice cap.
    cases = [
        (28, F(1, 1), 1551, "N<=28"),
        (31, F(1, 1), 1564, "N<=31"),
        (32, t32, 1564, "N=32"),
        (33, t33, 1566, "N=33"),
    ]

    results = {}
    for N, t, expected_k, label in cases:
        best, cell, max_mu = evaluate_cells(N, t, K)
        results[N] = (best, cell, max_mu)
        tk = target(expected_k, scale)
        prev = target(expected_k - 1, scale)
        assert best < tk, (N, expected_k)
        assert best >= prev, (N, expected_k - 1)
        print(f"N={N} t={float(t):.6f}: bound={dec(best):.12f} "
              f"threshold={expected_k} ({label}); "
              f"first passing={expected_k}; max mu={dec(max_mu):.12f}")
        if cell is not None:
            print(f"  maximizing cell i={cell['index']} "
                  f"b in [{cell['b_low']}, {cell['b_high']}], "
                  f"a={dec(cell['a']):.12f}, z={dec(cell['z']):.12f}, "
                  f"mu={dec(cell['mu']):.12f}")

    # Explicit global threshold assertions matching the coverage statement.
    b28 = results[28][0]
    b31 = results[31][0]
    b32 = results[32][0]
    b33 = results[33][0]
    assert b28 < target(1551, scale)
    assert b31 < target(1564, scale)
    assert b32 < target(1564, scale)
    assert b33 < target(1566, scale)
    assert target(1551, scale) < target(1564, scale) < target(1566, scale)

    # Optional numerical sensitivity test only. If four seventh roots
    # are not all equal, at least three unordered pairs differ, so the
    # squared resultant is at most 10+6 cos(2 pi/7). We do not assume
    # such a coordinate exists in the theorem. Replacing one of
    # the three old coordinate numerators 16 by this quantity gives the
    # numerator 42+6 cos(2 pi/7) in place of 3*16=48.  Bound cos(2 pi/7)
    # = 2c^2-1 above by 2 C1^2-1 and c below by C0.
    cos2_upper = 2 * C1 * C1 - 1
    t33_ref_sq = (F(2, 1) * K["beta1"] / (F(33, 1) * K["T0"]) *
                  (42 + 6 * cos2_upper) / (4 * C0 * C0))
    t33_ref = sqrt_upper(t33_ref_sq)
    assert t33_ref < t33
    b33_ref, cell_ref, mu_ref = evaluate_cells(33, t33_ref, K)
    assert b33_ref < b33
    assert b33_ref < target(1566, scale)
    assert b33_ref >= target(1565, scale)
    print(f"Refined N=33 slice cap t <= {dec(t33_ref):.12f}: "
          f"bound={dec(b33_ref):.12f}, threshold remains 1566; "
          f"max mu={dec(mu_ref):.12f}")
    if cell_ref is not None:
        print(f"  maximizing cell i={cell_ref['index']} "
              f"b in [{cell_ref['b_low']}, {cell_ref['b_high']}], "
              f"a={dec(cell_ref['a']):.12f}, z={dec(cell_ref['z']):.12f}, "
              f"mu={dec(cell_ref['mu']):.12f}")

    print("Coverage: strict row bounds for all size ranges:")
    print("  N <= 28 : 1551^48  (fixed-cell transfer from N=28, t=1)")
    print("  N <= 32 : 1564^48  (N=31, t=1 for N<=31; N=32 with its cap)")
    print("  N <= 33 : 1566^48  (N=33 with its cap; smaller sizes covered)")
    print("PASS")


if __name__ == "__main__":
    main()
