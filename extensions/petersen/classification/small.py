"""Exact small-network spanning-tree comparisons for 13 non-Petersen cores.

Python 3.9+, standard library only.  Run with assertions enabled:

    python3 -B small.py

Reads small_rivals.json from this directory and writes no files.

For the 13 non-Petersen eligible simple cubic cores H on ten vertices and
m=15..29, let C6(H,y) be the balanced spanning-tree count for edge lengths
y, and let A_m be the balanced Petersen placement with mask A_{m-15} in
the Petersen edge order.  The checker recomputes from the raw label lists,
refined anchors q, and six lower-eigenvalue integers in the data file:

1. The Petersen comparator C6(A_m) for m=15..29 from the Petersen edge
   order and A masks (2000 connected six-edge deletions), and the exact
   min_m C6(A_m)/(m/15)^6 = 7381125/4096 for m=15..28.
2. For all 13 rivals, F0=C6(H,q), gradient g, exact ceiling
   U_H=(15 max g)^6/(6^6 F0^5), eta_H=S max g/(6F0), the identity
   F0_norm eta^6=U_H, the stored ceiling, and all 15 exact tangent
   comparisons U_H (m/15)^6 < C6(A_m).
3. Determinant/gradient scaling for the six hard cores: exact
   fundamental-cycle determinant D=det(C diag(q) C^T), the adjugate-based
   d_e=N_ee, the exact identities D=F0(q) and F0 d_e = D g_e for every
   edge, K q=0, symmetry, and invariance of the cycle quadratic form
   under a second spanning tree.  The integer a_lb from the data file is
   certified by exact rational LDL positivity of A_K - a_lb (I+J_14),
   where A_K=B^T K B, K_ef=6N_ef^2-d_e d_f, B columns e_i-e_14.  The
   exact rational matrix identity M_H = S^2/(1350 D^2) K is also rebuilt
   directly from P_ef=sqrt(y0_e y0_f) S N_ef/(15D), which pins the 1350
   constant without a square root.
4. Exact greedy sorted-marginal minimum distance to the nearest
   unbalanced integer vector, for all 84 hard-core (core,m) problems
   m=15..28 (the 40 tangent-failing pairs are the needed ones), cross-
   checked against the stored distance table and witnesses.  The 30
   branches (coordinate zero, or coordinate at least three) cover every
   unbalanced vector; per-list marginals increase by 2, so the N
   smallest marginals form prefixes and minimise the branch.
5. Every (core,m) pair, 13*15=195.  Tangent pairs cover all y.  The
   remaining tangent-failing unbalanced pairs use the certified
   alpha_LB and exact greedy distance d2_min through
   s^2 >= alpha_LB d2_min/(30 (t eta)^2), disc(s_lo) < R.  The two
   residual core-5 pairs (m=21,22) use the exact squared-distance cutoff
   enumeration over all y; ties are retained.

A mathematical verdict failure or an input/binding/structural mismatch
prints FAIL and exits 1.

Scope: this is the non-Petersen unbalanced rival proof only.  Balanced
maxima (balanced.py), Petersen unbalanced (tree15.py) and any all-p
reliability, transport or priority claim are outside this checker.
"""
if not __debug__:
    raise SystemExit("Assertions required: run with python3 -B (no -O).")

import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

OWN = Path(__file__).resolve().parent
DATA_PATH = OWN / "small_rivals.json"


def fail(stage, msg):
    print("FAIL %s: %s" % (stage, msg), flush=True)
    raise SystemExit(1)


def rat(x):
    if not isinstance(x, Fraction):
        x = Fraction(x)
    return "%d/%d" % (x.numerator, x.denominator)


def dec(x, digits=15):
    return format(float(x), ".%dg" % digits)


def frac(value):
    if isinstance(value, Fraction):
        return value
    return Fraction(str(value))


def integer(value):
    if isinstance(value, int):
        return value
    return int(str(value))


# ---------------------------------------------------------------- linear algebra

def det_bareiss(mat):
    """Exact integer determinant by fraction-free Bareiss elimination."""
    n = len(mat)
    if n == 0:
        return 1
    a = [list(row) for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = piv * a[i][j] - a[i][k] * a[k][j]
                if num % prev != 0:
                    raise ArithmeticError("non-exact Bareiss division")
                a[i][j] = num // prev
        prev = piv
    return sign * a[n - 1][n - 1]


def adjugate(mat, det):
    n = len(mat)
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            minor = [[mat[r][c] for c in range(n) if c != i]
                     for r in range(n) if r != j]
            cof = det_bareiss(minor)
            if (i + j) & 1:
                cof = -cof
            adj[i][j] = cof
    for i in range(n):
        for j in range(n):
            s = sum(mat[i][k] * adj[k][j] for k in range(n))
            want = det if i == j else 0
            if s != want:
                fail("adjugate", "H0*adj mismatch at (%d,%d)" % (i, j))
    return adj


def exact_ldl_positive(mat):
    """True iff the symmetric matrix mat is positive definite (exact LDL)."""
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        piv = A[i][i]
        if piv <= 0:
            return False
        for r in range(i + 1, n):
            air = A[r][i]
            if air == 0:
                continue
            f = air / piv
            row_r = A[r]
            row_i = A[i]
            for c in range(i + 1, n):
                row_r[c] -= f * row_i[c]
    return True


def sumzero_matrix(K):
    n = 14
    last = 14
    return [[K[i][j] - K[i][last] - K[last][j] + K[last][last]
             for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------- graph / core

def validate_core(edges, name):
    if len(edges) != 15:
        fail("validate", "%s edges %d != 15" % (name, len(edges)))
    deg = [0] * 10
    seen = set()
    parent = list(range(10))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for u, v in edges:
        if not (0 <= u < 10 and 0 <= v < 10) or u == v:
            fail("validate", "%s bad edge %r" % (name, (u, v)))
        e = (u, v) if u < v else (v, u)
        if e in seen:
            fail("validate", "%s duplicate edge %r" % (name, e))
        seen.add(e)
        deg[u] += 1
        deg[v] += 1
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    if deg != [3] * 10:
        fail("validate", "%s degrees %r" % (name, deg))
    if len({find(x) for x in range(10)}) != 1:
        fail("validate", "%s not connected" % name)


def connected_without(edges, dmask):
    parent = list(range(10))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for i, (u, v) in enumerate(edges):
        if (dmask >> i) & 1:
            continue
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
    return len({find(x) for x in range(10)}) == 1


def survivors6(edges):
    out = []
    for c in range(1 << 15):
        if bin(c).count("1") != 6:
            continue
        if connected_without(edges, c):
            out.append(c)
    return out


def survivor_edges(mask):
    return tuple(i for i in range(15) if (mask >> i) & 1)


def value_gradient(survivors, q):
    f = 0
    g = [0] * 15
    for mask in survivors:
        s = survivor_edges(mask)
        left = [1]
        for j in s:
            left.append(left[-1] * q[j])
        f += left[-1]
        right = 1
        for t in range(5, -1, -1):
            g[s[t]] += left[t] * right
            right *= q[s[t]]
    return f, g


def c6_direct(survivors, y):
    tot = 0
    for mask in survivors:
        prod = 1
        for e in survivor_edges(mask):
            prod *= y[e]
        tot += prod
    return tot


def c6_det(C, y):
    """det(C diag(y) C^T), the exact survivor cotree sum."""
    H = [[sum(C[r][e] * C[s][e] * y[e] for e in range(15))
          for s in range(6)] for r in range(6)]
    return det_bareiss(H)


def spanning_tree(edges, order):
    parent = list(range(10))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    chosen = []
    for e in order:
        u, v = edges[e]
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            chosen.append(e)
            if len(chosen) == 9:
                break
    if len(chosen) != 9:
        return None
    if len({find(x) for x in range(10)}) != 1:
        return None
    return frozenset(chosen)


def cycle_basis_from_tree(edges, tree_set):
    tree_adj = [[] for _ in range(10)]
    for e, (u, v) in enumerate(edges):
        if e in tree_set:
            tree_adj[u].append((v, e))
            tree_adj[v].append((u, e))
    chords = [e for e in range(15) if e not in tree_set]
    if len(chords) != 6:
        fail("cycle", "chords %d != 6" % len(chords))
    rows = []
    for ce in chords:
        u0, v0 = edges[ce]
        par = {u0: (None, None)}
        stack = [u0]
        while stack and v0 not in par:
            x = stack.pop()
            for y, ei in tree_adj[x]:
                if y not in par:
                    par[y] = (x, ei)
                    stack.append(y)
        if v0 not in par:
            fail("cycle", "tree path missing")
        vec = [0] * 15
        vec[ce] = 1
        cur = v0
        while par[cur][0] is not None:
            prev, ei = par[cur]
            u, v = edges[ei]
            direction = 1 if (u, v) == (prev, cur) else -1
            vec[ei] = -direction
            cur = prev
        div = [0] * 10
        for ei, x in enumerate(vec):
            if x:
                a, b = edges[ei]
                div[a] += x
                div[b] -= x
        if any(div):
            fail("cycle", "cycle divergence nonzero")
        rows.append(vec)
    # Rows are independent: the chord pattern is the identity.
    chord_pos = {e: i for i, e in enumerate(chords)}
    for i, ce in enumerate(chords):
        for cc, j in chord_pos.items():
            want = 1 if cc == ce else 0
            if rows[i][cc] != want:
                fail("cycle", "chord pattern not identity")
    return rows


def build_K(edges, C, q):
    S = sum(q)
    H0 = [[0] * 6 for _ in range(6)]
    for e in range(15):
        col = [C[r][e] for r in range(6)]
        if not any(col):
            continue
        qe = q[e]
        for a in range(6):
            ca = col[a]
            if ca == 0:
                continue
            for b in range(6):
                cb = col[b]
                if cb:
                    H0[a][b] += qe * ca * cb
    for a in range(6):
        for b in range(6):
            if H0[a][b] != H0[b][a]:
                fail("K", "H0 asymmetric")
    D = det_bareiss(H0)
    if D == 0:
        fail("K", "singular H0")
    adj = adjugate(H0, D)
    if D < 0:
        D = -D
        adj = [[-x for x in row] for row in adj]
    supp = [[(a, C[a][e]) for a in range(6) if C[a][e]] for e in range(15)]
    N = [[0] * 15 for _ in range(15)]
    for e in range(15):
        for f in range(15):
            s = 0
            for a, ca in supp[e]:
                for b, cb in supp[f]:
                    if adj[a][b]:
                        s += ca * adj[a][b] * cb
            N[e][f] = s
    d = [N[e][e] for e in range(15)]
    K = [[6 * N[e][f] * N[e][f] - d[e] * d[f] for f in range(15)]
         for e in range(15)]
    for e in range(15):
        for f in range(15):
            if K[e][f] != K[f][e]:
                fail("K", "not symmetric")
        if sum(K[e][f] * q[f] for f in range(15)) != 0:
            fail("K", "K q != 0 at row %d" % e)
    return S, D, K, d, N


def second_tree(edges, first):
    orders = [list(reversed(range(15)))]
    for shift in range(1, 15):
        orders.append([(i * 7 + shift) % 15 for i in range(15)])
    for order in orders:
        tree = spanning_tree(edges, order)
        if tree is not None and tree != first:
            return tree
    fail("cycle", "no second spanning tree found")


# ---------------------------------------------------------------- exact distances

def greedy_unbalanced(q, m):
    """Exact minimum of sum_i (S y_i - m q_i)^2 over nonnegative integers
    y with sum m and at least one coordinate outside {1,2}.

    Branches: one coordinate fixed to 0, or one coordinate based at 3.
    In a branch, per-coordinate marginal costs increase by 2, so the N
    smallest marginals are prefix-closed and minimise the branch; the
    branches overlap but every unbalanced vector lies in at least one.
    """
    S = sum(q)
    qm = [m * x for x in q]
    base_zero = sum(x * x for x in qm)
    best = None
    best_y = None
    best_branch = None
    tests = 0

    for i in range(15):
        terms = []
        for j in range(15):
            if j == i:
                continue
            for k in range(m):
                # value k -> k+1; marginal numerator over S
                terms.append((S * (2 * k + 1) - 2 * qm[j], j, k))
        terms.sort()
        take = terms[:m]
        total = base_zero + S * sum(t[0] for t in take)
        y = [0] * 15
        for _, j, k in take:
            y[j] = k + 1
        _check_branch(y, q, m, S, total, i, "zero", take, 0)
        tests += 1
        if best is None or total < best:
            best, best_y, best_branch = total, y, ("zero", i)

    for i in range(15):
        init = base_zero - qm[i] * qm[i] + (3 * S - qm[i]) ** 2
        terms = []
        for j in range(15):
            lo = 3 if j == i else 0
            for k in range(lo, min(m + 1, lo + m)):
                terms.append((S * (2 * k + 1) - 2 * qm[j], j, k))
        terms.sort()
        take = terms[:m - 3]
        total = init + S * sum(t[0] for t in take)
        y = [0] * 15
        y[i] = 3
        for _, j, k in take:
            y[j] = k + 1
        _check_branch(y, q, m, S, total, i, "ge3", take, 3)
        tests += 1
        if best is None or total < best:
            best, best_y, best_branch = total, y, ("ge3", i)

    if best is None:
        fail("greedy", "no branch")
    if best < 0:
        fail("greedy", "negative minimum")
    if sum(best_y) != m:
        fail("greedy", "witness sum")
    if all(v in (1, 2) for v in best_y):
        fail("greedy", "witness is balanced")
    direct = sum((S * best_y[e] - m * q[e]) ** 2 for e in range(15))
    if direct != best:
        fail("greedy", "witness cost mismatch")
    return best, best_y, best_branch, tests


def _check_branch(y, q, m, S, total, i, kind, take, lo):
    if sum(y) != m or min(y) < 0:
        fail("greedy", "branch witness sum/nonnegativity")
    if kind == "zero":
        if y[i] != 0:
            fail("greedy", "zero branch witness")
    else:
        if y[i] < 3:
            fail("greedy", "ge3 branch witness")
    direct = sum((S * y[e] - m * q[e]) ** 2 for e in range(15))
    if direct != total:
        fail("greedy", "branch cost mismatch")
    # prefix property of the selected K-smallest marginals, list by list
    counts = {}
    for _, j, k in take:
        counts.setdefault(j, []).append(k)
    for j, ks in counts.items():
        expected_lo = lo if j == i else 0
        if kind == "zero" and j == i:
            fail("greedy", "zero branch has deleted-column marginal")
        if sorted(ks) != list(range(expected_lo, expected_lo + len(ks))):
            fail("greedy", "marginals not prefix-closed")


def sqrt_lower_frac(x, scale=10 ** 12):
    if x < 0:
        fail("sqrt", "negative")
    p, qq = x.numerator, x.denominator
    T = (p * scale * scale) // qq
    k = isqrt(T)
    r = Fraction(k, scale)
    if r * r > x:
        fail("sqrt", "lower bound too high")
    return r


def disc(s):
    return (1 + 5 * s) * (1 - s) ** 5


# ---------------------------------------------------------------- enumeration

def enumerate_leaves(q, S, m, cutoff, tag):
    """All y >= 0 integer, sum m, with sum_i (S y_i - m q_i)^2 <= cutoff."""
    term = [[(S * v - m * q[i]) ** 2 for v in range(m + 1)] for i in range(15)]
    INF = cutoff + 1
    suf = [[INF] * (m + 1) for _ in range(16)]
    suf[15][0] = 0
    for i in range(14, -1, -1):
        ti = term[i]
        prev = suf[i + 1]
        cur = suf[i]
        for R in range(m + 1):
            best = INF
            for v in range(R + 1):
                val = ti[v] + prev[R - v]
                if val < best:
                    best = val
            cur[R] = best
    if suf[0][m] > cutoff:
        return [], 0
    leaves = []
    y = [0] * 15
    nodes = [0]

    def dfs(i, rem, cost):
        nodes[0] += 1
        if i == 15:
            if rem == 0 and cost <= cutoff:
                leaves.append(tuple(y))
            return
        ti = term[i]
        prev = suf[i + 1]
        for v in range(rem + 1):
            nc = cost + ti[v]
            if nc > cutoff:
                continue
            r = rem - v
            if nc + prev[r] > cutoff:
                continue
            y[i] = v
            dfs(i + 1, r, nc)

    dfs(0, m, 0)
    for yt in leaves:
        if sum(yt) != m or min(yt) < 0:
            fail(tag, "bad leaf")
        c = sum((S * yt[i] - m * q[i]) ** 2 for i in range(15))
        if c > cutoff:
            fail(tag, "leaf over cutoff")
    return leaves, nodes[0]


def cutoff_for_target(m, target, U, t, eta, F0_norm, S, alpha):
    R = Fraction(target) / (U * t ** 6)
    if not (0 < R < 1):
        fail("cutoff", "R not in (0,1)")
    Dg = 10 ** 12
    pnum, pden = R.numerator, R.denominator
    if not pden > pnum:
        fail("cutoff", "disc(0) <= R")
    lo, hi = 0, Dg
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        val = pden * (Dg + 5 * mid) * (Dg - mid) ** 5
        if val <= pnum * Dg ** 6:
            hi = mid
        else:
            lo = mid
    n = hi
    sbar = Fraction(n, Dg)
    if not disc(sbar) <= R:
        fail("cutoff", "disc(sbar) > R")
    if n > 0 and not disc(Fraction(n - 1, Dg)) > R:
        fail("cutoff", "sbar not minimal grid point")
    if sbar >= 1:
        fail("cutoff", "sbar >= 1")
    mbar2bar = (t * eta) ** 2
    if mbar2bar ** 3 != U * t ** 6 / F0_norm:
        fail("cutoff", "mbar2bar cube identity")
    Sbar = 30 * mbar2bar * sbar ** 2
    cutoff_frac = Fraction(S * S) * Sbar / alpha
    Cint = cutoff_frac.numerator // cutoff_frac.denominator
    if Cint < 0:
        fail("cutoff", "negative cutoff")
    return {
        "R": R, "sbar": sbar, "disc_sbar": disc(sbar),
        "mbar2bar": mbar2bar, "Sbar": Sbar,
        "cutoff_frac": cutoff_frac, "cutoff": Cint,
    }


# ---------------------------------------------------------------- main

def main():
    print("Small-network spanning-tree verifier: 13 non-Petersen cores, "
          "m=15..29", flush=True)
    if not DATA_PATH.exists():
        fail("inputs", "small_rivals.json missing")
    data = json.loads(DATA_PATH.read_text())
    if data.get("format") != 1:
        fail("inputs", "data format mismatch")
    rivals = [int(h) for h in data["rivals"]]
    hard = [int(h) for h in data["hard"]]
    if rivals != [2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17]:
        fail("inputs", "rival list")
    if hard != [4, 5, 6, 12, 16, 17]:
        fail("inputs", "hard list")

    # ---- Petersen comparator -------------------------------------------------
    pet_edges = [(int(u), int(v)) for u, v in data["petersen"]["edges"]]
    validate_core(pet_edges, "Petersen")
    pet_surv = survivors6(pet_edges)
    if len(pet_surv) != data["petersen"]["cotrees"]:
        fail("petersen", "cotrees %d" % len(pet_surv))
    a_masks = [int(x) for x in data["petersen"]["A_masks"]]
    if len(a_masks) != 15:
        fail("petersen", "A mask count")
    c6a = {}
    for m in range(15, 30):
        r = m - 15
        mask = a_masks[r]
        if bin(mask).count("1") != r:
            fail("petersen", "mask popcount at m=%d" % m)
        lengths = [1 + ((mask >> e) & 1) for e in range(15)]
        if sum(lengths) != m:
            fail("petersen", "mask sum at m=%d" % m)
        total = 0
        for sm in pet_surv:
            prod = 1
            for e in survivor_edges(sm):
                prod *= lengths[e]
            total += prod
        c6a[m] = total
        want = integer(data["petersen"]["C6A"][str(m)])
        if total != want:
            fail("petersen", "C6(A_%d)=%d != %d" % (m, total, want))
    min_ratio = min(Fraction(c6a[m]) / Fraction(m, 15) ** 6
                    for m in range(15, 29))
    if min_ratio != Fraction(data["petersen"]["min_ratio"]):
        fail("petersen", "min ratio %s" % rat(min_ratio))
    if min_ratio != Fraction(7381125, 4096):
        fail("petersen", "exact min ratio")
    print("Petersen: cotrees=%d; C6(A_m) m=15..29 recomputed; "
          "min_ratio=7381125/4096 at m=20" % len(pet_surv), flush=True)

    # ---- rival cores: value, gradient, ceiling, tangent ---------------------
    core_info = {}
    for h in rivals:
        entry = data["cores"][str(h)]
        edges = [(int(u), int(v)) for u, v in entry["edges"]]
        q = [integer(x) for x in entry["q"]]
        if len(q) != 15 or min(q) <= 0:
            fail("core%d" % h, "anchor shape/positivity")
        validate_core(edges, "core%d" % h)
        surv = survivors6(edges)
        if len(surv) != entry["survivors_expected"]:
            fail("core%d" % h, "survivors %d != %d"
                 % (len(surv), entry["survivors_expected"]))
        F0, g = value_gradient(surv, q)
        S = sum(q)
        if sum(a * b for a, b in zip(q, g)) != 6 * F0:
            fail("core%d" % h, "Euler identity")
        max_g = max(g)
        num = (15 * max_g) ** 6
        den = 6 ** 6 * F0 ** 5
        U = Fraction(num, den)
        eta = Fraction(S * max_g, 6 * F0)
        if eta < 1:
            fail("core%d" % h, "eta < 1")
        F0_norm = F0 * Fraction(15, S) ** 6
        if F0_norm * eta ** 6 != U:
            fail("core%d" % h, "U != F0_norm eta^6")
        ceil_re = (10 ** 6 * num + den - 1) // den
        expected = entry["expected"]
        if integer(expected["S"]) != S:
            fail("core%d" % h, "S mismatch")
        if integer(expected["F0"]) != F0:
            fail("core%d" % h, "F0 mismatch")
        if integer(expected["max_g"]) != max_g:
            fail("core%d" % h, "max_g mismatch")
        if integer(expected["U_ceiling_millionths"]) != ceil_re:
            fail("core%d" % h, "U ceiling mismatch")
        if frac(expected["eta"]) != eta:
            fail("core%d" % h, "eta mismatch")
        tangent = {}
        fails = []
        for m in range(15, 30):
            lhs = U * Fraction(m, 15) ** 6
            rhs = Fraction(c6a[m])
            ok = lhs < rhs
            tangent[m] = {
                "lhs": lhs, "rhs": rhs, "pass": ok, "margin": rhs - lhs,
                "R": rhs / lhs,
            }
            if m <= 28 and not ok:
                fails.append(m)
        expected_fails = [int(x) for x in expected["tangent_fails"]]
        if fails != expected_fails:
            fail("core%d" % h, "tangent failing set %r != %r"
                 % (fails, expected_fails))
        if not tangent[29]["pass"]:
            fail("core%d" % h, "m=29 tangent failed")
        core_info[h] = {
            "edges": edges, "q": q, "surv": surv, "S": S,
            "F0": F0, "g": g, "max_g": max_g, "U": U, "eta": eta,
            "F0_norm": F0_norm, "ceiling": ceil_re,
            "tangent": tangent, "fails": fails,
        }
        print("core %2d: surv=%4d F0=%s U=%.9f eta-1=%.3e tangent_fails=%r"
              % (h, len(surv), str(F0)[:18] + ("..." if len(str(F0)) > 18 else ""),
                 float(U), float(eta - 1), fails), flush=True)

    # ---- hard cores: determinant scaling, cycle quadratic form, LDL --------
    hard_info = {}
    for h in hard:
        ci = core_info[h]
        edges = ci["edges"]
        q = ci["q"]
        S = ci["S"]
        F0 = ci["F0"]
        g = ci["g"]
        entry = data["cores"][str(h)]
        expected = entry["expected"]
        basis1 = [int(x) for x in expected["basis1_tree"]]
        if len(set(basis1)) != 9:
            fail("core%d" % h, "basis1 tree size")
        tree1 = frozenset(basis1)
        if len(tree1) != 9 or spanning_tree(edges, list(basis1)) != tree1:
            fail("core%d" % h, "basis1 is not a spanning tree")
        C1 = cycle_basis_from_tree(edges, tree1)
        S1, D1, K1, d1, N1 = build_K(edges, C1, q)
        if S1 != S:
            fail("core%d" % h, "S mismatch in build_K")
        # Determinant and gradient/scaling identities.
        if D1 != F0:
            fail("core%d" % h, "determinant D != F0")
        for e in range(15):
            if F0 * d1[e] != D1 * g[e]:
                fail("core%d" % h, "scaling F0*d != D*g at edge %d" % e)
        # Direct reconstruction of M_H from the projection P_ef:
        # P_ef = sqrt(y0_e y0_f) * (S/(15 D)) N_ef, G=P o P,
        # w=diag(P), M_H = D0^{-1}(G - ww^T/6)D0^{-1}; avoids square roots
        # by using G_ef = y0_e y0_f (S/(15D))^2 N_ef^2 and
        # w_e = y0_e (S/(15D)) d_e.  Must equal S^2/(1350 D^2) K.
        y0 = [Fraction(15 * q[e], S) for e in range(15)]
        pf = Fraction(S, 15 * D1)
        Gmat = [[y0[e] * y0[f] * pf * pf * N1[e][f] * N1[e][f]
                 for f in range(15)] for e in range(15)]
        wvec = [y0[e] * pf * d1[e] for e in range(15)]
        Mdir = [[(Gmat[e][f] - wvec[e] * wvec[f] / 6)
                 / (y0[e] * y0[f])
                 for f in range(15)] for e in range(15)]
        Mform = [[Fraction(S * S, 1350 * D1 * D1) * K1[e][f]
                  for f in range(15)] for e in range(15)]
        for e in range(15):
            for f in range(15):
                if Mdir[e][f] != Mform[e][f]:
                    fail("core%d" % h, "M_H direct formula mismatch (%d,%d)"
                         % (e, f))
        tree2 = second_tree(edges, tree1)
        C2 = cycle_basis_from_tree(edges, tree2)
        S2, D2, K2, d2, N2 = build_K(edges, C2, q)
        if S2 != S or D2 != D1:
            fail("core%d" % h, "second basis S/D mismatch")
        for e in range(15):
            for f in range(15):
                if K1[e][f] * D2 * D2 != K2[e][f] * D1 * D1:
                    fail("core%d" % h, "basis invariance at (%d,%d)" % (e, f))
        AK = sumzero_matrix(K1)
        for i in range(14):
            for j in range(14):
                if AK[i][j] != AK[j][i]:
                    fail("core%d" % h, "A_K asymmetric")
        xvec = [((i * 7 + 3) % 11) - 5 for i in range(14)]
        delta = xvec + [-sum(xvec)]
        lhs = sum(xvec[i] * AK[i][j] * xvec[j]
                  for i in range(14) for j in range(14))
        rhs = sum(delta[e] * K1[e][f] * delta[f]
                  for e in range(15) for f in range(15))
        if lhs != rhs:
            fail("core%d" % h, "sum-zero quadratic mismatch")
        a_lb = integer(entry["lambda_K_lb_integer"])
        if a_lb <= 0:
            fail("core%d" % h, "a_lb nonpositive")
        E = [[2 if i == j else 1 for j in range(14)] for i in range(14)]
        cert = [[AK[i][j] - a_lb * E[i][j] for j in range(14)]
                for i in range(14)]
        if not exact_ldl_positive(cert):
            fail("core%d" % h, "LDL certificate failed")
        c_scale = Fraction(S * S, 1350 * D1 * D1)
        alpha = c_scale * a_lb
        if alpha != frac(expected["alpha_lb"]):
            fail("core%d" % h, "alpha_LB mismatch")
        if D1 != integer(expected["D_det"]):
            fail("core%d" % h, "D_det mismatch")
        hard_info[h] = {
            "S": S, "D": D1, "F0": F0, "d": d1, "K": K1, "A_K": AK,
            "C": C1, "a_lb": a_lb, "alpha": alpha,
            "basis1": sorted(tree1), "basis2": sorted(tree2), "cert": True,
            "M_formula_exact": True,
        }
        print("hard core %2d: D=F0=%s... d==g? %s alpha_LB=%.12f"
              % (h, str(D1)[:16], all(d1[e] == g[e] for e in range(15)),
                 float(alpha)), flush=True)

    # ---- exact greedy distances, cross-checked against stored table --------
    greedy_rows = {}
    greedy_matches = 0
    greedy_total = 0
    for h in hard:
        ci = core_info[h]
        q = ci["q"]
        S = ci["S"]
        rows = {}
        for m in range(15, 29):
            mincost, y, branch, tests = greedy_unbalanced(q, m)
            expected = data["cores"][str(h)]["expected"]["dp"][str(m)]
            dp_mincost = integer(expected["mincost"])
            if mincost != dp_mincost:
                fail("core%d" % h, "m=%d greedy %d != DP %d"
                     % (m, mincost, dp_mincost))
            dp_witness = [int(x) for x in expected["witness"]]
            dp_cost = sum((S * dp_witness[e] - m * q[e]) ** 2 for e in range(15))
            if dp_cost != dp_mincost:
                fail("core%d" % h, "m=%d DP witness cost mismatch" % m)
            d2 = Fraction(mincost, S * S)
            if d2 != frac(expected["d2"]):
                fail("core%d" % h, "m=%d d2 mismatch" % m)
            if sum(y) != m or all(v in (1, 2) for v in y):
                fail("core%d" % h, "m=%d greedy witness invalid" % m)
            rows[m] = {
                "mincost": mincost, "d2": d2, "witness": y,
                "branch": list(branch), "dp_mincost": dp_mincost,
                "dp_match": True, "branches": tests,
                "needed": m in ci["fails"],
            }
            greedy_matches += 1
            greedy_total += 1
        greedy_rows[h] = rows
    if greedy_matches != 84:
        fail("greedy", "matches %d != 84" % greedy_matches)
    print("greedy: 84/84 exact minima match the stored table; "
          "40 needed pairs marked", flush=True)

    # ---- 195 pair verdicts --------------------------------------------------
    pairs = []
    fallback_pending = []
    for h in rivals:
        ci = core_info[h]
        S = ci["S"]
        eta = ci["eta"]
        for m in range(15, 30):
            t = Fraction(m, 15)
            tan = ci["tangent"][m]
            rec = {
                "core": h, "m": m, "t": rat(t),
                "C6A": c6a[m], "R": rat(tan["R"]),
                "tangent_lhs": rat(tan["lhs"]),
                "tangent_margin": rat(tan["margin"]),
            }
            if tan["pass"]:
                rec.update({"method": "tangent", "coverage": "all_y",
                            "status": "certified"})
                pairs.append(rec)
                continue
            if m == 29:
                fail("pair", "m=29 tangent failed at core %d" % h)
            if h not in hard:
                fail("pair", "easy core %d has a tangent failure" % h)
            hi = hard_info[h]
            alpha = hi["alpha"]
            row = greedy_rows[h][m]
            d2 = row["d2"]
            s2 = alpha * d2 / (30 * (t * eta) ** 2)
            if s2 >= 1:
                fail("pair", "core%d m=%d s2>=1 (vacuous branch)" % (h, m))
            s_lo = sqrt_lower_frac(s2)
            d_lo = disc(s_lo)
            R = tan["R"]
            rec.update({
                "d2": rat(d2), "s2": rat(s2), "s_lo": rat(s_lo),
                "disc": rat(d_lo), "s_lo_decimal": dec(s_lo),
                "disc_decimal": dec(d_lo),
                "R_decimal": dec(R),
                "greedy_witness": row["witness"],
            })
            if d_lo < R:
                rec.update({"method": "alpha_LB+greedy",
                            "coverage": "unbalanced",
                            "status": "certified",
                            "margin": rat(R - d_lo)})
                pairs.append(rec)
            elif (h, m) in ((5, 21), (5, 22)):
                rec.update({"method": "cutoff_enumeration",
                            "coverage": "all_y",
                            "status": "pending_fallback",
                            "distance_filter_failed": True,
                            "excess": rat(d_lo - R)})
                fallback_pending.append(rec)
            else:
                rec.update({"method": "unresolved",
                            "coverage": "unbalanced",
                            "status": "unresolved",
                            "excess": rat(d_lo - R)})
                pairs.append(rec)

    # ---- Exact cutoff enumeration for the two residual core-5 pairs --------
    fallback_out = {}
    for rec in fallback_pending:
        h = rec["core"]
        m = rec["m"]
        ci = core_info[h]
        hi = hard_info[h]
        S = ci["S"]
        eta = ci["eta"]
        U = ci["U"]
        F0_norm = ci["F0_norm"]
        alpha = hi["alpha"]
        target = c6a[m]
        t = Fraction(m, 15)
        cut = cutoff_for_target(m, target, U, t, eta, F0_norm, S, alpha)
        exp = data["fallback_expected"][str(m)]
        if cut["sbar"] != frac(exp["sbar"]):
            fail("fallback", "m=%d sbar mismatch" % m)
        if cut["cutoff"] != integer(exp["cutoff_floor"]):
            fail("fallback", "m=%d cutoff mismatch" % m)
        if c6_det(hi["C"], ci["q"]) != ci["F0"]:
            fail("fallback", "m=%d determinant evaluator at anchor" % m)
        if c6_det(hi["C"], [1] * 15) != len(ci["surv"]):
            fail("fallback", "m=%d determinant evaluator at ones" % m)
        leaves, nodes = enumerate_leaves(ci["q"], S, m, cut["cutoff"],
                                         "fallback m=%d" % m)
        if len(leaves) != exp["leaves"]:
            fail("fallback", "m=%d leaves %d != %d"
                 % (m, len(leaves), exp["leaves"]))
        # Independent evaluator cross-check on boundary leaves.
        for y in leaves[:3] + leaves[-3:]:
            if c6_det(hi["C"], y) != c6_direct(ci["surv"], y):
                fail("fallback", "m=%d evaluator mismatch" % m)
        values = []
        best_val = None
        best_y = None
        count_ge = 0
        balanced = 0
        unbalanced = 0
        for y in leaves:
            val = c6_det(hi["C"], y)
            values.append(val)
            if all(v in (1, 2) for v in y):
                balanced += 1
            else:
                unbalanced += 1
            if best_val is None or val > best_val:
                best_val, best_y = val, list(y)
            if val >= target:
                count_ge += 1
        if balanced != exp["balanced_leaves"] or unbalanced != exp["unbalanced_leaves"]:
            fail("fallback", "m=%d shell counts mismatch" % m)
        max_matches_expected = (best_val == integer(exp["max_C6"]))
        # direct survivor-sum cross-check at anchor, all-ones, and argmax
        if c6_direct(ci["surv"], ci["q"]) != ci["F0"]:
            fail("fallback", "m=%d anchor direct check" % m)
        if c6_direct(ci["surv"], [1] * 15) != len(ci["surv"]):
            fail("fallback", "m=%d ones direct check" % m)
        if c6_direct(ci["surv"], best_y) != best_val:
            fail("fallback", "m=%d argmax direct check" % m)
        rec.update({
            "status": "certified" if count_ge == 0 else "falsified",
            "sbar": rat(cut["sbar"]), "cutoff": str(cut["cutoff"]),
            "leaves": len(leaves), "enum_nodes": nodes,
            "balanced_leaves": balanced, "unbalanced_leaves": unbalanced,
            "max_C6": str(best_val), "argmax_y": best_y,
            "gap_A": str(target - best_val), "count_ge_A": count_ge,
            "max_matches_expected": max_matches_expected,
            "direct_checks": True,
        })
        fallback_out[str(m)] = rec
        pairs.append(rec)
        print("fallback core %d m=%d: leaves=%d max_C6=%d gapA=%d "
              "count_ge=%d max_match=%s"
              % (h, m, len(leaves), best_val, target - best_val, count_ge,
                 max_matches_expected), flush=True)

    # ---- summary ------------------------------------------------------------
    status_counts = {}
    method_counts = {}
    coverage_counts = {}
    failed_pairs = []
    for rec in pairs:
        status_counts[rec["status"]] = status_counts.get(rec["status"], 0) + 1
        method_counts[rec["method"]] = method_counts.get(rec["method"], 0) + 1
        coverage_counts[rec["coverage"]] = coverage_counts.get(rec["coverage"], 0) + 1
        if rec["status"] != "certified":
            failed_pairs.append([rec["core"], rec["m"], rec["status"]])
    expected_methods = {
        "tangent": 155, "alpha_LB+greedy": 38,
        "cutoff_enumeration": 2,
    }
    method_counts_match = (method_counts == expected_methods)
    pairs_count_ok = (len(pairs) == 195)
    fallback_crosscheck_ok = all(r.get("max_matches_expected")
                                 for r in fallback_out.values())
    fallback_present = (sorted(int(k) for k in fallback_out) == [21, 22])

    print("Petersen comparator: C6(A_m) m=15..29 = %s"
          % [c6a[m] for m in range(15, 30)], flush=True)
    print("Petersen comparator: min ratio %s at m=20" % rat(min_ratio),
          flush=True)
    print("summary: pairs=%d status=%r methods=%r coverage=%r"
          % (len(pairs), status_counts, method_counts, coverage_counts),
          flush=True)
    if (not pairs_count_ok or not method_counts_match or not fallback_present
            or not fallback_crosscheck_ok or failed_pairs):
        for fp in failed_pairs:
            print("NOT CERTIFIED core %d m %d: %s" % tuple(fp), flush=True)
        if not pairs_count_ok:
            print("PAIR COUNT %d != 195" % len(pairs), flush=True)
        if not method_counts_match:
            print("METHOD COUNTS %r != %r" % (method_counts, expected_methods),
                  flush=True)
        if not fallback_present:
            print("FALLBACK MISSING: %r" % sorted(fallback_out), flush=True)
        if not fallback_crosscheck_ok:
            print("FALLBACK CROSS-CHECK MISMATCH", flush=True)
        print("Verdict: FAIL", flush=True)
        raise SystemExit(1)
    print("PASS: all 195 comparisons certified; 155 tangent all-y + "
          "38 greedy unbalanced + 2 exact fallback all-y", flush=True)


if __name__ == "__main__":
    main()
