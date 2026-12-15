"""Exact derivative certificate for the balanced Petersen reliability bound.

Standard library only.  No project imports, file reads or machine limits.

The script reconstructs, from the raw Petersen graph (the Kneser graph
KG(5,2) with a fixed edge order), all derivative data needed for the
degree-three, degree-four and degree-five balanced-witness comparison:

* connected k-edge deletion counts a(U), k = 3,4,5;
* the gradient and Hessian pair-type data and Hessian eigenvalues
  -mu_a on the line-graph eigenspaces V_a (a = 2,-1,-2);
* the projected Gram matrices B_{k,j} = T_j (P tensor ... tensor P) T_j^T
  (j-1 projections), computed in two independent ways: the exact
  inclusion-exclusion formula and literal tensor contraction with
  Q = 15 P = 15 I - J;
* the exact eigenvalues lambda_{k,j,a} and L_{k,j,a} = lambda/(j!)^2;
* the balanced witness polynomials W_{k,r}(b) for all 15 ordered
  placements in the public table;
* all 75 exact shifted polynomials in s = b - 2 (15 for k=3,
  15 for k=4, 45 for k=5 across the three spectral modes), proving
  strict positivity for every b >= 2.

Imported mathematical inputs: the balanced placement masks (transcribed
below from the public Petersen notes and checked for popcounts), the
star envelope for k=3, and the reduction/concavity/classification steps
that reduce arbitrary graphs to this Petersen sphere comparison.  The
script certifies only the finite exact algebra and rational inequalities
stated in its output.  It makes no priority or external-validation claim.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled (do not pass -O).")

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, factorial, isqrt

# ---------------------------------------------------------------------------
# Raw graph: Petersen = KG(5,2).  Vertices are 2-subsets of {0,...,4};
# edges join disjoint 2-subsets, in lexicographic order.
# ---------------------------------------------------------------------------
VERTICES = list(combinations(range(5), 2))
EDGES = []
EDGE_LABELS = []
for a, b in combinations(range(len(VERTICES)), 2):
    if set(VERTICES[a]).isdisjoint(VERTICES[b]):
        EDGES.append((a, b))
        EDGE_LABELS.append(
            "".join(map(str, VERTICES[a])) + "-" + "".join(map(str, VERTICES[b]))
        )
assert len(EDGES) == 15
assert EDGE_LABELS == [
    "01-23", "01-24", "01-34", "02-13", "02-14", "02-34",
    "03-12", "03-14", "03-24", "04-12", "04-13", "04-23",
    "12-34", "13-24", "14-23",
]

# Check the graph is simple, 3-regular, connected, on 10 vertices.
DEGREE = [0] * 10
for u, v in EDGES:
    DEGREE[u] += 1
    DEGREE[v] += 1
assert DEGREE == [3] * 10
SEEN = {0}
STACK = [0]
while STACK:
    x = STACK.pop()
    for ei, (u, v) in enumerate(EDGES):
        y = v if u == x else (u if v == x else None)
        if y is not None and y not in SEEN:
            SEEN.add(y)
            STACK.append(y)
assert len(SEEN) == 10

# Ordered masks A_r, r=0..14, from the public balanced-placement table.
MASKS = [
    0, 1, 9, 73, 649, 5393, 683, 747, 1771, 6043, 15261, 7647,
    4095, 8191, 16383,
]
assert len(MASKS) == 15
for r, mask in enumerate(MASKS):
    assert bin(mask).count("1") == r

# ---------------------------------------------------------------------------
# Line graph of the Petersen graph and its pair kinds.
# kind 0: incident edges; kind 1: disjoint edges with a common line-graph
# neighbour; kind 2: the remaining disjoint pairs.
# ---------------------------------------------------------------------------
KIND = [[None] * 15 for _ in range(15)]
EDGE_SET = [set(EDGES[i]) for i in range(15)]
for i in range(15):
    for l in range(15):
        if i == l:
            continue
        if EDGE_SET[i] & EDGE_SET[l]:
            KIND[i][l] = 0
        elif any(
            g != i and g != l
            and (EDGE_SET[g] & EDGE_SET[i])
            and (EDGE_SET[g] & EDGE_SET[l])
            for g in range(15)
        ):
            KIND[i][l] = 1
        else:
            KIND[i][l] = 2
assert all(KIND[i][l] == KIND[l][i] for i in range(15) for l in range(15) if i != l)
PAIR_COUNTS = Counter(KIND[i][l] for i in range(15) for l in range(15) if i != l)
assert sum(PAIR_COUNTS.values()) == 210
print("Petersen graph: 10 vertices, 15 edges, cubic and connected")
print("ordered line-graph pair-kind counts (incident, common-neighbour, other):",
      PAIR_COUNTS[0], PAIR_COUNTS[1], PAIR_COUNTS[2])

A = [[1 if (i != l and KIND[i][l] == 0) else 0 for l in range(15)]
     for i in range(15)]


def matmul(X, Y):
    n = len(X)
    return [[sum(X[i][t] * Y[t][j] for t in range(n)) for j in range(n)]
            for i in range(n)]


A2 = matmul(A, A)
for i in range(15):
    for l in range(15):
        want = 4 if i == l else (0 if KIND[i][l] == 2 else 1)
        assert A2[i][l] == want

I15 = [[F(1) if i == j else F(0) for j in range(15)] for i in range(15)]


def shifted_A(c):
    return [[A[i][j] + (c if i == j else 0) for j in range(15)]
            for i in range(15)]


def make_projector(root, others):
    num = I15
    for other in others:
        num = matmul(num, shifted_A(-other))
    den = 1
    for other in others:
        den *= (root - other)
    return [[num[i][j] / den for j in range(15)] for i in range(15)]


PROJ = {
    4: make_projector(4, [2, -1, -2]),
    2: make_projector(2, [4, -1, -2]),
    -1: make_projector(-1, [4, 2, -2]),
    -2: make_projector(-2, [4, 2, -1]),
}
for i in range(15):
    for j in range(15):
        assert sum(PROJ[a][i][j] for a in (4, 2, -1, -2)) == (1 if i == j else 0)
        assert PROJ[4][i][j] == F(1, 15)
DIMS = {}
for a in (4, 2, -1, -2):
    Pa = PROJ[a]
    tr = sum(Pa[i][i] for i in range(15))
    assert tr.denominator == 1
    DIMS[a] = tr.numerator
    assert matmul(Pa, Pa) == Pa
    assert matmul([[F(v) for v in row] for row in A], Pa) == [
        [a * Pa[i][j] for j in range(15)] for i in range(15)
    ]
    for b in (4, 2, -1, -2):
        if b != a:
            Z = matmul(Pa, PROJ[b])
            assert all(v == 0 for row in Z for v in row)
assert DIMS == {4: 1, 2: 5, -1: 4, -2: 5}
print("line-graph projectors: dimension tuple (a=4,2,-1,-2) =",
      [DIMS[a] for a in (4, 2, -1, -2)])

# ---------------------------------------------------------------------------
# Connected k-edge deletions and incidence counts a(U).
# ---------------------------------------------------------------------------


def survives(S):
    removed = set(S)
    adj = [[] for _ in range(10)]
    for ei, (u, v) in enumerate(EDGES):
        if ei not in removed:
            adj[u].append(v)
            adj[v].append(u)
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == 10


COUNTS = {}
LEGAL = {}
N_BY_K = {}
print()
for k in (3, 4, 5):
    counts = [Counter() for _ in range(k + 1)]
    legal = []
    for S in combinations(range(15), k):
        if survives(S):
            legal.append(S)
            for h in range(k + 1):
                counts[h].update(combinations(S, h))
    COUNTS[k] = counts
    LEGAL[k] = legal
    N = counts[0][()]
    N_BY_K[k] = N
    grad_vals = {counts[1][(i,)] for i in range(15)}
    assert grad_vals == {k * N // 15}
    print("deletion k=%d: N=%d gradient=%d" % (k, N, k * N // 15))

# Hessian pair types and exact eigenspace pairing H P_a = -mu_a P_a.
MU_BY_K = {}
KIND_VALS_BY_K = {}
print()
for k in (3, 4, 5):
    counts = COUNTS[k]
    kind_vals = []
    for c in range(3):
        vals = {
            counts[2][tuple(sorted((i, l)))]
            for i in range(15) for l in range(15)
            if i < l and KIND[i][l] == c
        }
        assert len(vals) == 1
        kind_vals.append(next(iter(vals)))
    KIND_VALS_BY_K[k] = tuple(kind_vals)
    H = [[F(0) if i == l else
          F(counts[2][tuple(sorted((i, l)))]) for l in range(15)]
         for i in range(15)]
    mu = {}
    for a in (2, -1, -2):
        HP = matmul(H, PROJ[a])
        lam = sum(HP[i][i] for i in range(15)) / DIMS[a]
        assert HP == [[lam * PROJ[a][i][j] for j in range(15)]
                      for i in range(15)]
        assert lam.denominator == 1
        mu[a] = -int(lam)
    MU_BY_K[k] = mu
    mean = F(sum(mu[a] * DIMS[a] for a in (2, -1, -2)), 14)
    assert mean == F(k * (k - 1) * N_BY_K[k], 210)
    print("Hessian k=%d: pair kinds %s; mu(a=2,-1,-2)=%s; mean=%s"
          % (k, kind_vals, [mu[2], mu[-1], mu[-2]], mean))

# ---------------------------------------------------------------------------
# Projected Gram matrices B_{k,j}: two independent exact constructions.
# ---------------------------------------------------------------------------
MODES = (2, -1, -2)


def gram_subset(counts, k, j):
    """Inclusion-exclusion expansion of T_j (P^{tensor(j-1)}) T_j^T."""
    Braw = [[0] * 15 for _ in range(15)]
    for s in range(j):
        ratio = factorial(k - 1 - s) // factorial(k - j)
        assert factorial(k - 1 - s) % factorial(k - j) == 0
        scale = (comb(j - 1, s) * ((-1) ** (j - 1 - s)) * (15 ** s)
                 * factorial(s) * ratio ** 2)
        for small in combinations(range(15), s):
            small_set = set(small)
            z = [(i, counts[s + 1][tuple(sorted(small + (i,)))])
                 for i in range(15) if i not in small_set]
            nz = [(i, val) for i, val in z if val]
            for i, av in nz:
                row = Braw[i]
                for l, bv in nz:
                    row[l] += scale * av * bv
    denom = 15 ** (j - 1)
    return [[F(Braw[i][l], denom) for l in range(15)] for i in range(15)]


def apply_q_axis(arr, m, axis):
    """Apply Q = 15 I - J along one tensor axis, in place."""
    stride = 15 ** (m - 1 - axis)
    block = stride * 15
    n = len(arr)
    for start in range(0, n, block):
        for off in range(stride):
            base = start + off
            total = 0
            for t in range(15):
                total += arr[base + t * stride]
            for t in range(15):
                idx = base + t * stride
                arr[idx] = 15 * arr[idx] - total


def gram_direct(counts, k, j):
    """Literal tensor contraction M (Q^{tensor(j-1)}) M^T / 15^{2(j-1)}."""
    m = j - 1
    size = 15 ** m
    amap = {}
    for key, val in counts[j].items():
        mask = 0
        for x in key:
            mask |= 1 << x
        amap[mask] = val
    bits = [1 << i for i in range(15)]
    rows = []
    for i in range(15):
        arr = [0] * size
        others = [x for x in range(15) if x != i]
        for tup in permutations(others, m):
            idx = 0
            mask = bits[i]
            for x in tup:
                idx = idx * 15 + x
                mask |= bits[x]
            arr[idx] = amap.get(mask, 0)
        for axis in range(m):
            apply_q_axis(arr, m, axis)
        rows.append(arr)
    denom = 15 ** (2 * m)
    B = [[F(0) for _ in range(15)] for _ in range(15)]
    for i in range(15):
        ri = rows[i]
        for l in range(i, 15):
            rl = rows[l]
            dot = 0
            for x, y in zip(ri, rl):
                dot += x * y
            B[i][l] = B[l][i] = F(dot, denom)
    return B


L_TABLE = {}
LAMBDA_TABLE = {}
print()
for k in (4, 5):
    for j in range(3, k + 1):
        counts = COUNTS[k]
        B_sub = gram_subset(counts, k, j)
        B_dir = gram_direct(counts, k, j)
        assert B_dir == B_sub, ("direct tensor mismatch", k, j)
        B = B_sub
        for i in range(15):
            for l in range(15):
                assert B[i][l] == B[l][i]
        diag_vals = {B[i][i] for i in range(15)}
        assert len(diag_vals) == 1
        kind_vals = {}
        for c in range(3):
            vals = {B[i][l] for i in range(15) for l in range(i + 1, 15)
                    if KIND[i][l] == c}
            assert len(vals) == 1
            kind_vals[c] = next(iter(vals))
        lams = []
        for a in MODES:
            BP = matmul(B, PROJ[a])
            lam = sum(BP[i][i] for i in range(15)) / DIMS[a]
            assert BP == [[lam * PROJ[a][i][j] for j in range(15)]
                          for i in range(15)]
            assert lam >= 0
            lams.append(lam)
        Ls = [lam / factorial(j) ** 2 for lam in lams]
        LAMBDA_TABLE[(k, j)] = lams
        L_TABLE[(k, j)] = Ls
        print("Gram k=%d j=%d: direct tensor = subset formula; "
              "B diag=%s kind values=%s" %
              (k, j, str(next(iter(diag_vals))),
               [str(kind_vals[c]) for c in range(3)]))
        print("  lambda(a=2,-1,-2)=%s" % [str(x) for x in lams])
        print("  L=lambda/(j!)^2=%s" % [str(x) for x in Ls])

# ---------------------------------------------------------------------------
# Balanced witnesses W_{k,r}(b) from the public masks and legal deletions.
# ---------------------------------------------------------------------------
W_COEFF = {}
for k in (3, 4, 5):
    counts = COUNTS[k]
    for r in range(15):
        mask = MASKS[r]
        marked = [i for i in range(15) if (mask >> i) & 1]
        n_inter = [0] * (k + 1)
        for S in LEGAL[k]:
            t = sum(1 for e in S if (mask >> e) & 1)
            n_inter[t] += 1
        assert sum(n_inter) == N_BY_K[k]
        c = [
            sum(counts[h][tuple(sorted(U))]
                for U in combinations(marked, h))
            for h in range(k + 1)
        ]
        c_from_n = [
            sum(n_inter[t] * comb(t, h) for t in range(h, k + 1))
            for h in range(k + 1)
        ]
        assert c == c_from_n
        for btest in (2, 3):
            v1 = sum(c[h] * btest ** (k - h) for h in range(k + 1))
            v2 = sum(n_inter[t] * btest ** (k - t) * (btest + 1) ** t
                     for t in range(k + 1))
            assert v1 == v2
        W_COEFF[(k, r)] = c
print()
print("witness expansions: all 15 masks x k=3,4,5 agree from marked "
      "intersection sizes and a(U) subset sums")


def substitute_W_in_t(c, k, r):
    q = F(r, 15)
    return [
        sum(c[h] * comb(k - h, j - h) * (-q) ** (j - h)
            for h in range(j + 1))
        for j in range(k + 1)
    ]


def ceil_sqrt_1e6(s):
    """Return z = (floor(10^6 sqrt(s)) + 1)/10^6, certified above sqrt(s)."""
    assert s >= 0
    scaled = s * 10 ** 12
    q = scaled.numerator // scaled.denominator
    m = isqrt(q) + 1
    z = F(m, 10 ** 6)
    assert z * z > s
    assert (z - F(1, 10 ** 6)) ** 2 <= s
    return z


def tangent_upper(x, z):
    return (z + x / z) / 2


CURV3 = min(MU_BY_K[3].values())
CURV4 = min(MU_BY_K[4].values())
MU5 = [MU_BY_K[5][a] for a in MODES]

# ---------------------------------------------------------------------------
# 75 shifted polynomials in s = b - 2.
# ---------------------------------------------------------------------------
shift_records = []
min_records = {}
min_domain_gap = None
tangent_count = 0
print()
for r in range(15):
    w = F(r * (15 - r), 15) + 2
    t2 = F(2) + F(r, 15)
    gap = t2 * t2 - w
    assert gap > 0
    if min_domain_gap is None or gap < min_domain_gap:
        min_domain_gap = gap

    # Exact tangent parameters, on the same 10^-6 round-up grid.
    z3_k3 = ceil_sqrt_1e6(w ** 3)
    tangent_count += 1
    z_k4 = {}
    for j in (3, 4):
        s = max(L_TABLE[(4, j)]) * w ** j
        z_k4[j] = ceil_sqrt_1e6(s)
        tangent_count += 1
    z_k5 = {}
    for j in (3, 4, 5):
        s_common = L_TABLE[(5, j)][2] * w ** j  # a = -2
        z_k5[j] = ceil_sqrt_1e6(s_common)
        tangent_count += 1

    for k in (3, 4, 5):
        c = W_COEFF[(k, r)]
        modes = [0] if k in (3, 4) else [0, 1, 2]
        for mode in modes:
            coeff = substitute_W_in_t(c, k, r)
            if k == 3:
                coeff[0] -= N_BY_K[3]
                coeff[2] += F(CURV3, 2) * w
                coeff[3] -= tangent_upper(w ** 3, z3_k3)
            elif k == 4:
                coeff[0] -= N_BY_K[4]
                coeff[2] += F(CURV4, 2) * w
                for j in (3, 4):
                    x = max(L_TABLE[(4, j)]) * w ** j
                    coeff[j] -= tangent_upper(x, z_k4[j])
            else:
                coeff[0] -= N_BY_K[5]
                coeff[2] += F(MU5[mode], 2) * w
                for j in (3, 4, 5):
                    x = L_TABLE[(5, j)][mode] * w ** j
                    coeff[j] -= tangent_upper(x, z_k5[j])
            # Shift t = (2 + r/15) + s.
            Acoef = [
                sum(coeff[j] * comb(k - j, u) * t2 ** (k - j - u)
                    for j in range(k - u + 1))
                for u in range(k + 1)
            ]
            assert Acoef[k] == 0 and Acoef[k - 1] == 0
            ok = Acoef[0] > 0 and all(x >= 0 for x in Acoef[1:])
            if not ok:
                print("FAIL shift k=%d r=%d mode=%d coeff=%s shifted=%s"
                      % (k, r, mode, [str(x) for x in coeff],
                         [str(x) for x in Acoef]))
                raise SystemExit(1)
            zeros = sum(1 for x in Acoef[1:] if x == 0)
            shift_records.append((k, r, mode, tuple(Acoef)))
            print("shift ok k=%d r=%d mode=%d A0=%s higher_nonnegative=True "
                  "zeros=%d" % (k, r, mode, str(Acoef[0]), zeros))
            key = (k, mode)
            if key not in min_records or Acoef[0] < min_records[key][0]:
                min_records[key] = (Acoef[0], r)

assert len(shift_records) == 75
count_by_k = Counter(k for (k, r, mode, A) in shift_records)
assert count_by_k == {3: 15, 4: 15, 5: 45}
print()
print("tangent certificates: %d exact round-up parameters, all satisfy "
      "z^2 > s and (z - 10^-6)^2 <= s" % tangent_count)
for key in sorted(min_records):
    val, r = min_records[key]
    print("minimum constant k=%d mode=%d at r=%d exact=%s (~%.6f)"
          % (key[0], key[1], r, str(val), float(val)))
print("minimum t^2 - w at b=2 over r=0..14: %s" % str(min_domain_gap))
print("coverage: k=3:15 k=4:15 k=5:45 total=%d" % len(shift_records))
print("all 75 shifted polynomials: constant > 0 and higher coefficients >= 0")
print("PASS: exact Petersen derivative reconstruction and 75/75 shifted bounds")
