"""Exact spanning-tree comparisons for m = n + 5 >= 30.

This is an independent reconstruction of the finite comparisons for the
unique spanning-tree maximizer among connected simple graphs with m = n + 5
edges.  It reads only large_cores.json and large_anchors.json from the same
directory, uses Python 3.9+ standard library only, and is intended to run
with assertions enabled:

    python3 -B large.py

or from the repository root:

    python3 -B extensions/petersen/classification/large.py

What is recomputed here:
  * all 19 connected simple cubic cores on ten vertices are generated up to
    isomorphism from a discovery-order recursion; exactly 14 have no
    disconnecting edge pair.  The supplied raw core lists are checked against
    these 14 classes, together with their automorphism orders, labelled mass
    9,238,320, and distinct six-deletion survivor counts;
  * the 14 raw cores, Petersen two-subset edge order, gradients of the
    six-deletion polynomial at all 13 refined anchors, all 13 crosscheck
    anchors and all 16 core-5 local anchors; every recorded rounding ceiling,
    Euler identity, and core-5 edge-orbit transfer is checked;
  * the 15 witness polynomials C6(A_r), b^6/b^5 coefficients, b=1 and b=2
    values, t-expansion coefficients J_r, exact tail maxima and A-B
    difference polynomials at r = 5,6,7,9;
  * the complete S5 orbit census of balanced Petersen placements (395 orbits
    for r = 0..14), full polynomial shift decisions at b = 2 (and B shifts at
    b = 1 for r = 6,9);
  * coefficientwise dominance in u = b - 1 of A_r over every balanced
    placement on every non-Petersen core, and over every balanced Petersen
    placement outside the four exceptional B orbits; plus the exact balanced
    core-5 values at m = 35, 36, 37 (minimum margins 6740, 9247, 9546);
  * the global and per-core ceiling comparisons for unbalanced non-Petersen
    rivals at m >= 30, and the 24 core-5 interval bounds at m = 35, 36, 37;
  * the Petersen sphere constants (line-graph/disjoint-pair identity, zero-
    sum annihilator, adjacency square identity, bracket inequality, t^2 > w,
    min(76w - J_r) = 212/5), and the three-way Gram/Laplacian/deletion
    binding at b = 2 for all 15 A_r.

Remaining imported steps (not proved mechanically here):
  1. weighted reduction, padding, last-zero equality and assembly from an
     arbitrary connected simple graph with m = n + 5 to a nonnegative
     integer vector on one of the 14 simple cubic cores;
  2. root concavity of F_6^(1/6) on the positive orthant, its tangent bound
     F_6(y) <= (g.y)^6 / (6^6 F_6(q)^5), and continuity/branch maximization;
  3. the cycle-space determinant identity F_6(Petersen,y) =
     2000 det(V diag(y) V^T) and its Cauchy-Binet/Jacobi/Kirchhoff proof;
  4. the log-determinant, exponential and spectral inequalities of the
     Petersen sphere bound, using the finite constants checked below;
  5. the standard spectral theorem and Kirchhoff/weighted matrix-tree
     theorem used to read the Gram and Laplacian minors as tree counts;
  6. the assembly argument that strict inequality along every branch gives
     uniqueness up to isomorphism.

Scope: C6, the spanning-tree count, for m >= 30 only.  No all-probability
reliability classification, m < 30 comparison, or priority claim is made.
"""

if not __debug__:
    raise SystemExit("Run with assertions enabled (do not use -O).")

import hashlib
import json
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial
from pathlib import Path
from time import process_time

START = process_time()
HERE = Path(__file__).resolve().parent

A_MASKS = (0, 1, 9, 73, 649, 5393, 683, 747, 1771, 6043, 15261, 7647,
           4095, 8191, 16383)
B_MASKS = {5: 651, 6: 603, 7: 731, 9: 1759}
EXPECTED_AUT = {0: 120, 2: 12, 3: 6, 4: 2, 5: 8, 6: 4, 7: 6, 8: 2, 9: 4,
                11: 8, 12: 48, 15: 4, 16: 20, 17: 20}
EXPECTED_C6 = {0: 2000, 2: 1600, 3: 1445, 4: 1717, 5: 1920, 6: 1881,
               7: 1682, 8: 1488, 9: 1599, 11: 1573, 12: 1728, 15: 1463,
               16: 1815, 17: 1805}
KNOWN_B1 = {5: 10125, 6: 13623, 7: 18095, 9: 31125}
KNOWN_B2 = [128000, 153600, 184320, 221184, 263120, 312500, 369645,
            435891, 512771, 600655, 703125, 816480, 949104, 1095120,
            1263600]
DELTA6 = {5: (0, -9, -34, -20, 20), 6: (1, 2, -13, -36, -20),
          7: (-1, -8, -16, 4, 20), 9: (2, 0, -25, -44, -20)}
J_TABLE = [Fraction(0), Fraction(400, 3), Fraction(640, 3), Fraction(240),
           Fraction(940, 3), Fraction(1000, 3), Fraction(380),
           Fraction(1180, 3), Fraction(1180, 3), Fraction(380),
           Fraction(1000, 3), Fraction(940, 3), Fraction(240),
           Fraction(640, 3), Fraction(400, 3)]
TAIL_MAXIMA = [Fraction(1000, 27), Fraction(877, 45),
               Fraction(250, 81), Fraction(23903, 91125)]
EXPECTED_DETS = [1, 24, 576, 13824, 328900, 7812500, 184822500,
                 4358910000, 102554200000, 2402620000000,
                 56250000000000, 1306368000000000, 30371328000000000,
                 700876800000000000, 16174080000000000000]
EXPECTED_ORBITS = [1, 1, 3, 9, 19, 37, 58, 70, 70, 58, 37, 19, 9, 3, 1]
EXPECTED_MARGINS = {
    (35, 0, "low"): 7282, (35, 0, "high"): 9102,
    (35, 1, "low"): 5820, (35, 1, "high"): 10360,
    (35, 5, "low"): 9048, (35, 5, "high"): 7579,
    (35, 13, "low"): 2632, (35, 13, "high"): 14559,
    (36, 0, "low"): 8597, (36, 0, "high"): 9111,
    (36, 1, "low"): 6823, (36, 1, "high"): 10522,
    (36, 5, "low"): 10732, (36, 5, "high"): 7414,
    (36, 13, "low"): 2938, (36, 13, "high"): 15277,
    (37, 0, "low"): 10749, (37, 0, "high"): 9522,
    (37, 1, "low"): 8612, (37, 1, "high"): 11097,
    (37, 5, "low"): 13316, (37, 5, "high"): 7641,
    (37, 13, "low"): 3909, (37, 13, "high"): 16459,
}
EXPECTED_BALANCED_35_37 = {
    5: (3003, 286720, 305760, 2, 312500, 6740, 6740),
    6: (5005, 336896, 361053, 8, 370300, 9247, 8592),
    7: (6435, 394240, 426345, 4, 435891, 9546, 9546),
}

SIZE = 1 << 15
POP = [bin(x).count("1") for x in range(SIZE)]
CANDIDATE_SIX = [sum(1 << i for i in c)
                 for c in combinations(range(15), 6)]
DIGIT_BITS = 24
DIGIT_MASK = (1 << DIGIT_BITS) - 1
EXPECTED_CORES_SHA256 = (
    "74da096e38e4fe0321796748dffef813cb7784ceef4bedf2e023bc4aa5449066"
)
EXPECTED_ANCHORS_SHA256 = (
    "20ba138c2e5b08b8cb9150e48a1793fb23490b60cbaaf680d43b77b93a84c6c9"
)


def petersen_edges():
    pairs = list(combinations(range(5), 2))
    return tuple((u, v) for u, v in combinations(range(10), 2)
                 if set(pairs[u]).isdisjoint(pairs[v]))


def graph_degrees(edges):
    deg = [0] * 10
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def connected_after_ban(edges, banned_mask):
    adj = [[] for _ in range(10)]
    for i, (u, v) in enumerate(edges):
        if not (banned_mask >> i) & 1:
            adj[u].append(v)
            adj[v].append(u)
    seen = 1
    stack = [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            b = 1 << v
            if not seen & b:
                seen |= b
                stack.append(v)
    return seen == (1 << 10) - 1


def cotree_masks_of_core(edges):
    adj = [[] for _ in range(10)]
    for i, (u, v) in enumerate(edges):
        bit = 1 << i
        adj[u].append((v, bit))
        adj[v].append((u, bit))
    result = []
    for banned in CANDIDATE_SIX:
        seen = 1
        stack = [0]
        while stack:
            u = stack.pop()
            for v, bit in adj[u]:
                if banned & bit:
                    continue
                vb = 1 << v
                if not seen & vb:
                    seen |= vb
                    stack.append(v)
        if seen == (1 << 10) - 1:
            result.append(banned)
    return result


def mask_terms(masks):
    out = []
    for m in masks:
        t = []
        mm = m
        while mm:
            bit = mm & -mm
            t.append(bit.bit_length() - 1)
            mm ^= bit
        out.append(tuple(t))
    return out


def gradient_F6(terms, q):
    assert len(q) == 15 and min(q) > 0
    f = 0
    g = [0] * 15
    for t in terms:
        left = [1]
        for i in t:
            left.append(left[-1] * q[i])
        f += left[-1]
        right = 1
        for pos in range(5, -1, -1):
            e = t[pos]
            g[e] += left[pos] * right
            right *= q[e]
    assert f > 0
    assert sum(q[i] * g[i] for i in range(15)) == 6 * f
    return f, g


def ceiling_millionths(f, g):
    num = (15 * max(g)) ** 6
    den = 6 ** 6 * f ** 5
    return (10 ** 6 * num + den - 1) // den


def petersen_pair_type(petersen, eset, i, j):
    u, v = petersen[i]
    x, y = petersen[j]
    if len({u, v, x, y}) < 4:
        return 0
    for a in (u, v):
        for b in (x, y):
            if (min(a, b), max(a, b)) in eset:
                return 1
    return 2


def eval_poly(coeff, x):
    total = 0
    for c in reversed(coeff):
        total = total * x + c
    return total


def shift_poly(poly, base):
    """Ascending coefficients of P(base + u) from P(b) ascending."""
    n = len(poly)
    out = [0] * n
    for k, c in enumerate(poly):
        for j in range(k + 1):
            out[j] += c * comb(k, j) * base ** (k - j)
    return out


def poly_u_coeffs(poly_b):
    return tuple(shift_poly(list(poly_b), 1))


def witness_poly(cotree_masks, mask):
    hist = [0] * 7
    for tm in cotree_masks:
        hist[POP[tm & mask]] += 1
    coeff = [0] * 7
    for j, count in enumerate(hist):
        for s in range(j + 1):
            coeff[6 - j + s] += count * comb(j, s)
    return coeff


# --- independent generation of all connected simple cubic graphs on 10 vertices
def discovery_cubics():
    deg = [0] * 10
    found = []

    def rec(u, known, edges):
        if u == 10:
            if known == 10:
                found.append(tuple(edges))
            return
        if u >= known:
            return
        need = 3 - deg[u]
        if need < 0:
            return
        avail = [v for v in range(u + 1, known) if deg[v] < 3]
        if len(avail) + (10 - known) < need:
            return
        low = max(0, need - (10 - known))
        for n_old in range(low, min(need, len(avail)) + 1):
            n_new = need - n_old
            end = known + n_new
            if end > 10:
                continue
            new_vertices = tuple(range(known, end))
            for old in combinations(avail, n_old):
                chosen = old + new_vertices
                for v in chosen:
                    deg[v] += 1
                rec(u + 1, end, edges + [(u, v) for v in chosen])
                for v in chosen:
                    deg[v] -= 1

    rec(0, 1, [])
    return found


def adjacency_sets(edges):
    nbr = [set() for _ in range(10)]
    for u, v in edges:
        nbr[u].add(v)
        nbr[v].add(u)
    assert len(edges) == 15 and all(len(s) == 3 for s in nbr)
    return nbr


def isomorphic(nbr_a, nbr_b):
    ba = [sum(1 << v for v in s) for s in nbr_a]
    bb = [sum(1 << v for v in s) for s in nbr_b]
    mapping = [-1] * 10

    def rec(u, used):
        if u == 10:
            return True
        for v in range(10):
            if (used >> v) & 1:
                continue
            ok = True
            for w in range(u):
                if (((ba[u] >> w) & 1) !=
                        ((bb[v] >> mapping[w]) & 1)):
                    ok = False
                    break
            if ok:
                mapping[u] = v
                if rec(u + 1, used | (1 << v)):
                    return True
                mapping[u] = -1
        return False

    return rec(0, 0)


def automorphisms_vertices(edges):
    nbr_bits = [0] * 10
    for u, v in edges:
        nbr_bits[u] |= 1 << v
        nbr_bits[v] |= 1 << u
    eset = {tuple(sorted(e)) for e in edges}
    results = []
    images = [-1] * 10

    def rec(u, used):
        if u == 10:
            perm = tuple(images)
            mapped = {tuple(sorted((perm[a], perm[b]))) for a, b in edges}
            assert mapped == eset
            results.append(perm)
            return
        for v in range(10):
            if (used >> v) & 1:
                continue
            ok = True
            for w in range(u):
                if (((nbr_bits[u] >> w) & 1) !=
                        ((nbr_bits[v] >> images[w]) & 1)):
                    ok = False
                    break
            if ok:
                images[u] = v
                rec(u + 1, used | (1 << v))
                images[u] = -1

    rec(0, 0)
    return results


def labelled_cubic_count(degrees, memo):
    if not degrees or degrees[-1] == 0:
        return 1
    if degrees in memo:
        return memo[degrees]
    total = 0
    for nbrs in combinations(range(len(degrees) - 1), degrees[-1]):
        rest = list(degrees[:-1])
        for i in nbrs:
            rest[i] -= 1
        if min(rest, default=0) >= 0:
            total += labelled_cubic_count(tuple(sorted(rest)), memo)
    memo[degrees] = total
    return total


def bareiss_det(matrix):
    n = len(matrix)
    if n == 0:
        return 1
    a = [row[:] for row in matrix]
    sign = 1
    prev = 1
    for i in range(n - 1):
        if a[i][i] == 0:
            swap = None
            for j in range(i + 1, n):
                if a[j][i] != 0:
                    swap = j
                    break
            assert swap is not None
            a[i], a[swap] = a[swap], a[i]
            sign = -sign
        pivot = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                num = pivot * a[j][k] - a[j][i] * a[i][k]
                assert num % prev == 0
                a[j][k] = num // prev
        prev = pivot
    return sign * a[n - 1][n - 1]


def superset_counts(cotree_masks):
    arr = [0] * SIZE
    for d in cotree_masks:
        arr[d] += 1
    for i in range(15):
        bit = 1 << i
        block = bit << 1
        for start in range(0, SIZE, block):
            for s in range(start, start + bit):
                arr[s] += arr[s + bit]
    return arr


def balanced_packed_u(cotree_masks):
    """For every mask L, pack coefficients in u=b-1 of C6(L,b) base 2^24."""
    ecount = superset_counts(cotree_masks)
    packed = [0] * SIZE
    for s in range(SIZE):
        e = ecount[s]
        if not e:
            continue
        k = 6 - POP[s]
        if k < 0:
            assert e == 0
            continue
        val = 0
        for j in range(k + 1):
            val += (e * comb(k, j)) << (DIGIT_BITS * j)
        packed[s] = val
    for i in range(15):
        bit = 1 << i
        block = bit << 1
        for start in range(0, SIZE, block):
            for s in range(start, start + bit):
                packed[s + bit] += packed[s]
    return packed


def unpack_u(val):
    return tuple((val >> (DIGIT_BITS * j)) & DIGIT_MASK for j in range(7))


def permute_mask(mask, eperm):
    out = 0
    mm = mask
    while mm:
        bit = mm & -mm
        i = bit.bit_length() - 1
        out |= 1 << eperm[i]
        mm ^= bit
    return out


def induced_edge_perm(sigma, pairs5, pair_index, petersen, edge_index):
    vmap = [pair_index[tuple(sorted((sigma[a], sigma[b])))]
            for a, b in pairs5]
    return tuple(edge_index[tuple(sorted((vmap[u], vmap[v])))]
                 for u, v in petersen)


def branch_floor(f, g, m, i, lo, hi):
    other = max(g[j] for j in range(15) if j != i)
    s = max(g[i] * lo + other * (m - lo),
            g[i] * hi + other * (m - hi))
    assert s > 0
    return s ** 6 // (6 ** 6 * f ** 5)


def main():
    raw_cores_bytes = (HERE / "large_cores.json").read_bytes()
    raw_anchors_bytes = (HERE / "large_anchors.json").read_bytes()
    cores_sha = hashlib.sha256(raw_cores_bytes).hexdigest()
    anchors_sha = hashlib.sha256(raw_anchors_bytes).hexdigest()
    assert cores_sha == EXPECTED_CORES_SHA256
    assert anchors_sha == EXPECTED_ANCHORS_SHA256
    print("data sha256 cores", cores_sha)
    print("data sha256 anchors", anchors_sha)
    cores_doc = json.loads(raw_cores_bytes.decode())
    anchors_doc = json.loads(raw_anchors_bytes.decode())

    # --- cores: parse, validate, generate the census independently
    raw_cores = {}
    for item in cores_doc["cores"]:
        cid = item["id"]
        edges = tuple((int(a), int(b)) for a, b in item["edges"])
        assert cid not in raw_cores
        assert len(edges) == 15 and len(set(edges)) == 15
        assert all(0 <= a < b < 10 for a, b in edges)
        assert all(d == 3 for d in graph_degrees(edges))
        raw_cores[cid] = edges
    assert set(raw_cores) == set(EXPECTED_AUT)
    petersen = petersen_edges()
    assert raw_cores[0] == petersen

    generated = discovery_cubics()
    assert len(generated) == 639
    classes = []
    for edges in generated:
        nbr = adjacency_sets(edges)
        if not any(isomorphic(nbr, other) for _, other in classes):
            classes.append((edges, nbr))
    assert len(classes) == 19
    petersen_cls = [i for i, (_, nb) in enumerate(classes)
                    if isomorphic(nb, adjacency_sets(petersen))]
    assert len(petersen_cls) == 1
    eligible = []
    for edges, nbr in classes:
        if all(connected_after_ban(edges,
                                   sum(1 << i for i in combo))
               for combo in combinations(range(15), 2)):
            eligible.append((edges, nbr))
    assert len(eligible) == 14
    class_hit = [0] * len(eligible)
    for cid, edges in raw_cores.items():
        nbr = adjacency_sets(edges)
        hits = [i for i, (_, en) in enumerate(eligible)
                if isomorphic(nbr, en)]
        assert len(hits) == 1, ("raw core class mismatch", cid, hits)
        class_hit[hits[0]] += 1
    assert class_hit == [1] * 14
    print("core census: 639 discovery orders, 19 classes, 14 eligible; raw 14 matched")

    mass_recurrence = labelled_cubic_count((3,) * 10, {})
    assert mass_recurrence == 11180820
    aut_counts = {}
    cotree_masks = {}
    terms = {}
    mass_aut = 0
    for cid in sorted(raw_cores):
        edges = raw_cores[cid]
        assert all(connected_after_ban(edges, sum(1 << i for i in combo))
                   for combo in combinations(range(15), 2))
        autos = automorphisms_vertices(edges)
        aut_counts[cid] = len(autos)
        assert len(autos) == EXPECTED_AUT[cid]
        assert factorial(10) % len(autos) == 0
        mass_aut += factorial(10) // len(autos)
        masks = cotree_masks_of_core(edges)
        assert len(masks) == EXPECTED_C6[cid]
        cotree_masks[cid] = masks
        terms[cid] = mask_terms(masks)
    assert mass_aut == 9238320
    assert len(set(EXPECTED_C6.values())) == 14
    print("cores: distinct C6 counts, automorphism mass", mass_aut,
          "= labelled cubic total", mass_recurrence, "- others")

    # --- raw anchors, gradients, ceilings
    refined = {}
    for rec in anchors_doc["refined"]:
        h = int(rec["core"])
        q = tuple(int(x) for x in rec["anchor"])
        assert h in raw_cores and h != 0 and len(q) == 15 and min(q) > 0
        assert h not in refined
        refined[h] = (int(rec["ceiling_millionths"]), q)
    assert sorted(refined) == [c for c in sorted(raw_cores) if c != 0]
    refined_fg = {}
    refined_ceil = {}
    for h in sorted(refined):
        recorded, q = refined[h]
        f, g = gradient_F6(terms[h], q)
        got = ceiling_millionths(f, g)
        assert got == recorded, ("refined ceiling mismatch", h, got, recorded)
        refined_fg[h] = (f, g)
        refined_ceil[h] = got
    u6 = max(refined_ceil.values())
    assert u6 == 1937078886
    assert [h for h, v in refined_ceil.items() if v == u6] == [5]
    assert all(v <= 1903000000 for h, v in refined_ceil.items() if h != 5)
    print("refined ceilings millionths", refined_ceil, "common", u6)

    cross = {}
    for rec in anchors_doc["crosscheck"]:
        h = int(rec["core"])
        q = tuple(int(x) for x in rec["anchor"])
        assert h in raw_cores and h != 0 and len(q) == 15 and min(q) > 0
        assert h not in cross
        cross[h] = (int(rec["sets"]), int(rec["ceiling_millionths"]), q)
    assert sorted(cross) == [c for c in sorted(raw_cores) if c != 0]
    cross_ceil = {}
    for h in sorted(cross):
        nsets, recorded, q = cross[h]
        assert len(cotree_masks[h]) == nsets
        f, g = gradient_F6(terms[h], q)
        got = ceiling_millionths(f, g)
        assert got == recorded, ("crosscheck ceiling mismatch", h, got, recorded)
        cross_ceil[h] = got
    assert max(cross_ceil.values()) == 1989895481
    assert [h for h, v in cross_ceil.items() if v == 1989895481] == [17]
    print("crosscheck ceilings re-bound the same 13 cores; worst", max(cross_ceil.values()))

    local_recs = {}
    for rec in anchors_doc["core5_local"]:
        j = int(rec["edge"])
        tag = int(rec["tag"])
        q = tuple(int(x) for x in rec["anchor"])
        assert len(q) == 15 and min(q) > 0
        assert q[j] == tag * 10 ** 7
        local_recs.setdefault(j, []).append((tag, q))
    assert sorted(local_recs) == [0, 1, 5, 13]
    assert all(len(v) == 4 for v in local_recs.values())
    extra_planes = {}
    for j, rows in local_recs.items():
        planes = []
        for tag, q in rows:
            f, g = gradient_F6(terms[5], q)
            planes.append((tag, f, g))
        extra_planes[j] = planes
    print("local core-5 anchor gradients:", len(local_recs) * 4, "Euler-checked")

    # --- Petersen witness polynomials, Hessian pairs, t-expansions
    eset_p = {tuple(sorted(e)) for e in petersen}
    hvals = (240, 300, 320)
    tree_masks = cotree_masks[0]
    assert len(tree_masks) == 2000
    for i, j in combinations(range(15), 2):
        both = (1 << i) | (1 << j)
        count = sum(1 for tm in tree_masks if tm & both == both)
        pt = petersen_pair_type(petersen, eset_p, i, j)
        assert count == hvals[pt], ("Hessian pair mismatch", i, j, count, pt)
    print("Petersen Hessian pair counts 240/300/320 verified for all 105 pairs")

    witness = {}
    tcoeff = {}
    for r, mask in enumerate(A_MASKS[:15]):
        assert POP[mask] == r
        coeff = witness_poly(tree_masks, mask)
        witness[r] = coeff
        assert coeff[6] == 2000 and coeff[5] == 800 * r
        assert eval_poly(coeff, 2) == KNOWN_B2[r]
        # direct product sum at b=2
        lengths = [2 + ((mask >> i) & 1) for i in range(15)]
        direct = 0
        for t in terms[0]:
            p = 1
            for i in t:
                p *= lengths[i]
            direct += p
        assert direct == KNOWN_B2[r]
        if r in KNOWN_B1:
            assert eval_poly(coeff, 1) == KNOWN_B1[r]
        asc = [Fraction(0)] * 7
        for k, c in enumerate(coeff):
            for j in range(k + 1):
                asc[j] += c * comb(k, j) * Fraction(-r, 15) ** (k - j)
        assert asc[6] == 2000 and asc[5] == 0
        assert asc[4] == -J_TABLE[r]
        tcoeff[r] = asc
        longset = [i for i in range(15) if (mask >> i) & 1]
        ll = [0, 0, 0]
        for i, j in combinations(longset, 2):
            ll[petersen_pair_type(petersen, eset_p, i, j)] += 1
        qloss = -asc[4]
        assert qloss == Fraction(400, 3) * r * r - 240 * ll[0] - 300 * ll[1] - 320 * ll[2]
        print("witness r=%d C6(b)=%s J=%s" % (r, coeff, qloss))

    tail_seen = [max(abs(tcoeff[r][power]) for r in range(15))
                 for power in (3, 2, 1, 0)]
    assert tail_seen == TAIL_MAXIMA
    assert all(x <= b for x, b in zip(TAIL_MAXIMA, (38, 20, 4, 1)))
    tail2 = Fraction(38, 2) + Fraction(20, 4) + Fraction(4, 8) + Fraction(1, 16)
    assert tail2 == Fraction(393, 16) < 25
    print("witness t-coefficient exact maxima", tail_seen, "tail(t=2)", tail2)

    for r in (5, 6, 7, 9):
        bmask = B_MASKS[r]
        assert POP[bmask] == r
        wb = witness_poly(tree_masks, bmask)
        diff = [witness[r][k] - wb[k] for k in range(7)]
        while diff and diff[-1] == 0:
            diff.pop()
        assert tuple(diff) == DELTA6[r], ("A-B mismatch", r, tuple(diff))
        if r in (5, 7):
            sh2 = shift_poly(diff + [0] * (7 - len(diff)), 2)
            assert sh2[0] > 0 and min(sh2) >= 0
            assert eval_poly(diff, 1) < 0
        else:
            neg = [-c for c in (diff + [0] * (7 - len(diff)))]
            sh1 = shift_poly(neg, 1)
            assert sh1[0] > 0 and min(sh1) >= 0
    assert eval_poly([witness[6][k] - witness_poly(tree_masks, B_MASKS[6])[k]
                      for k in range(7)], 2) == -655
    print("A-B DELTA6 rows verified; r=5,7 A wins b>=2; r=6,9 B wins b>=1")

    # --- complete balanced Petersen orbit census
    pairs5 = list(combinations(range(5), 2))
    pair_index = {p: i for i, p in enumerate(pairs5)}
    edge_index = {e: i for i, e in enumerate(petersen)}
    gens = ((1, 0, 2, 3, 4), (1, 2, 3, 4, 0))

    group = {tuple(range(5))}
    frontier = [tuple(range(5))]
    while frontier:
        nxt = []
        for p in frontier:
            for g in gens:
                q = tuple(g[p[i]] for i in range(5))
                if q not in group:
                    group.add(q)
                    nxt.append(q)
        frontier = nxt
    assert len(group) == 120

    ep1 = induced_edge_perm(gens[0], pairs5, pair_index, petersen, edge_index)
    ep2 = induced_edge_perm(gens[1], pairs5, pair_index, petersen, edge_index)
    bit_maps = [[1 << ep[i] for i in range(15)] for ep in (ep1, ep2)]

    def apply_bits(mask, bmap):
        out = 0
        mm = mask
        while mm:
            bit = mm & -mm
            out |= bmap[bit.bit_length() - 1]
            mm ^= bit
        return out

    rep_of = [-1] * SIZE
    reps_by_r = [[] for _ in range(16)]
    orbit_total = 0
    for start in range(SIZE):
        if rep_of[start] != -1:
            continue
        orb = [start]
        rep_of[start] = -2
        stack = [start]
        while stack:
            x = stack.pop()
            for bmap in bit_maps:
                y = apply_bits(x, bmap)
                if rep_of[y] == -1:
                    rep_of[y] = -2
                    orb.append(y)
                    stack.append(y)
        rep = min(orb)
        for x in orb:
            rep_of[x] = rep
        r = POP[rep]
        assert all(POP[x] == r for x in orb)
        reps_by_r[r].append(rep)
        orbit_total += 1
    assert orbit_total == 396
    assert [len(reps_by_r[r]) for r in range(15)] == EXPECTED_ORBITS
    assert reps_by_r[15] == [SIZE - 1]
    print("S5 group order 120; balanced Petersen orbits per r", [len(reps_by_r[r]) for r in range(15)])

    for r in range(15):
        reps = sorted(reps_by_r[r])
        a_rep = rep_of[A_MASKS[r]]
        b_rep = rep_of[B_MASKS[r]] if r in B_MASKS else None
        assert a_rep in reps
        zero_count = 0
        for rep in reps:
            coeff = witness_poly(tree_masks, rep)
            longset = [i for i in range(15) if (rep >> i) & 1]
            score4 = 0
            for i, j in combinations(longset, 2):
                score4 += hvals[petersen_pair_type(petersen, eset_p, i, j)]
            assert coeff[4] == score4
            diff = [witness[r][k] - coeff[k] for k in range(7)]
            if rep == a_rep:
                assert all(c == 0 for c in diff)
                zero_count += 1
            elif b_rep is not None and rep == b_rep and r in (6, 9):
                sh1 = shift_poly([-c for c in diff], 1)
                assert sh1[0] > 0 and min(sh1) >= 0
            else:
                sh2 = shift_poly(diff, 2)
                assert sh2[0] > 0 and min(sh2) >= 0
        assert zero_count == 1
    print("PASS balanced Petersen orbit shifts: 395 orbits, r=6,9 B exception")

    # --- balanced dominance on all cores via packed zeta transform in u=b-1
    a_u = {r: poly_u_coeffs(witness[r]) for r in range(15)}
    packed_p = balanced_packed_u(cotree_masks[0])
    for r in range(15):
        assert unpack_u(packed_p[A_MASKS[r]]) == a_u[r]
    b_orbit_reps = {r: rep_of[B_MASKS[r]] for r in B_MASKS}
    a_orbit_reps = {r: rep_of[A_MASKS[r]] for r in range(15)}
    total_balanced = 0
    for cid in sorted(raw_cores):
        packed = packed_p if cid == 0 else balanced_packed_u(cotree_masks[cid])
        stats = {r: [None, None, 0, [], 0] for r in (5, 6, 7)} if cid == 5 else None
        for mask in range(SIZE - 1):
            r = POP[mask]
            digits = unpack_u(packed[mask])
            if cid == 0:
                if r in b_orbit_reps and rep_of[mask] == b_orbit_reps[r]:
                    continue
                diff = [a_u[r][j] - digits[j] for j in range(7)]
                assert all(x >= 0 for x in diff), ("Petersen dominance", r, mask, diff)
                if rep_of[mask] != a_orbit_reps[r]:
                    assert any(x > 0 for x in diff), ("Petersen tie", r, mask)
            else:
                diff = [a_u[r][j] - digits[j] for j in range(7)]
                assert all(x >= 0 for x in diff), ("core dominance", cid, r, mask, diff)
                assert diff[6] == 2000 - EXPECTED_C6[cid] > 0
            if stats is not None and r in stats:
                value = sum(digits)  # b=2 means u=1
                st = stats[r]
                if st[0] is None or value < st[0]:
                    st[0] = value
                if st[1] is None or value > st[1]:
                    st[1] = value
                    st[3] = [mask]
                elif value == st[1]:
                    st[3].append(mask)
                st[2] += 1
                total_balanced += 1
        if stats is not None:
            opt_b6 = eval_poly(witness_poly(tree_masks, B_MASKS[6]), 2)
            assert opt_b6 == 370300
            for r in (5, 6, 7):
                vmin, vmax, cnt, max_masks = stats[r][0], stats[r][1], stats[r][2], stats[r][3]
                assert cnt == comb(15, r)
                opt = opt_b6 if r == 6 else KNOWN_B2[r]
                margin = opt - vmax
                margin_a = KNOWN_B2[r] - vmax
                exp = EXPECTED_BALANCED_35_37[r]
                assert (cnt, vmin, vmax, len(max_masks), opt, margin, margin_a) == exp, (
                    "balanced core-5 exception mismatch", r,
                    (cnt, vmin, vmax, len(max_masks), opt, margin, margin_a), exp)
                print("balanced core 5 m=%d r=%d: masks=%d min=%d max=%d maximizers=%d "
                      "optimal=%d margin=%d margin_vs_A=%d"
                      % (30 + r, r, cnt, vmin, vmax, len(max_masks), opt, margin, margin_a))
    assert total_balanced == 3003 + 5005 + 6435
    print("PASS balanced dominance all cores and core-5 m=35,36,37 exceptions")

    # --- global and per-core comparisons for unbalanced non-Petersen rivals
    amax = max(abs(tcoeff[r][3]) for r in range(15))
    bmax = max(abs(tcoeff[r][2]) for r in range(15))
    cmax = max(abs(tcoeff[r][1]) for r in range(15))
    dmax = max(abs(tcoeff[r][0]) for r in range(15))
    assert (amax, bmax, cmax, dmax) == tuple(TAIL_MAXIMA)
    assert max(J_TABLE) == Fraction(1180, 3)
    assert [r for r in range(15) if J_TABLE[r] == Fraction(1180, 3)] == [7, 8]
    margin6 = Fraction(2000 * 10 ** 6 - u6, 10 ** 6)
    lhs39 = margin6 * Fraction(39, 15) ** 2
    assert lhs39 == Fraction(5316834133, 12500000)
    assert lhs39 > Fraction(1180, 3) + 25
    print("m>=39: (2000-U6)t^2 =", lhs39, "> max J + 25 =", Fraction(1180, 3) + 25)
    for m in (30, 31, 32, 33, 34, 38):
        b, r = divmod(m, 15)
        w = eval_poly(witness[r], b)
        assert w == KNOWN_B2[r]
        scaled = w * 10 ** 6 * 15 ** 6 - u6 * m ** 6
        assert scaled > 0, ("direct comparison failed", m, scaled)
        print("m=%d witness=%d scaled margin=%d" % (m, w, scaled))
    lhs35 = 97 * Fraction(35, 15) ** 2
    assert lhs35 > Fraction(1180, 3) + 25
    print("m=35..37 non-core5: 97*(35/15)^2 =", lhs35, ">", Fraction(1180, 3) + 25)

    # --- core-5 unbalanced branch bounds at m=35,36,37
    edges5 = raw_cores[5]
    auts5 = automorphisms_vertices(edges5)
    assert len(auts5) == 8
    eidx5 = {tuple(sorted(e)): i for i, e in enumerate(edges5)}

    def edge_image(perm, i):
        u, v = edges5[i]
        return eidx5[tuple(sorted((perm[u], perm[v])))]

    orbits5 = {i: sorted({edge_image(p, i) for p in auts5}) for i in range(15)}
    reps5 = sorted({min(v) for v in orbits5.values()})
    assert reps5 == [0, 1, 5, 13]
    assert sorted({x for v in orbits5.values() for x in v}) == list(range(15))
    for i in range(15):
        rep = min(orbits5[i])
        assert any(edge_image(p, i) == rep for p in auts5)
    print("core-5 edge orbits", {rep: orbits5[rep] for rep in reps5})

    _, q_ref5 = refined[5]
    f_ref5, g_ref5 = refined_fg[5]
    assert sorted(extra_planes) == reps5
    n_exc = 0
    worst_global = 10 ** 30
    computed_margins = {}
    for m in (35, 36, 37):
        b, r = divmod(m, 15)
        assert b == 2 and r in (5, 6, 7)
        w = eval_poly(witness[r], b)
        assert w == KNOWN_B2[r]
        for rep in reps5:
            for branch, (lo, hi) in (("low", (0, b - 1)),
                                     ("high", (b + 2, m))):
                worst_u = -1
                worst_desc = ""
                for i in orbits5[rep]:
                    cands = [(branch_floor(f_ref5, g_ref5, m, i, lo, hi),
                              "global edge%d" % i)]
                    for tag, fx, gx in extra_planes[rep]:
                        cands.append((branch_floor(fx, gx, m, rep, lo, hi),
                                      "local rep%d tag%d" % (rep, tag)))
                    u_i = min(cands)
                    if u_i[0] > worst_u:
                        worst_u, worst_desc = u_i[0], u_i[1] + " branched edge%d" % i
                    gm = w - branch_floor(f_ref5, g_ref5, m, i, lo, hi)
                    worst_global = min(worst_global, gm)
                margin = w - worst_u
                assert margin > 0, ("branch bound failed", m, rep, branch,
                                    w, worst_u, margin, worst_desc)
                computed_margins[(m, rep, branch)] = margin
                n_exc += 1
                print("exception m=%d r=%d rep=%d %s=[%d,%d] W=%d U=%d margin=%d via %s"
                      % (m, r, rep, branch, lo, hi, w, worst_u, margin, worst_desc))
    assert n_exc == 24
    assert computed_margins == EXPECTED_MARGINS
    print("PASS 24 core-5 interval bounds; worst global-only margin", worst_global)

    # --- sphere constants and Petersen unbalanced reductions
    ladj = [[0] * 15 for _ in range(15)]
    dadj = [[0] * 15 for _ in range(15)]
    for i, j in combinations(range(15), 2):
        pt = petersen_pair_type(petersen, eset_p, i, j)
        if pt == 0:
            ladj[i][j] = ladj[j][i] = 1
        elif pt == 2:
            dadj[i][j] = dadj[j][i] = 1

    def matmul(a, b):
        n = len(a)
        return [[sum(a[i][k] * b[k][j] for k in range(n))
                 for j in range(n)] for i in range(n)]

    l2 = matmul(ladj, ladj)
    for i in range(15):
        for j in range(15):
            rhs = 1 + (3 if i == j else 0) - l2[i][j]
            assert dadj[i][j] == rhs, ("D identity", i, j)
    ident15 = [[1 if i == j else 0 for j in range(15)] for i in range(15)]

    def shift_mat(mat, c):
        return [[mat[i][j] + c * ident15[i][j] for j in range(15)]
                for i in range(15)]

    def matvec(mat, vec):
        return [sum(mat[i][j] * vec[j] for j in range(15)) for i in range(15)]

    poly_l = matmul(matmul(shift_mat(ladj, -2), shift_mat(ladj, 1)),
                    shift_mat(ladj, 2))
    for k in range(1, 15):
        vec = [0] * 15
        vec[0] = 1
        vec[k] = -1
        assert matvec(poly_l, vec) == [0] * 15
    badj = [[0] * 10 for _ in range(10)]
    for u, v in petersen:
        badj[u][v] = badj[v][u] = 1
    b2 = matmul(badj, badj)
    for i in range(10):
        for j in range(10):
            expect = (2 if i == j else 0) - badj[i][j] + 1
            assert b2[i][j] == expect
    proj = [Fraction(12 + 3 * a + a * a, 100) for a in (2, -1, -2)]
    assert proj == [Fraction(11, 50), Fraction(1, 10), Fraction(1, 10)]
    assert 200 ** 2 * 10 < 645 ** 2
    assert 400 ** 2 < 129 ** 2 * 10
    assert Fraction(2, 45) < Fraction(43, 200) ** 2
    assert 1 - Fraction(1, 40) - Fraction(43, 200) == Fraction(19, 25)
    gaps = []
    for r in range(15):
        w_r = 2 + Fraction(r * (15 - r), 15)
        t_min = Fraction(30 + r, 15)
        assert t_min * t_min > w_r
        gaps.append(76 * w_r - J_TABLE[r])
    assert min(gaps) == Fraction(212, 5)
    assert [r for r, x in enumerate(gaps) if x == Fraction(212, 5)] == [7, 8]
    assert sorted(set(gaps))[1] == Fraction(228, 5)
    assert [r for r, x in enumerate(gaps) if x == Fraction(228, 5)] == [6, 9]
    assert min(gaps) - 25 == Fraction(87, 5) > 17
    print("PASS sphere constants: D/L identities, B^2, bracket >19/25, min gap 212/5")

    # --- Gram and full subdivision Laplacian agreement at b=2
    def hfun(i, j):
        if i == j:
            return 4
        return 1 if tuple(sorted((i, j))) in eset_p else 0

    def gram_entry(e, f):
        if e == f:
            return 24
        a, b = e
        c, d = f
        return -hfun(a, c) + hfun(a, d) + hfun(b, c) - hfun(b, d)

    def subdivision_tree_count(mask):
        marked = {petersen[i] for i in range(15) if (mask >> i) & 1}
        size = 25 + len(marked)
        lap = [[0] * size for _ in range(size)]
        idx = 10
        for a, b in petersen:
            length = 3 if (a, b) in marked else 2
            path = [a]
            for _ in range(length - 1):
                path.append(idx)
                idx += 1
            path.append(b)
            for u, v in zip(path, path[1:]):
                lap[u][u] += 1
                lap[v][v] += 1
                lap[u][v] -= 1
                lap[v][u] -= 1
        assert idx == size
        return bareiss_det([row[:-1] for row in lap[:-1]])

    for r, mask in enumerate(A_MASKS[:15]):
        marked_edges = [petersen[i] for i in range(15) if (mask >> i) & 1]
        assert len(marked_edges) == r
        gmat = [[gram_entry(e, f) for f in marked_edges] for e in marked_edges]
        gdet = bareiss_det(gmat)
        assert gdet == EXPECTED_DETS[r]
        cnt = subdivision_tree_count(mask)
        assert cnt == KNOWN_B2[r]
        assert cnt * 20 ** r == 128000 * gdet
        print("gram r=%d count=%d det=%d identity OK" % (r, cnt, gdet))
    print("PASS Gram/Laplacian/deletion agreement for all 15 A_r")

    elapsed = process_time() - START
    print("CPU seconds %.3f" % elapsed)
    print("PASS large.py: m>=30 spanning-tree comparisons reconstructed")


if __name__ == "__main__":
    main()
