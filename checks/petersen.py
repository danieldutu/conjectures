#!/usr/bin/env python3
"""Independent labelled verifier for RESEARCH.md section 3.

Petersen graph built as pentagon + spokes + pentagram (not the subset
model).  For every labelled placement L (all 2^15 edge subsets) and every
deletion count k = 0..6 compute, by subset zeta transforms,

    N[k][j](L) = #{valid F: |F| = k, P - F connected, |F cap L| = j}

and the polynomial  C_k(L, b) = sum_j N[k][j] b^(k-j) (b+1)^j.

Then check, for each r = 0..14, whether one labelled placement size r
(...) maximises every C_k simultaneously for all integers b >= 1.

Method per k:
  1. Valid failure sets are populated via edge cuts: F disconnects P iff
     F contains a bond (minimal cut).  Verified against BFS connectivity
     for every F with |F| <= 6.
  2. a_k(F) = 1 iff F is a valid failure set of size k.
     Superset zeta transform E_k(S) = sum_{F superset S} a_k(F) counts
     extensions of every subset S.
  3. Subset zeta transform over the polynomials E_k(S) * x^|S| gives
     M_j(L) = sum_{S subset L, |S| = j} E_k(S)
            = sum_t C(t, j) N_t(L).
     Binomial inversion recovers N_t(L) for all L at once.
  4. Polynomials in b and in y = b - 1 are packed into single integers
     (32 bits per coefficient; bounds asserted below) so the transforms
     and the dominance tests are plain integer additions.

All-b dominance: D(b) = C(rep, b) - C(rival, b).  Nonnegative
coefficients in y = b - 1 are sufficient.  Otherwise the exact root
bound 1 + max_i |a_i / a_d| (a = coefficients in b) reduces the check
to finitely many integers (see dominates_exact).

Standard library only.  Run:  python3 -B checks/petersen.py
"""

import sys
import json
from collections import Counter
from pathlib import Path
import time
from itertools import combinations
from math import comb

N_EDGES = 15
N_VERT = 10
N_MASKS = 1 << N_EDGES
KMAX = 6
MASK32 = (1 << 32) - 1


def log(msg):
    print(msg, flush=True)


# ---------------------------------------------------------------- graph

def build_petersen():
    """Pentagon (outer), spokes, pentagram (inner).

    Vertices 0..4 outer pentagon, 5..9 inner pentagram (vertex 5+i is
    the spoke partner of outer i).  Edges 0..4 outer cycle, 5..9 spokes,
    10..14 inner pentagram edges (i to i+2 mod 5).
    """
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
    for i in range(5):
        edges.append((i, 5 + i))
    for i in range(5):
        edges.append((5 + i, 5 + (i + 2) % 5))
    return edges


EDGES = build_petersen()

POPCNT = [0] * N_MASKS
for _m in range(1, N_MASKS):
    POPCNT[_m] = POPCNT[_m >> 1] + (_m & 1)
POPCNT_BY_R = [[] for _ in range(N_EDGES + 1)]
for _m in range(N_MASKS):
    POPCNT_BY_R[POPCNT[_m]].append(_m)

BINOM = [[comb(n, k) if 0 <= k <= n else 0 for k in range(N_EDGES + 1)]
         for n in range(N_EDGES + 1)]


def adjacency(edges):
    adj = [[] for _ in range(N_VERT)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    return adj


ADJ = adjacency(EDGES)


def bfs_connected(forbidden_mask):
    seen = bytearray(N_VERT)
    seen[0] = 1
    stack = [0]
    count = 1
    while stack:
        u = stack.pop()
        for v, ei in ADJ[u]:
            if not seen[v] and not (forbidden_mask >> ei) & 1:
                seen[v] = 1
                count += 1
                stack.append(v)
    return count == N_VERT


def vertex_bfs_distances(source, skip_edge=-1):
    dist = [-1] * N_VERT
    dist[source] = 0
    queue = [source]
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for v, ei in ADJ[u]:
            if ei != skip_edge and dist[v] < 0:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def check_graph_invariants():
    assert len(EDGES) == 15
    assert len(set(tuple(sorted(e)) for e in EDGES)) == 15
    for v in range(N_VERT):
        assert len(ADJ[v]) == 3, "Petersen is cubic"
    diameter = 0
    for s in range(N_VERT):
        d = vertex_bfs_distances(s)
        assert all(x >= 0 for x in d)
        diameter = max(diameter, max(d))
    assert diameter == 2, "Petersen diameter is 2"
    girth = N_VERT + 1
    for ei, (u, v) in enumerate(EDGES):
        d = vertex_bfs_distances(u, skip_edge=ei)
        assert d[v] > 0
        girth = min(girth, d[v] + 1)
    assert girth == 5, "Petersen girth is 5"


# ------------------------------------------------------------ cuts / bonds

def compute_bonds():
    """Minimal vertex-subset cuts (bonds) as edge bitmasks."""
    cuts = set()
    for xmask in range(1, (1 << N_VERT) - 1):
        cmask = 0
        for ei, (u, v) in enumerate(EDGES):
            if ((xmask >> u) & 1) != ((xmask >> v) & 1):
                cmask |= 1 << ei
        cuts.add(cmask)
    bonds = []
    for cmask in sorted(cuts, key=lambda c: POPCNT[c]):
        if any(b & ~cmask == 0 for b in bonds):
            continue
        bonds.append(cmask)
    return bonds


def compute_valid(bonds):
    """valid_by_k[k] = masks F, |F| = k, with no bond contained in F."""
    valid_by_k = [[] for _ in range(KMAX + 1)]
    is_valid = bytearray(N_MASKS)
    for fmask in range(N_MASKS):
        k = POPCNT[fmask]
        if k > KMAX:
            continue
        disconnected = False
        for b in bonds:
            if POPCNT[b] <= k and b & ~fmask == 0:
                disconnected = True
                break
        if not disconnected:
            valid_by_k[k].append(fmask)
            is_valid[fmask] = 1
    # Regression: cut criterion agrees with BFS connectivity everywhere.
    for fmask in range(N_MASKS):
        if POPCNT[fmask] <= KMAX:
            assert bfs_connected(fmask) == bool(is_valid[fmask]), \
                "cut/BFS disagreement at mask %d" % fmask
    return valid_by_k


# ------------------------------------------------------- polynomial helpers

def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def pack_coeffs(coeffs):
    packed = 0
    for i, c in enumerate(coeffs):
        assert 0 <= c <= MASK32
        packed |= c << (32 * i)
    return packed


def unpack_coeffs(packed, degree):
    return [(packed >> (32 * i)) & MASK32 for i in range(degree + 1)]


def eval_poly(coeffs, x):
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def build_templates():
    """Term polynomials, packed.

    b_term[k][t] = b^(k-t) (b+1)^t        in powers of b
    y_term[k][t] = (1+y)^(k-t) (2+y)^t     in powers of y = b-1
    Also returns the largest coefficient appearing in any template.
    """
    b_term = []
    y_term = []
    max_b_coeff = 0
    max_y_coeff = 0
    for k in range(KMAX + 1):
        brow = []
        yrow = []
        for t in range(k + 1):
            pb = [0] * (k - t) + [1]
            pb = poly_mul(pb, [comb(t, s) for s in range(t + 1)])
            pb += [0] * (k + 1 - len(pb))
            brow.append(pack_coeffs(pb))
            max_b_coeff = max(max_b_coeff, max(pb))
            py1 = [comb(k - t, s) for s in range(k - t + 1)]
            py2 = [comb(t, s) * (2 ** (t - s)) for s in range(t + 1)]
            py = poly_mul(py1, py2)
            py += [0] * (k + 1 - len(py))
            yrow.append(pack_coeffs(py))
            max_y_coeff = max(max_y_coeff, max(py))
        b_term.append(brow)
        y_term.append(yrow)
    return b_term, y_term, max_b_coeff, max_y_coeff


B_TERM, Y_TERM, MAX_B_COEFF, MAX_Y_COEFF = build_templates()
BIAS_MASK = []
for _k in range(KMAX + 1):
    _m = 0
    for _p in range(_k + 1):
        _m |= (1 << 31) << (32 * _p)
    BIAS_MASK.append(_m)
EVAL_FACTOR = {}
for _b in (1, 2):
    EVAL_FACTOR[_b] = [[(_b ** (k - t)) * ((_b + 1) ** t) for t in range(k + 1)]
                       for k in range(KMAX + 1)]


# ------------------------------------------- direct counts for regression

def direct_counts(valid_by_k, sample_masks):
    """N_t(L) by brute force over valid F, for sample placements only."""
    out = {}
    for lmask in sample_masks:
        per_k = []
        for k in range(KMAX + 1):
            row = [0] * (k + 1)
            for fmask in valid_by_k[k]:
                row[POPCNT[fmask & lmask]] += 1
            per_k.append(row)
        out[lmask] = per_k
    return out


def superset_zeta(values):
    """E[S] = sum_{F superset S} values[F], in place, block loops."""
    for i in range(N_EDGES):
        bit = 1 << i
        step = bit << 1
        for base in range(0, N_MASKS, step):
            upper = base + bit
            for m in range(base, upper):
                values[m] += values[m + bit]
    return values


def subset_zeta_packed(values):
    """dp[L] = sum_{S subset L} values[S], values packed polys, in place."""
    for i in range(N_EDGES):
        bit = 1 << i
        step = bit << 1
        for base in range(0, N_MASKS, step):
            start = base + bit
            for m in range(start, start + bit):
                values[m] += values[m - bit]
    return values


def transform_all_k(valid_by_k, sample_set, sample_direct):
    """Zeta transforms for every k.

    Returns (n_pack, b_pack, y_pack) as lists indexed [k][L] of packed
    integers, and updates nothing else.  Also applies candidate filters
    (max at b=1, b=2 and lexicographic max from the highest coefficient,
    for each r and k; all are necessary conditions for a simultaneous
    winner) and returns the surviving candidate bytearray plus counts.
    """
    v_max = max(len(v) for v in valid_by_k)
    # Packed-limb safety bounds (see module docstring for the SWAR test):
    # every coefficient is at most max_template_coeff * (total valid F).
    assert MAX_B_COEFF * v_max < (1 << 32)
    assert MAX_Y_COEFF * v_max < (1 << 31)
    binom_cmax = max(BINOM[t][j] for t in range(KMAX + 1) for j in range(t + 1))
    assert binom_cmax * v_max < (1 << 32)

    n_pack_all = []
    b_pack_all = []
    y_pack_all = []
    candidate = bytearray(b"\x01" * N_MASKS)
    cand_history = []
    snapshots = []
    for k in range(KMAX + 1):
        ext = [0] * N_MASKS
        for fmask in valid_by_k[k]:
            ext[fmask] = 1
        superset_zeta(ext)
        dp = [0] * N_MASKS
        for mask in range(N_MASKS):
            e = ext[mask]
            if e:
                dp[mask] = e << (32 * POPCNT[mask])
        subset_zeta_packed(dp)

        n_pack = [0] * N_MASKS
        b_pack = [0] * N_MASKS
        y_pack = [0] * N_MASKS
        eval1 = [0] * N_MASKS
        eval2 = [0] * N_MASKS
        brow = B_TERM[k]
        yrow = Y_TERM[k]
        f1 = EVAL_FACTOR[1][k]
        f2 = EVAL_FACTOR[2][k]
        vk = len(valid_by_k[k])
        for lmask in range(N_MASKS):
            mp = dp[lmask]
            moments = [(mp >> (32 * j)) & MASK32 for j in range(k + 1)]
            assert moments[0] == vk
            nj = [0] * (k + 1)
            for j in range(k, -1, -1):
                val = moments[j]
                for t in range(j + 1, k + 1):
                    val -= BINOM[t][j] * nj[t]
                assert val >= 0
                nj[j] = val
            assert sum(nj) == vk
            if lmask in sample_set:
                assert nj == sample_direct[lmask][k], \
                    "transform/direct mismatch L=%d k=%d" % (lmask, k)
            pk = 0
            bp = 0
            yp = 0
            e1 = 0
            e2 = 0
            for t in range(k + 1):
                nt = nj[t]
                if nt:
                    pk |= nt << (32 * t)
                    bp += nt * brow[t]
                    yp += nt * yrow[t]
                    e1 += nt * f1[t]
                    e2 += nt * f2[t]
            n_pack[lmask] = pk
            b_pack[lmask] = bp
            y_pack[lmask] = yp
            eval1[lmask] = e1
            eval2[lmask] = e2
        n_pack_all.append(n_pack)
        b_pack_all.append(b_pack)
        y_pack_all.append(y_pack)

        for r in range(N_EDGES + 1):
            group = POPCNT_BY_R[r]
            max1 = max(eval1[m] for m in group)
            max2 = max(eval2[m] for m in group)
            maxlex = max(b_pack[m] for m in group)
            for m in group:
                if candidate[m] and (eval1[m] < max1 or eval2[m] < max2
                                     or b_pack[m] < maxlex):
                    candidate[m] = 0
        cand_history.append([sum(candidate[m] for m in POPCNT_BY_R[r])
                             for r in range(N_EDGES + 1)])
        snapshots.append(bytes(candidate))
        log("  k=%d transformed; candidates left=%d"
            % (k, sum(candidate)))
    return (n_pack_all, b_pack_all, y_pack_all, candidate, cand_history,
            snapshots)


# ------------------------------------------------- exact all-b dominance

def dominates_exact(rep_b, rival_b, k):
    """Decide rep(b) >= rival(b) for all integers b >= 1.

    b-coefficients are packed ints.  Returns (ok, witness_b) with
    witness_b the smallest b found with rep(b) < rival(b), or None.
    Uses the bound: for b > 1 + M/|a_d| the sign of D is the sign of
    the leading coefficient a_d (geometric-sum estimate), so only
    b up to that bound need direct evaluation.
    """
    rep_c = unpack_coeffs(rep_b, k)
    rival_c = unpack_coeffs(rival_b, k)
    diff = [a - b for a, b in zip(rep_c, rival_c)]
    deg = k
    while deg > 0 and diff[deg] == 0:
        deg -= 1
    if all(c == 0 for c in diff):
        return True, None
    lead = diff[deg]
    if deg == 0:
        return lead > 0, (None if lead > 0 else 1)
    bound_m = max(abs(diff[i]) for i in range(deg))
    if lead < 0:
        limit = bound_m // (-lead) + 2
        for b in range(1, limit + 1):
            if eval_poly(diff, b) < 0:
                return False, b
        raise AssertionError("root bound failed to produce a witness")
    limit = bound_m // lead + 1
    for b in range(1, limit + 1):
        if eval_poly(diff, b) < 0:
            return False, b
    return True, None


def verify_candidates(b_pack_all, y_pack_all, candidate):
    """Pairwise exact dominance of each candidate signature vs all rivals.

    Candidates with identical b-polynomials for every k form one
    signature group; one representative per group is checked against
    every rival, which covers the whole group.  Returns
    (winners_by_r, failures, reps_by_r, stats).
    """
    reps_by_r = {}
    for r in range(N_EDGES + 1):
        groups = {}
        for m in POPCNT_BY_R[r]:
            if candidate[m]:
                sig = tuple(b_pack_all[k][m] for k in range(KMAX + 1))
                groups.setdefault(sig, []).append(m)
        reps_by_r[r] = [(members[0], members) for members in groups.values()]

    passing = {}
    failure_of = {}
    for r in range(N_EDGES + 1):
        for idx in range(len(reps_by_r[r])):
            passing[(r, idx)] = True

    stats = {"comparisons": 0, "y_pass": 0, "exact_pass": 0, "exact_fail": 0}
    for k in range(KMAX + 1):
        bias = BIAS_MASK[k]
        y_all = y_pack_all[k]
        b_all = b_pack_all[k]
        for r in range(N_EDGES + 1):
            rivals = POPCNT_BY_R[r]
            for idx, (rep, _members) in enumerate(reps_by_r[r]):
                if not passing[(r, idx)]:
                    continue
                rep_biased = y_all[rep] + bias
                failed = False
                for rival in rivals:
                    if rival == rep:
                        continue
                    stats["comparisons"] += 1
                    # SWAR test: bit 31 of each limb of (rep + bias -
                    # rival) is set iff that y-coefficient diff >= 0.
                    # Limbs are < 2^31 (asserted in the transform), so
                    # the biased subtraction never borrows across limbs.
                    if (rep_biased - y_all[rival]) & bias == bias:
                        stats["y_pass"] += 1
                        continue
                    ok, witness = dominates_exact(b_all[rep], b_all[rival], k)
                    if ok:
                        stats["exact_pass"] += 1
                        continue
                    stats["exact_fail"] += 1
                    rep_val = eval_poly(unpack_coeffs(b_all[rep], k), witness)
                    rival_val = eval_poly(unpack_coeffs(b_all[rival], k), witness)
                    failure_of[(r, idx)] = {
                        "k": k, "rep": rep, "rival": rival, "b": witness,
                        "rep_value": rep_val, "rival_value": rival_val,
                    }
                    passing[(r, idx)] = False
                    failed = True
                    break
                _ = failed
        log("  k=%d pairwise dominance done (%d comparisons so far)"
            % (k, stats["comparisons"]))

    winners_by_r = {}
    failures = []
    for r in range(N_EDGES + 1):
        winners = []
        for idx, (_rep, members) in enumerate(reps_by_r[r]):
            if passing[(r, idx)]:
                winners.extend(members)
            else:
                failures.append((r, failure_of[(r, idx)]))
        winners_by_r[r] = winners
    return winners_by_r, failures, reps_by_r, stats


# --------------------------------- explicit witnesses for empty filters

def direct_value(valid_by_k, k, lmask, b):
    """C_k(L, b) computed directly from the valid failure sets."""
    factors = [(b ** (k - t)) * ((b + 1) ** t) for t in range(k + 1)]
    total = 0
    for fmask in valid_by_k[k]:
        total += factors[POPCNT[fmask & lmask]]
    return total


def failure_witnesses(valid_by_k, b_pack_all, snapshots, cand_history,
                      winners_by_r):
    """For each r<=14 with no surviving candidate, exhibit for every
    placement that passed all filters before the emptying stage k0 a
    rival beating it at k0 (b=1, b=2, or eventual lex growth).  Every
    killer pair is re-verified by direct enumeration over valid F.
    A simultaneous winner would have to pass every earlier filter, so
    beating all of them at k0 proves none exists for that r.
    """
    summaries = []
    for r in range(15):
        if winners_by_r[r]:
            continue
        ncand_final = cand_history[KMAX][r]
        if ncand_final > 0:
            continue
        k0 = next(k for k in range(KMAX + 1) if cand_history[k][r] == 0)
        group = POPCNT_BY_R[r]
        pre = [m for m in group if snapshots[k0 - 1][m]]
        info = {}
        for m in group:
            bc = unpack_coeffs(b_pack_all[k0][m], k0)
            info[m] = (eval_poly(bc, 1), eval_poly(bc, 2),
                       b_pack_all[k0][m])
        max1 = max(info[m][0] for m in group)
        max2 = max(info[m][1] for m in group)
        argmax1 = next(m for m in group if info[m][0] == max1)
        argmax2 = next(m for m in group if info[m][1] == max2)
        argmaxlex = max(group, key=lambda m: info[m][2])
        counts = {}
        examples = {}
        for m in pre:
            e1, e2, bp = info[m]
            if e1 < max1:
                killer, wb, crit = argmax1, 1, "b=1"
            elif e2 < max2:
                killer, wb, crit = argmax2, 2, "b=2"
            else:
                assert bp < info[argmaxlex][2]
                killer = argmaxlex
                ok, wb = dominates_exact(bp, info[killer][2], k0)
                assert not ok and wb is not None
                crit = "lex-eventual"
            cand_val = direct_value(valid_by_k, k0, m, wb)
            kill_val = direct_value(valid_by_k, k0, killer, wb)
            assert kill_val > cand_val, \
                "direct witness check failed r=%d mask=%d" % (r, m)
            counts[crit] = counts.get(crit, 0) + 1
            if crit not in examples:
                examples[crit] = (m, killer, wb, cand_val, kill_val)
        summaries.append((r, k0, len(pre), counts, examples))
        log("Obstruction r=%d: filters first empty at k=%d; all %d earlier "
            "candidates beaten there (direct-verified): %s"
            % (r, k0, len(pre), sorted(counts.items())))
        for crit in sorted(examples):
            m, killer, wb, cand_val, kill_val = examples[crit]
            log("  e.g. crit=%s candidate mask %d loses to rival mask %d "
                "at k=%d b=%d (%d < %d)"
                % (crit, m, killer, k0, wb, cand_val, kill_val))
    return summaries


# -------------------------------------------- subdivision cross-checks

def build_subdivision(lmask, b):
    nvert = N_VERT
    edges = []

    def new_vertex():
        nonlocal nvert
        vid = nvert
        nvert += 1
        return vid

    for ei, (u, v) in enumerate(EDGES):
        length = b + (1 if (lmask >> ei) & 1 else 0)
        prev = u
        for _step in range(length - 1):
            vid = new_vertex()
            edges.append((prev, vid))
            prev = vid
        edges.append((prev, v))
    return nvert, edges


def formula_value(n_pack_all, k, lmask, b):
    nj = unpack_coeffs(n_pack_all[k][lmask], k)
    total = 0
    for t in range(k + 1):
        if nj[t]:
            total += nj[t] * (b ** (k - t)) * ((b + 1) ** t)
    return total


def brute_counts(nvert, edges, kmax):
    adj = [[] for _ in range(nvert)]
    for ei, (u, v) in enumerate(edges):
        adj[u].append((v, ei))
        adj[v].append((u, ei))
    counts = []
    total_edges = len(edges)
    for k in range(kmax + 1):
        cnt = 0
        for combo in combinations(range(total_edges), k):
            deleted = set(combo)
            seen = bytearray(nvert)
            seen[0] = 1
            stack = [0]
            reached = 1
            while stack:
                u = stack.pop()
                for v, ei in adj[u]:
                    if not seen[v] and ei not in deleted:
                        seen[v] = 1
                        reached += 1
                        stack.append(v)
            if reached == nvert:
                cnt += 1
        counts.append(cnt)
    return counts


def bareiss_determinant(matrix):
    m = len(matrix)
    if m == 0:
        return 1
    a = [row[:] for row in matrix]
    prev = 1
    for i in range(m - 1):
        piv = a[i][i]
        assert piv != 0
        for r in range(i + 1, m):
            ari = a[r][i]
            row_r = a[r]
            row_i = a[i]
            for c in range(i + 1, m):
                row_r[c] = (row_r[c] * piv - ari * row_i[c]) // prev
        prev = piv
    return a[m - 1][m - 1]


def laplacian_tree_count(nvert, edges):
    size = nvert - 1
    mat = [[0] * size for _ in range(size)]
    for u, v in edges:
        if u < size:
            mat[u][u] += 1
        if v < size:
            mat[v][v] += 1
        if u < size and v < size:
            mat[u][v] -= 1
            mat[v][u] -= 1
    return bareiss_determinant(mat)


def subdivision_checks(n_pack_all, winners_by_r):
    # Validate Bareiss on a known determinant first.
    assert bareiss_determinant([[2, -1], [-1, 2]]) == 3
    assert bareiss_determinant([[1, 2], [3, 4]]) == -2

    examples = []
    examples.append((1, 0, 6, "b=1 empty L"))
    examples.append((1, (1 << 0) | (1 << 1) | (1 << 5), 6,
                     "b=1 triple {outer0,outer1,spoke0}"))
    examples.append((2, 0, 4, "b=2 empty L, brute k<=4"))
    if winners_by_r.get(7):
        examples.append((1, winners_by_r[7][0], 0,
                         "b=1 winner r=7, Laplacian only"))
    for b, lmask, kmax_brute, label in examples:
        nvert, edges = build_subdivision(lmask, b)
        if kmax_brute > 0:
            brute = brute_counts(nvert, edges, kmax_brute)
            for k in range(kmax_brute + 1):
                expect = formula_value(n_pack_all, k, lmask, b)
                assert brute[k] == expect, \
                    "%s k=%d brute=%d formula=%d" % (label, k, brute[k], expect)
        lap = laplacian_tree_count(nvert, edges)
        expect6 = formula_value(n_pack_all, 6, lmask, b)
        assert lap == expect6, \
            "%s Laplacian=%d formula C6=%d" % (label, lap, expect6)
        log("  subdivision %-34s vertices=%d edges=%d C6=%d OK"
            % (label, nvert, len(edges), lap))
        if b == 1 and lmask == 0:
            assert lap == 2000, "Petersen spanning trees = 2000"


def check_dominance_helper():
    """Synthetic unit checks for dominates_exact (incl. root-bound path)."""
    def dom(rep_c, rival_c):
        k = len(rep_c) - 1
        return dominates_exact(pack_coeffs(rep_c), pack_coeffs(rival_c), k)

    assert dom([1, 2, 3], [1, 2, 3]) == (True, None)
    assert dom([1, 0, 1], [5, 0, 0]) == (False, 1)
    assert dom([6, 0, 1], [5, 0, 0]) == (True, None)
    # Leading coefficient negative: witness where D first goes negative.
    assert dom([5, 0, 0], [1, 0, 1]) == (False, 3)
    # Mixed y-coefficients (y^2 - y) yet nonnegative at every integer b>=1:
    # only the root-bound evaluation can accept this.
    assert dom([2, 0, 1], [0, 3, 0]) == (True, None)
    assert dom([3], [5]) == (False, 1)
    assert dom([5], [3]) == (True, None)


# ------------------------------------------------------------------- main

def main():
    started = time.monotonic()
    log("Petersen labelled verifier (pentagon/spokes/pentagram model)")
    check_dominance_helper()
    check_graph_invariants()
    log("  graph: 10 vertices, 15 edges, cubic, girth 5, diameter 2 OK")

    bonds = compute_bonds()
    bond_sizes = {}
    for bmask in bonds:
        bond_sizes[POPCNT[bmask]] = bond_sizes.get(POPCNT[bmask], 0) + 1
    bond_set = set(bonds)
    for v in range(N_VERT):
        star = 0
        for _nb, ei in ADJ[v]:
            star |= 1 << ei
        assert star in bond_set, "vertex star must be a bond"
    log("  cuts: %d bonds, sizes %s" % (len(bonds), sorted(bond_sizes.items())))

    valid_by_k = compute_valid(bonds)
    v_counts = [len(v) for v in valid_by_k]
    log("  valid failure sets by k (via bonds, BFS-checked): %s" % v_counts)
    assert v_counts[0] == 1 and v_counts[1] == 15 and v_counts[2] == 105
    assert v_counts[6] == 2000, "number of spanning trees of Petersen = 2000"
    for k in range(KMAX + 1):
        per_edge = [0] * N_EDGES
        for fmask in valid_by_k[k]:
            for ei in range(N_EDGES):
                if (fmask >> ei) & 1:
                    per_edge[ei] += 1
        assert len(set(per_edge)) == 1, \
            "edge-transitivity: per-edge counts equal (k=%d)" % k
    log("  per-edge valid counts equal for every k (edge-transitivity) OK")

    sample_masks = sorted(
        set([m for m in range(N_MASKS) if POPCNT[m] <= 2]
            + list(range(0, N_MASKS, 997)) + [0, N_MASKS - 1]))
    sample_direct = direct_counts(valid_by_k, sample_masks)
    log("  direct sample: %d placements by brute force" % len(sample_masks))

    log("zeta transforms over all 2^15 labelled placements ...")
    (n_pack_all, b_pack_all, y_pack_all, candidate, cand_history,
     snapshots) = transform_all_k(valid_by_k, set(sample_masks),
                                  sample_direct)
    log("  transforms done (%.1fs)" % (time.monotonic() - started))

    # Regression: k <= 2 counts depend only on r (3-edge-connectivity).
    for lmask in range(N_MASKS):
        r = POPCNT[lmask]
        for k in (1, 2):
            row = unpack_coeffs(n_pack_all[k][lmask], k)
            expect = [comb(r, j) * comb(N_EDGES - r, k - j)
                      for j in range(k + 1)]
            assert row == expect, "k<=2 placement independence failed"
    # Regression: packed b/y polynomials evaluate correctly on samples.
    for lmask in sample_masks:
        for k in range(KMAX + 1):
            row = sample_direct[lmask][k]
            e1 = sum(row[t] * EVAL_FACTOR[1][k][t] for t in range(k + 1))
            e2 = sum(row[t] * EVAL_FACTOR[2][k][t] for t in range(k + 1))
            bc = unpack_coeffs(b_pack_all[k][lmask], k)
            yc = unpack_coeffs(y_pack_all[k][lmask], k)
            assert eval_poly(bc, 1) == e1
            assert eval_poly(bc, 2) == e2
            assert eval_poly(yc, 0) == e1
            assert eval_poly(yc, 1) == e2
            assert all(c < (1 << 31) for c in yc)
    log("  regressions: k<=2 placement independence, packed evals OK")

    log("exact pairwise dominance of candidate signatures ...")
    winners_by_r, sig_failures, reps_by_r, stats = \
        verify_candidates(b_pack_all, y_pack_all, candidate)
    log("  comparisons=%d y-coeff pass=%d exact-root-bound pass=%d fail=%d"
        % (stats["comparisons"], stats["y_pass"], stats["exact_pass"],
           stats["exact_fail"]))

    failure_by_r = {}
    for r, info in sig_failures:
        failure_by_r.setdefault(r, []).append(info)
    log("labelled winner counts by r:")
    log("  r  placements  candidates  signatures  winners  status")
    for r in range(N_EDGES + 1):
        placements = comb(N_EDGES, r)
        ncand = sum(candidate[m] for m in POPCNT_BY_R[r])
        nsig = len(reps_by_r[r])
        nwinners = len(winners_by_r[r])
        if r <= 14:
            status = "winner" if nwinners > 0 else "no winner"
        else:
            status = "PASS (trivial, outside r<=14)"
        log("  %-2d %-10d %-11d %-11d %-8d %s"
            % (r, placements, ncand, nsig, nwinners, status))
    failure_witnesses(valid_by_k, b_pack_all, snapshots, cand_history,
                      winners_by_r)
    for r in range(15):
        if winners_by_r[r]:
            continue
        for info in failure_by_r.get(r, []):
            log("Obstruction r=%d: candidate mask %d loses at k=%d b=%d to "
                "rival mask %d (%d < %d)"
                % (r, info["rep"], info["k"], info["b"], info["rival"],
                   info["rep_value"], info["rival_value"]))

    log("subdivision cross-checks (brute deletions + Laplacian C6) ...")
    subdivision_checks(n_pack_all, winners_by_r)

    # Only now read the orbit computation. Labelings differ, so compare
    # whole intersection tables as a multiset with multiplicity.
    data = json.loads((Path(__file__).resolve().parents[1] /
                       "petersen" / "results.json").read_text())
    assert [row["r"] for row in data["per_r"]] == list(range(16))
    for row in data["per_r"]:
        r = row["r"]
        recorded = Counter()
        for rep in row["reps"]:
            table = tuple(tuple(a) for a in rep["n"])
            recorded[table] += rep["orbit_size"]
        actual = Counter(tuple(tuple(unpack_coeffs(p[m], k))
                               for k, p in enumerate(n_pack_all))
                         for m in POPCNT_BY_R[r])
        assert actual == recorded, ("table mismatch", r)
        recorded_wins = sum(row["reps"][i]["orbit_size"] for i in row["winners"])
        assert len(winners_by_r[r]) == recorded_wins, ("winner count", r)
    assert [r for r in range(15) if not winners_by_r[r]] == [5, 6, 7, 9]
    log("Verified all 32,768 labelled tables and winner counts (%.1fs)"
        % (time.monotonic() - started))
    return 0


if __name__ == "__main__":
    sys.exit(main())
