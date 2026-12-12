"""Balanced Petersen subdivisions: simultaneous maximizers for all b>=1, all k.

Standard library only, Python 3.9. Run from repo root (see README.md).
Machine-readable output: per r, orbit representatives under S5, the
connected-deletion tables n_{k,j}, survivor classification, and either a
proven universal placement or an explicit obstruction for every orbit.
"""
import itertools
import json
import sys
from fractions import Fraction
from math import comb

POP15 = [bin(i).count("1") for i in range(1 << 15)]


def popcount(x):
    return bin(x).count("1")


# --- Petersen graph: vertices are 2-subsets of {0..4}, adjacent iff disjoint.
VERTICES = [tuple(c) for c in itertools.combinations(range(5), 2)]
VIDX = {v: i for i, v in enumerate(VERTICES)}
EDGES = []
for i, u in enumerate(VERTICES):
    for j, w in enumerate(VERTICES):
        if j > i and set(u).isdisjoint(w):
            EDGES.append((i, j))
EDGES.sort()
EIDX = {e: i for i, e in enumerate(EDGES)}
assert len(VERTICES) == 10 and len(EDGES) == 15


def vlabel(v):
    return "".join(str(s) for s in VERTICES[v])


def edge_label(ei):
    u, w = EDGES[ei]
    return vlabel(u) + "-" + vlabel(w)


# S5 action on edges: perm p maps symbol s -> p[s].
SYMBOL_PERMS = list(itertools.permutations(range(5)))
EDGE_PERMS = []
for p in SYMBOL_PERMS:
    vmap = []
    for v in VERTICES:
        img = tuple(sorted(p[s] for s in v))
        vmap.append(VIDX[img])
    emap = []
    for (u, w) in EDGES:
        a, b = vmap[u], vmap[w]
        emap.append(EIDX[(min(a, b), max(a, b))])
    EDGE_PERMS.append(emap)


def transform_mask(mask, emap):
    out = 0
    m = mask
    e = 0
    while m:
        if m & 1:
            out |= 1 << emap[e]
        m >>= 1
        e += 1
    return out


def _build_transform_tables():
    tables = []
    for emap in EDGE_PERMS:
        def chunk(base):
            tab = []
            for byte in range(256):
                out = 0
                for i in range(8):
                    if (byte >> i) & 1 and base + i < 15:
                        out |= 1 << emap[base + i]
                tab.append(out)
            return tab
        tables.append((chunk(0), chunk(8)))
    return tables


TRANSFORM_TABLES = _build_transform_tables()


def canonical_and_size(mask):
    seen = set()
    lo = mask & 0xFF
    hi = (mask >> 8) & 0xFF
    for low, high in TRANSFORM_TABLES:
        seen.add(low[lo] | high[hi])
    return min(seen), len(seen)


def orbit_representatives(r):
    """Return list of dicts: canonical mask, orbit size, for |L|=r."""
    reps = {}
    for combo in itertools.combinations(range(15), r):
        mask = 0
        for e in combo:
            mask |= 1 << e
        canon, size = canonical_and_size(mask)
        if canon not in reps:
            reps[canon] = size
    out = [{"mask": m, "orbit_size": reps[m]} for m in sorted(reps)]
    return out


def connected_after_deletion(fmask):
    """True iff Petersen graph minus edge set fmask is connected (spanning)."""
    adj = [[] for _ in range(10)]
    for ei, (u, w) in enumerate(EDGES):
        if not (fmask >> ei) & 1:
            adj[u].append(w)
            adj[w].append(u)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == 10


def connected_fs_by_k(kmax=6):
    by_k = []
    for k in range(kmax + 1):
        lst = []
        for combo in itertools.combinations(range(15), k):
            mask = 0
            for e in combo:
                mask |= 1 << e
            if connected_after_deletion(mask):
                lst.append(mask)
        by_k.append(lst)
    return by_k


def n_table(lmask, conn_by_k):
    """n[k][j] = #{connected F, |F|=k, |F cap L|=j}."""
    n = []
    for k, flist in enumerate(conn_by_k):
        row = [0] * (k + 1)
        for f in flist:
            row[POP15[f & lmask]] += 1
        n.append(row)
    return n


def poly_from_n(n):
    """C_k coeffs (low->high): sum_j n[k][j] b^(k-j) (b+1)^j expanded."""
    polys = []
    for k, row in enumerate(n):
        coeff = [0] * (k + 1)
        for j, cnt in enumerate(row):
            if cnt == 0:
                continue
            for t in range(j + 1):
                coeff[k - j + t] += cnt * comb(j, t)
        polys.append(coeff)
    return polys


def eval_poly(coeff, b):
    acc = 0
    for c in reversed(coeff):
        acc = acc * b + c
    return acc


def eval_ck(n_row_k, k, b):
    return sum(cnt * (b ** (k - j)) * ((b + 1) ** j)
               for j, cnt in enumerate(n_row_k))


def trim(coeff):
    c = list(coeff)
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    return c


def sub_poly(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
                 for i in range(n)])


def shifted_coeffs(coeff):
    """Coeffs in t where b=1+t: sum coeff[i] (1+t)^i."""
    deg = len(coeff) - 1
    out = [0] * (deg + 1)
    for i, c in enumerate(coeff):
        for t in range(i + 1):
            out[t] += c * comb(i, t)
    return out


def cauchy_bound(coeff):
    """Integer B with every root |z| <= 1+max|a_i/a_d| <= B (deg>=1)."""
    c = trim(coeff)
    if len(c) <= 1:
        return 0
    d = len(c) - 1
    lead = abs(c[d])
    m = max(Fraction(abs(c[i]), lead) for i in range(d))
    val = 1 + m
    bound = -(-val.numerator // val.denominator)  # ceil for Fraction>0
    return bound


def find_negative_witness(diff):
    """Return smallest b>=1 with diff(b)<0 in 1..B, else B+1 if leading<0,
    else None. B is the Cauchy bound. Exact integer arithmetic."""
    c = trim(diff)
    if all(x == 0 for x in c):
        return None
    if len(c) == 1:
        return 1 if c[0] < 0 else None
    bound = cauchy_bound(c)
    upper = max(bound, 1)
    for b in range(1, upper + 1):
        if eval_poly(c, b) < 0:
            return b
    if c[-1] < 0:
        # No root exceeds bound, so sign at bound+1 is the leading sign.
        b = upper + 1
        if eval_poly(c, b) < 0:
            return b
        # Should not happen; fall through to extended scan guard.
        return b
    return None


def dominates_all_b(diff):
    """True iff diff(b)>=0 for every integer b>=1. Returns (ok, witness_b, bound).

    Proof: either b=1+t coefficients all >=0 (immediate for t>=0), or exact
    evaluation on 1..B plus the Cauchy bound: beyond B there is no (real)
    root, so the sign is the leading sign. Constants handled directly."""
    c = trim(diff)
    if all(x == 0 for x in c):
        return True, None, 0
    if len(c) == 1:
        return (c[0] >= 0), (None if c[0] >= 0 else 1), 0
    sh = shifted_coeffs(c)
    if all(x >= 0 for x in sh):
        return True, None, 0
    bound = cauchy_bound(c)
    upper = max(bound, 1)
    for b in range(1, upper + 1):
        if eval_poly(c, b) < 0:
            return False, b, bound
    if c[-1] < 0:
        return False, upper + 1, bound
    return True, None, bound


def eventual_witness_b(diff):
    """Explicit b with diff(b)<0 when trimmed leading coefficient <0."""
    c = trim(diff)
    if len(c) == 1:
        return 1
    bound = cauchy_bound(c)
    for b in range(1, min(bound, 200) + 1):
        if eval_poly(c, b) < 0:
            return b
    b = max(bound, 1) + 1
    assert eval_poly(c, b) < 0, "eventual witness failed"
    return b


def mask_edges(mask):
    return [edge_label(e) for e in range(15) if (mask >> e) & 1]


def classify_r(r, conn_by_k):
    reps = orbit_representatives(r)
    total = sum(x["orbit_size"] for x in reps)
    assert total == comb(15, r), (r, total)
    for rep in reps:
        rep["n"] = n_table(rep["mask"], conn_by_k)
        rep["polys"] = poly_from_n(rep["n"])
        rep["val1"] = [eval_poly(p, 1) for p in rep["polys"]]
        rep["val2"] = [eval_poly(p, 2) for p in rep["polys"]]
        rep["lex"] = [tuple(reversed(p)) for p in rep["polys"]]
    kmax = 6
    max1 = [max(rep["val1"][k] for rep in reps) for k in range(kmax + 1)]
    max2 = [max(rep["val2"][k] for rep in reps) for k in range(kmax + 1)]
    maxlex = [max(rep["lex"][k] for rep in reps) for k in range(kmax + 1)]
    survivors = [i for i, rep in enumerate(reps)
                 if rep["val1"] == max1 and rep["val2"] == max2
                 and rep["lex"] == maxlex]

    def obstruction(i):
        rep = reps[i]
        for stage, vals, mx in (("b=1", "val1", max1), ("b=2", "val2", max2)):
            for k in range(kmax + 1):
                if rep[vals][k] < mx[k]:
                    rival = next(j for j, x in enumerate(reps)
                                 if x[vals][k] == mx[k])
                    b = 1 if stage == "b=1" else 2
                    return {"orbit": i, "mask": rep["mask"], "stage": stage,
                            "k": k, "b": b, "rival_orbit": rival,
                            "rival_mask": reps[rival]["mask"],
                            "value": rep[vals][k],
                            "rival_value": reps[rival][vals][k]}
        for k in range(kmax + 1):
            if rep["lex"][k] < maxlex[k]:
                rival = next(j for j, x in enumerate(reps)
                             if x["lex"][k] == maxlex[k])
                diff = sub_poly(rep["polys"][k], reps[rival]["polys"][k])
                b = eventual_witness_b(diff)
                return {"orbit": i, "mask": rep["mask"], "stage": "eventual",
                        "k": k, "b": b, "rival_orbit": rival,
                        "rival_mask": reps[rival]["mask"],
                        "value": eval_poly(rep["polys"][k], b),
                        "rival_value": eval_poly(reps[rival]["polys"][k], b)}
        # Survivor: find first dominance failure, if any.
        for rival, other in enumerate(reps):
            if rival == i:
                continue
            for k in range(kmax + 1):
                diff = sub_poly(rep["polys"][k], other["polys"][k])
                ok, wb, _bound = dominates_all_b(diff)
                if not ok:
                    return {"orbit": i, "mask": rep["mask"],
                            "stage": "polynomial", "k": k, "b": wb,
                            "rival_orbit": rival,
                            "rival_mask": other["mask"],
                            "value": eval_poly(rep["polys"][k], wb),
                            "rival_value": eval_poly(other["polys"][k], wb)}
        return None

    winners = []
    max_bound = 0
    barre = {}
    for i in survivors:
        rep = reps[i]
        good = True
        for rival, other in enumerate(reps):
            if rival == i:
                continue
            for k in range(kmax + 1):
                diff = sub_poly(rep["polys"][k], other["polys"][k])
                ok, wb, bound = dominates_all_b(diff)
                max_bound = max(max_bound, bound)
                if not ok:
                    good = False
                    barre[i] = {"k": k, "b": wb, "rival_orbit": rival,
                                "rival_mask": other["mask"],
                                "value": eval_poly(rep["polys"][k], wb),
                                "rival_value": eval_poly(other["polys"][k], wb)}
                    break
            if not good:
                break
        if good:
            winners.append(i)
    universal = len(winners) > 0
    obstructions = []
    if not universal:
        for i in range(len(reps)):
            ob = obstruction(i)
            assert ob is not None, (r, i)
            assert ob["value"] < ob["rival_value"], ob
            obstructions.append(ob)
    out_reps = []
    for rep in reps:
        out_reps.append({"mask": rep["mask"], "edges": mask_edges(rep["mask"]),
                         "orbit_size": rep["orbit_size"], "n": rep["n"]})
    return {"r": r, "binom15_r": comb(15, r), "num_orbits": len(reps),
            "orbit_sizes_sum": total, "orbit_sizes": [x["orbit_size"] for x in reps],
            "survivors": survivors, "universal": universal,
            "winners": winners, "max_cauchy_bound_checked": max_bound if universal else None,
            "reps": out_reps, "obstructions": obstructions}


def main(argv):
    rlist = list(range(16))
    conn = connected_fs_by_k(6)
    # Sanity: connected counts by k, and 2000 spanning trees at k=6.
    counts = [len(x) for x in conn]
    assert counts[0] == 1 and counts[1] == 15 and counts[2] == 105, counts
    assert counts[6] == 2000, counts
    per_r = []
    for r in rlist:
        res = classify_r(r, conn)
        per_r.append(res)
        print("r=%2d orbits=%3d survivors=%s universal=%s winners=%s" % (
            r, res["num_orbits"], res["survivors"], res["universal"],
            res["winners"]), flush=True)
    data = {"graph": "Petersen: 2-subsets of 5 symbols, disjoint adjacency",
            "edges": [edge_label(e) for e in range(15)],
            "connected_F_counts_by_k": counts,
            "note_k_le_2": "all F connected (3-edge-connected); C_k depends only on r",
            "per_r": per_r}
    out = None
    if "--output" in argv:
        out = argv[argv.index("--output") + 1]
    if out:
        with open(out, "w") as fh:
            json.dump(data, fh, separators=(",", ":"))
            fh.write("\n")
        print("wrote", out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
