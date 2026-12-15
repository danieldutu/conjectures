"""Balanced spanning-tree comparisons at b=1, m=15..29, 14 eligible cores.

Python 3.9+, standard library only.  Run with assertions enabled:

    python3 -B balanced.py

Reads small_cores.json from this directory and writes no files.  The raw
edge lists and connected six-edge deletion counts are revalidated here.

At b=1 lengths are 2 (long, in mask L) or 1 (short).  Enumerate connected
6-deletion sets F of each core directly; accumulate E[S]=#{F superset S}
by submask enumeration; one subset zeta transform gives, for every L,

  C6(L) = sum_{S subset L} E[S] = sum_F 2^{|F cap L|}.

Cross-checks: direct weighted tree sums sum_T prod_{i not in T} l_i on
tie/max representatives and a deterministic mask sample; subdivision-graph
Kirchhoff determinants (Bareiss) for every Petersen A_r and B_r.
Automorphisms of each core are enumerated by backtracking; a small
generating set is extracted and used for the full mask-orbit partition.
"""
if not __debug__:
    raise SystemExit("Assertions required: run with python3 -B (no -O).")

import json
from itertools import combinations
from math import comb
from pathlib import Path

SIZE = 1 << 15
POP = [bin(i).count("1") for i in range(SIZE)]
DATA_PATH = Path(__file__).resolve().with_name("small_cores.json")
A_MASKS = (0, 1, 9, 73, 649, 5393, 683, 747, 1771, 6043, 15261, 7647,
           4095, 8191, 16383)
B_MASKS = {5: 651, 6: 603, 7: 731, 9: 1759}
EXPECTED_AUT = {0: 120, 2: 12, 3: 6, 4: 2, 5: 8, 6: 4, 7: 6, 8: 2, 9: 4,
                11: 8, 12: 48, 15: 4, 16: 20, 17: 20}
EXPECTED_A_ORBIT = (1, 15, 15, 5, 60, 6, 120, 120, 120, 120, 6, 60, 5, 15, 15)
EXPECTED_B_ORBIT = {5: 60, 6: 10, 7: 60, 9: 10}
EXPECTED_B_GAP = {5: 43, 6: 66, 7: 1, 9: 87}   # C6(B_r,1)-C6(A_r,1)
EXPECTED_AB = {5: (10125, 10168), 6: (13623, 13689), 7: (18095, 18096),
               9: (31125, 31212)}


def parse_cores():
    raw = json.loads(DATA_PATH.read_text())
    assert raw.get("format") == 1
    cores = {}
    logged6 = {}
    for label, entry in raw["cores"].items():
        k = int(label)
        edge_strings = entry["edges"]
        assert len(edge_strings) == 15
        edges = []
        for x in edge_strings:
            assert isinstance(x, str) and len(x) == 2
            a, b = int(x[0]), int(x[1])
            assert 0 <= a < b < 10
            edges.append((a, b))
        assert len(set(edges)) == 15
        cores[k] = edges
        logged6[k] = int(entry["connected_six_edge_deletions"])
    assert sorted(cores) == sorted(EXPECTED_AUT), sorted(cores)
    assert sorted(logged6) == sorted(EXPECTED_AUT), sorted(logged6)
    return cores, logged6


def petersen_independent():
    pairs = list(combinations(range(5), 2))
    edges = []
    for i, j in combinations(range(10), 2):
        if set(pairs[i]).isdisjoint(pairs[j]):
            edges.append((i, j))
    assert len(edges) == 15
    return edges


def adjacency(edges):
    nbr = [set() for _ in range(10)]
    for a, b in edges:
        nbr[a].add(b)
        nbr[b].add(a)
    assert all(len(s) == 3 for s in nbr)
    assert all(a not in nbr[a] for a, _ in edges)
    return nbr


def connected_without(edges, fail_mask):
    seen = {0}
    stack = [0]
    adj = [[] for _ in range(10)]
    for i, (a, b) in enumerate(edges):
        if not (fail_mask >> i) & 1:
            adj[a].append(b)
            adj[b].append(a)
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == 10


def automorphisms(edges):
    nbr = adjacency(edges)
    adjm = [[w in nbr[u] for w in range(10)] for u in range(10)]
    out = []
    image = [-1] * 10
    used = [False] * 10

    def rec(u):
        if u == 10:
            out.append(tuple(image))
            return
        for v in range(10):
            if used[v]:
                continue
            ok = True
            for w in range(u):
                if adjm[u][w] != adjm[v][image[w]]:
                    ok = False
                    break
            if ok:
                image[u] = v
                used[v] = True
                rec(u + 1)
                image[u] = -1
                used[v] = False

    rec(0)
    eset = set(edges)
    for p in out:  # reverify on the edge set
        assert all(tuple(sorted((p[a], p[b]))) in eset for a, b in edges)
    return out


def compose(p, q):
    return tuple(q[p[i]] for i in range(10))


def generators(auts):
    ident = tuple(range(10))
    gens = []
    group = {ident}
    for g in auts:
        if g in group:
            continue
        gens.append(g)
        group = {ident}
        frontier = [ident]
        while frontier:
            nxt = []
            for h in frontier:
                for gen in gens:
                    for c in (compose(h, gen), compose(gen, h)):
                        if c not in group:
                            group.add(c)
                            nxt.append(c)
            frontier = nxt
    assert group == set(auts)
    return gens


def edge_perm(edges, p):
    idx = {e: i for i, e in enumerate(edges)}
    return [idx[tuple(sorted((p[a], p[b])))] for a, b in edges]


def transform_tables(eperm):
    low = []
    for m in range(256):
        v = 0
        for i in range(8):
            if (m >> i) & 1:
                v |= 1 << eperm[i]
        low.append(v)
    high = []
    for m in range(128):
        v = 0
        for i in range(7):
            if (m >> i) & 1:
                v |= 1 << eperm[8 + i]
        high.append(v)
    return low, high


def orbit_partition(edges, auts):
    gens = generators(auts)
    tabs = [transform_tables(edge_perm(edges, g)) for g in gens]

    def apply(tab, mask):
        return tab[0][mask & 255] | tab[1][mask >> 8]

    rep = [-1] * SIZE
    size = [0] * SIZE
    visited = bytearray(SIZE)
    for start in range(SIZE):
        if visited[start]:
            continue
        orbit = [start]
        visited[start] = 1
        stack = [start]
        while stack:
            cur = stack.pop()
            for tab in tabs:
                nxt = apply(tab, cur)
                if not visited[nxt]:
                    visited[nxt] = 1
                    orbit.append(nxt)
                    stack.append(nxt)
        r = min(orbit)
        for m in orbit:
            rep[m] = r
            size[m] = len(orbit)
    return rep, size, len(gens)


def tree_values(edges):
    """C6 for all masks via E[S] submask accumulation + subset zeta."""
    fmasks = []
    for combo in combinations(range(15), 6):
        fm = 0
        for i in combo:
            fm |= 1 << i
        if connected_without(edges, fm):
            fmasks.append(fm)
    tmasks = [(SIZE - 1) ^ fm for fm in fmasks]
    for tm in tmasks:  # complement of a connected 6-deletion is a tree
        assert POP[tm] == 9 and connected_without(edges, (SIZE - 1) ^ tm)
    e = [0] * SIZE
    for fm in fmasks:
        sub = fm
        while sub:
            e[sub] += 1
            sub = (sub - 1) & fm
    e[0] = len(fmasks)
    for i in range(15):
        bit = 1 << i
        step = 2 * bit
        for base in range(0, SIZE, step):
            lo = base + bit
            for m in range(lo, lo + bit):
                e[m] += e[m - bit]
    return e, fmasks, tmasks


def bareiss(mat):
    a = [row[:] for row in mat]
    n = len(a)
    prev = 1
    for i in range(n - 1):
        assert a[i][i] != 0
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                num = a[i][i] * a[j][k] - a[j][i] * a[i][k]
                assert num % prev == 0
                a[j][k] = num // prev
            a[j][i] = 0
        prev = a[i][i]
    return a[-1][-1]


def subdivision_trees(edges, mask):
    """Kirchhoff count of the actual b=1 subdivision graph."""
    r = POP[mask]
    n = 10 + r
    lap = [[0] * n for _ in range(n)]
    nxt = 10
    for i, (a, b) in enumerate(edges):
        if (mask >> i) & 1:
            mid = nxt
            nxt += 1
            for x, y in ((a, mid), (mid, b)):
                lap[x][x] += 1
                lap[y][y] += 1
                lap[x][y] -= 1
                lap[y][x] -= 1
        else:
            lap[a][a] += 1
            lap[b][b] += 1
            lap[a][b] -= 1
            lap[b][a] -= 1
    assert nxt == n
    return bareiss([row[:-1] for row in lap[:-1]])


def direct_tree_sum(tmasks, mask):
    # Weighted matrix-tree on the core: (prod_i l_i) * sum_T prod_{i in T}(1/l_i)
    #   = sum_T prod_{i not in T} l_i,  l_i = 2 if i in mask else 1.
    allmask = SIZE - 1
    return sum(1 << POP[(allmask ^ tm) & mask] for tm in tmasks)


def main():
    cores, logged6 = parse_cores()
    pet = petersen_independent()
    assert pet == cores[0], (pet, cores[0])
    for r, m in enumerate(A_MASKS):
        assert POP[m] == r
    for r, m in B_MASKS.items():
        assert POP[m] == r

    per_core = {}
    petersen_vals = None
    for label in sorted(cores):
        edges = cores[label]
        adjacency(edges)
        # all pair deletions survive (eligible-core premise, rechecked)
        for combo in combinations(range(15), 2):
            fm = (1 << combo[0]) | (1 << combo[1])
            assert connected_without(edges, fm), (label, combo)
        vals, fmasks, tmasks = tree_values(edges)
        assert len(fmasks) == logged6[label], (label, len(fmasks), logged6[label])
        assert vals[0] == len(fmasks)
        assert vals[SIZE - 1] == 64 * len(fmasks)
        auts = automorphisms(edges)
        assert len(auts) == EXPECTED_AUT[label], (label, len(auts))
        rep, osize, ngen = orbit_partition(edges, auts)
        # orbit invariance of values (full check, every mask)
        for m in range(SIZE):
            assert vals[m] == vals[rep[m]], (label, m)
        # deterministic direct tree-sum sample
        sample = list(range(0, SIZE, 4099)) + [SIZE - 1]
        for m in sample:
            assert direct_tree_sum(tmasks, m) == vals[m], (label, m)
        per_core[label] = {
            "trees": len(fmasks), "aut": len(auts), "gens": ngen,
            "vals": vals, "rep": rep, "osize": osize, "tmasks": tmasks,
        }
        if label == 0:
            petersen_vals = vals
        print(f"core {label} trees={len(fmasks)} aut={len(auts)} gens={ngen}",
              flush=True)

    # Petersen A/B values: zeta vs subdivision Kirchhoff vs known table
    a_val = {}
    b_val = {}
    for r, m in enumerate(A_MASKS):
        kv = subdivision_trees(pet, m)
        assert kv == petersen_vals[m], (r, kv, petersen_vals[m])
        a_val[r] = kv
    for r, m in B_MASKS.items():
        kv = subdivision_trees(pet, m)
        assert kv == petersen_vals[m], (r, kv)
        b_val[r] = kv
        assert kv - a_val[r] == EXPECTED_B_GAP[r], (r, kv - a_val[r])
        assert (a_val[r], kv) == EXPECTED_AB[r], r
    assert a_val[0] == 2000
    # Petersen orbit sizes for the named masks
    psize = per_core[0]["osize"]
    for r, m in enumerate(A_MASKS):
        assert psize[m] == EXPECTED_A_ORBIT[r], (r, psize[m])
    b_orbit = {r: psize[m] for r, m in B_MASKS.items()}
    print("A values b=1:", [a_val[r] for r in range(15)])
    print("B values b=1:", b_val, "B-A:", {r: b_val[r] - a_val[r] for r in b_val})
    print("B orbit sizes (Petersen):", b_orbit)

    # Classification per r=0..14 (m=15+r, b=1 only)
    for r in range(15):
        masks_r = [m for m in range(SIZE) if POP[m] == r]
        assert len(masks_r) == comb(15, r)
        per_core_max = {}
        per_core_orbits = {}
        maximizers, a_ties, b_ties = [], [], []
        gmax = -1
        for label in sorted(per_core):
            d = per_core[label]
            vals, rep, osize = d["vals"], d["rep"], d["osize"]
            cmax = max(vals[m] for m in masks_r)
            per_core_max[label] = cmax
            gmax = max(gmax, cmax)
            seen_reps = set()
            norb = 0
            for m in masks_r:
                if rep[m] == m:
                    norb += 1
                if vals[m] == cmax and rep[m] not in seen_reps:
                    seen_reps.add(rep[m])
            per_core_orbits[label] = norb
        for label in sorted(per_core):
            d = per_core[label]
            vals, rep, osize, tmasks = d["vals"], d["rep"], d["osize"], d["tmasks"]
            done = set()
            for m in masks_r:
                v = vals[m]
                kinds = []
                if v == gmax:
                    kinds.append("max")
                if v == a_val[r]:
                    kinds.append("A")
                if r in b_val and v == b_val[r]:
                    kinds.append("B")
                if not kinds:
                    continue
                key = (label, rep[m])
                if key in done:
                    continue
                done.add(key)
                # direct weighted tree sum on this representative
                assert direct_tree_sum(tmasks, rep[m]) == v, (label, rep[m])
                entry = {"core": label, "rep": rep[m], "orbit_size": osize[m],
                         "value": v, "kinds": kinds}
                if "max" in kinds:
                    maximizers.append(entry)
                if "A" in kinds:
                    a_ties.append(entry)
                if "B" in kinds:
                    b_ties.append(entry)

        # Assert the complete b=1 classification for this row.
        assert per_core_max[0] == gmax
        assert all(per_core_max[label] < a_val[r]
                   for label in per_core if label != 0), r
        switching = r in B_MASKS
        expected_max = b_val[r] if switching else a_val[r]
        expected_rep = B_MASKS[r] if switching else A_MASKS[r]
        expected_orbit = (EXPECTED_B_ORBIT[r] if switching
                          else EXPECTED_A_ORBIT[r])
        assert gmax == expected_max, (r, gmax, expected_max)
        assert len(maximizers) == 1, (r, maximizers)
        best = maximizers[0]
        assert best["core"] == 0 and best["rep"] == expected_rep, (r, best)
        assert best["value"] == gmax, (r, best)
        assert best["orbit_size"] == expected_orbit, (r, best)
        assert best["kinds"] == (["max", "B"] if switching
                                 else ["max", "A"]), (r, best)
        assert len(a_ties) == 1, (r, a_ties)
        at = a_ties[0]
        assert at["core"] == 0 and at["rep"] == A_MASKS[r], (r, at)
        assert at["value"] == a_val[r], (r, at)
        assert at["orbit_size"] == EXPECTED_A_ORBIT[r], (r, at)
        assert at["kinds"] == (["A"] if switching else ["max", "A"]), (r, at)
        if switching:
            assert len(b_ties) == 1, (r, b_ties)
            bt = b_ties[0]
            assert bt["core"] == 0 and bt["rep"] == B_MASKS[r], (r, bt)
            assert bt["value"] == b_val[r], (r, bt)
            assert bt["orbit_size"] == EXPECTED_B_ORBIT[r], (r, bt)
            assert bt["kinds"] == ["max", "B"], (r, bt)
        else:
            assert not b_ties, (r, b_ties)

        max_masks = sum(e["orbit_size"] for e in maximizers)
        a_masks = sum(e["orbit_size"] for e in a_ties)
        print(f"r={r} m={15+r} A={a_val[r]} B={b_val.get(r)} max={gmax} "
              f"max-A={gmax-a_val[r]} maxOrbits={len(maximizers)} "
              f"maxMasks={max_masks} Aorbit={len(a_ties)} Amasks={a_masks} "
              f"Borbit={len(b_ties) if switching else '-'}", flush=True)
        for e in maximizers:
            print(f"  MAX core={e['core']} rep={e['rep']} "
                  f"orbit={e['orbit_size']} val={e['value']}", flush=True)
        for e in a_ties:
            if "max" not in e["kinds"]:
                print(f"  A-tie core={e['core']} rep={e['rep']} "
                      f"orbit={e['orbit_size']} val={e['value']}", flush=True)

    print("PASS: all 14 cores x 15 balanced mask sizes classified; "
          "unique maximizer orbit on the Petersen core in every row")


if __name__ == "__main__":
    main()
