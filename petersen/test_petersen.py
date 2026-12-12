import itertools
import json
import os
import sys
import unittest
from fractions import Fraction
from math import comb

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import search  # noqa: E402


def mask_of(edges):
    m = 0
    for e in edges:
        m |= 1 << e
    return m


def det_fraction(matrix):
    n = len(matrix)
    a = [[Fraction(x) for x in row] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if a[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            a[col], a[piv] = a[piv], a[col]
            det = -det
        det *= a[col][col]
        pivval = a[col][col]
        for r in range(col + 1, n):
            factor = a[r][col] / pivval
            if factor:
                for c in range(col, n):
                    a[r][c] -= factor * a[col][c]
    return det


def subdivision_edges(lmask, b):
    """Edges of the subdivision: base vertices 0..9, internal vertices after."""
    edges = []
    nxt = 10
    for ei, (u, w) in enumerate(search.EDGES):
        length = b + (1 if (lmask >> ei) & 1 else 0)
        prev = u
        for _ in range(length - 1):
            edges.append((prev, nxt))
            prev = nxt
            nxt += 1
        edges.append((prev, w))
    return edges, nxt


def connected_vertices(nverts, edges):
    adj = [[] for _ in range(nverts)]
    for u, w in edges:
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
    return len(seen) == nverts


class TestGraphAndTrees(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.conn = search.connected_fs_by_k(6)

    def test_graph_constants(self):
        self.assertEqual(len(search.VERTICES), 10)
        self.assertEqual(len(search.EDGES), 15)
        for u, w in search.EDGES:
            self.assertTrue(set(search.VERTICES[u]).isdisjoint(search.VERTICES[w]))

    def test_connected_counts_and_spanning_trees(self):
        counts = [len(x) for x in self.conn]
        self.assertEqual(counts[0], 1)
        self.assertEqual(counts[1], 15)
        self.assertEqual(counts[2], 105)  # 3-edge-connected: every pair works
        self.assertEqual(counts[6], 2000)

    def test_alternate_pentagon_spokes_pentagram_counts(self):
        # Outer pentagon 0-1-2-3-4-0, inner pentagram 5-7-9-6-8-5, spokes i-(i+5).
        edges = []
        for i in range(5):
            edges.append((i, (i + 1) % 5))
            edges.append((i, i + 5))
        inner = [5, 7, 9, 6, 8]
        for i in range(5):
            edges.append((inner[i], inner[(i + 1) % 5]))
        self.assertEqual(len(set(edges)), 15)

        def conn(fmask):
            adj = [[] for _ in range(10)]
            for ei, (u, w) in enumerate(edges):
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

        counts = []
        for k in range(7):
            cnt = 0
            for combo in itertools.combinations(range(15), k):
                m = 0
                for e in combo:
                    m |= 1 << e
                if conn(m):
                    cnt += 1
            counts.append(cnt)
        self.assertEqual(counts, [1, 15, 105, 445, 1230, 2172, 2000])

    def test_laplacian_cofactor_is_2000(self):
        lap = [[0] * 10 for _ in range(10)]
        for u, w in search.EDGES:
            lap[u][u] += 1
            lap[w][w] += 1
            lap[u][w] -= 1
            lap[w][u] -= 1
        minor = [row[:9] for row in lap[:9]]
        self.assertEqual(det_fraction(minor), Fraction(2000))


class TestOrbits(unittest.TestCase):
    def test_orbit_sizes_sum_to_binom(self):
        for r in range(16):
            reps = search.orbit_representatives(r)
            self.assertEqual(sum(x["orbit_size"] for x in reps), comb(15, r),
                             "r=%d" % r)
            for rep in reps:
                self.assertEqual(search.popcount(rep["mask"]), r)

    def test_transform_tables_match_direct(self):
        sample = list(range(0, 1 << 15, 97)) + [0, 1, 0x7FFF]
        for mask in sample:
            canon, _size = search.canonical_and_size(mask)
            direct = min(search.transform_mask(mask, emap)
                         for emap in search.EDGE_PERMS)
            self.assertEqual(canon, direct)

    def test_n_table_invariant_under_permutations(self):
        conn = search.connected_fs_by_k(6)
        for mask in (mask_of([0, 5]), mask_of([0, 4, 9, 13]), mask_of([1, 2, 6, 8, 11])):
            base = search.n_table(mask, conn)
            for pi in (0, 1, 2, 17, 42, 119):
                other = search.transform_mask(mask, search.EDGE_PERMS[pi])
                self.assertEqual(search.n_table(other, conn), base)


class TestDirectSubdivision(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.conn = search.connected_fs_by_k(6)

    def direct_counts(self, lmask, b, kmax=6):
        edges, nverts = subdivision_edges(lmask, b)
        counts = []
        for k in range(kmax + 1):
            cnt = 0
            for combo in itertools.combinations(range(len(edges)), k):
                drop = set(combo)
                kept = [e for i, e in enumerate(edges) if i not in drop]
                if connected_vertices(nverts, kept):
                    cnt += 1
            counts.append(cnt)
        return counts

    def test_direct_small_examples_b1(self):
        for edges_l in ([0, 5], [0, 4, 9]):
            lmask = mask_of(edges_l)
            n = search.n_table(lmask, self.conn)
            expected = [search.eval_ck(n[k], k, 1) for k in range(7)]
            self.assertEqual(self.direct_counts(lmask, 1), expected)

    def test_direct_k7_is_zero_b1(self):
        lmask = mask_of([0, 5])
        self.assertEqual(self.direct_counts(lmask, 1, kmax=7)[7], 0)

    def test_eval_poly_matches_formula(self):
        for mask in (0, mask_of([0, 5, 9]), mask_of([1, 3, 6, 10, 14])):
            n = search.n_table(mask, self.conn)
            polys = search.poly_from_n(n)
            for k in range(7):
                for b in (1, 2, 3, 7):
                    self.assertEqual(search.eval_poly(polys[k], b),
                                     search.eval_ck(n[k], k, b))

    def test_k_le_2_placement_independent(self):
        r = 4
        reps = search.orbit_representatives(r)
        vals = []
        for rep in reps:
            n = search.n_table(rep["mask"], self.conn)
            vals.append([search.eval_ck(n[k], k, 3) for k in range(3)])
        for v in vals[1:]:
            self.assertEqual(v, vals[0])


class TestLabelledR5(unittest.TestCase):
    def test_labelled_r5_k3_b1_maximizers_form_one_orbit(self):
        conn = search.connected_fs_by_k(3)
        f3 = conn[3]
        pop = search.POP15
        best = -1
        attaining = []
        for combo in itertools.combinations(range(15), 5):
            lmask = mask_of(combo)
            val = 0
            for f in f3:
                val += 1 << pop[f & lmask]  # b=1: 2^j
            if val > best:
                best = val
                attaining = [lmask]
            elif val == best:
                attaining.append(lmask)
        self.assertEqual(best, 1030)
        rival = 5393  # mask of the k=3, b=1 rival orbit for r=5 in results.json
        orbit = {search.transform_mask(rival, emap)
                 for emap in search.EDGE_PERMS}
        self.assertEqual(set(attaining), orbit)


class TestPolynomialDominance(unittest.TestCase):
    def test_cases(self):
        # (b-1)(b-2) = b^2-3b+2 >=0 for integer b>=1, via Cauchy scan.
        ok, wb, _ = search.dominates_all_b([2, -3, 1])
        self.assertTrue(ok)
        # -b+2 <0 at b=3.
        ok, wb, _ = search.dominates_all_b([2, -1])
        self.assertFalse(ok)
        self.assertEqual(wb, 3)
        # constant -5
        ok, wb, _ = search.dominates_all_b([-5])
        self.assertFalse(ok)
        self.assertEqual(wb, 1)
        # b-1: shifted coefficients [0,1]
        ok, wb, _ = search.dominates_all_b([-1, 1])
        self.assertTrue(ok)
        # zero polynomial
        ok, wb, _ = search.dominates_all_b([0, 0])
        self.assertTrue(ok)

    def test_shifted(self):
        self.assertEqual(search.shifted_coeffs([-1, 1]), [0, 1])
        self.assertEqual(search.shifted_coeffs([0, 0, 1]), [1, 2, 1])


class TestClassificationSamples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.conn = search.connected_fs_by_k(6)

    def test_r8_universal_r5_not(self):
        res8 = search.classify_r(8, self.conn)
        self.assertTrue(res8["universal"])
        self.assertEqual(len(res8["winners"]), 1)
        res5 = search.classify_r(5, self.conn)
        self.assertFalse(res5["universal"])
        self.assertEqual(res5["survivors"], [])
        self.assertEqual(len(res5["obstructions"]), res5["num_orbits"])
        by_mask = {rep["mask"]: rep["n"] for rep in res5["reps"]}
        for ob in res5["obstructions"]:
            v = search.eval_ck(by_mask[ob["mask"]][ob["k"]], ob["k"], ob["b"])
            rv = search.eval_ck(by_mask[ob["rival_mask"]][ob["k"]], ob["k"], ob["b"])
            self.assertEqual(v, ob["value"])
            self.assertEqual(rv, ob["rival_value"])
            self.assertLess(v, rv)


RESULTS_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "results.json")


@unittest.skipUnless(os.path.exists(RESULTS_PATH), "results.json not generated")
class TestResultsFile(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with open(RESULTS_PATH) as fh:
            cls.data = json.load(fh)

    def test_universal_pattern(self):
        got = {x["r"]: x["universal"] for x in self.data["per_r"]}
        expected = {r: r not in (5, 6, 7, 9) for r in range(16)}
        self.assertEqual(got, expected)

    def test_winners_shifted_dominance_and_obstructions(self):
        for x in self.data["per_r"]:
            by_mask = {rep["mask"]: rep for rep in x["reps"]}
            self.assertEqual(x["orbit_sizes_sum"], comb(15, x["r"]))
            if x["universal"]:
                for w in x["winners"]:
                    rep = x["reps"][w]
                    wpolys = search.poly_from_n(rep["n"])
                    for other in x["reps"]:
                        if other["mask"] == rep["mask"]:
                            continue
                        opolys = search.poly_from_n(other["n"])
                        for k in range(7):
                            diff = search.sub_poly(wpolys[k], opolys[k])
                            sh = search.shifted_coeffs(diff)
                            self.assertTrue(all(c >= 0 for c in sh),
                                            (x["r"], w, other["mask"], k, diff))
                self.assertEqual(x["obstructions"], [])
            else:
                self.assertEqual(len(x["obstructions"]), x["num_orbits"])
                seen = set()
                for ob in x["obstructions"]:
                    seen.add(ob["orbit"])
                    v = search.eval_ck(by_mask[ob["mask"]]["n"][ob["k"]],
                                       ob["k"], ob["b"])
                    rv = search.eval_ck(by_mask[ob["rival_mask"]]["n"][ob["k"]],
                                        ob["k"], ob["b"])
                    self.assertEqual((v, rv), (ob["value"], ob["rival_value"]))
                    self.assertLess(v, rv)
                self.assertEqual(seen, set(range(x["num_orbits"])))


if __name__ == "__main__":
    unittest.main()
