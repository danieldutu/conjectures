#!/usr/bin/env python3
"""Certify fixed-b leaders for r=5,6,7,9 from petersen/results.json.
C_k(b) = sum_j n[k][j] b^(k-j) (b+1)^j.  shift(diff,base) = coeffs in t=b-base:
all >=0 proves diff>=0 for b>=base; constant = diff(base), so >0 there gives
strictness for all b>=base.  Exact integers only.  Leader per r = unique
argmax C4 at b=1 (mask pinned as guard), also attaining C3 max at b=1.
Vs every rival: C4 strict, C3 weak, all b>=1 (base 1).  r=6,9: one rival
beats leader C6 all b>=1.  r=5,7: one rival beats leader C6 at b=1 only,
but leader wins every k for all b>=2 (base 2; strict k>=3 vs that rival).
Run: python3 -B checks/fixed_base.py
"""
import json
from math import comb
from pathlib import Path

RS = (5, 6, 7, 9)
LEADER = {5: 5393, 6: 683, 7: 747, 9: 6043}
C6_RIVAL = {5: 651, 6: 603, 7: 731, 9: 1759}


def poly(n, k):
    c = [0] * (k + 1)
    for j, cnt in enumerate(n[k]):
        for t in range(j + 1):
            c[k - j + t] += cnt * comb(j, t)
    return c


def shift(c, base):
    return [sum(c[i] * comb(i, t) * base ** (i - t) for i in range(t, len(c)))
            for t in range(len(c))]


def sub(a, b):
    return [x - y for x, y in zip(a, b)]


def main():
    path = Path(__file__).resolve().parent.parent / "petersen" / "results.json"
    by_r = {e["r"]: e for e in json.loads(path.read_text())["per_r"]}
    for r in RS:
        reps = by_r[r]["reps"]
        masks = [rep["mask"] for rep in reps]
        polys = [[poly(rep["n"], k) for k in range(7)] for rep in reps]
        val1 = [[shift(p, 1)[0] for p in row] for row in polys]
        top4 = [i for i in range(len(reps)) if val1[i][4] == max(v[4] for v in val1)]
        assert len(top4) == 1 and masks[top4[0]] == LEADER[r], (r, top4)
        li = top4[0]
        leaders3 = [masks[i] for i in range(len(reps))
                    if val1[i][3] == max(v[3] for v in val1)]
        assert masks[li] in leaders3, (r, leaders3)
        for k in (3, 4):
            min_const = None
            for i in range(len(reps)):
                if i == li:
                    continue
                sh = shift(sub(polys[li][k], polys[i][k]), 1)
                assert all(x >= 0 for x in sh), (r, k, masks[i], sh)
                assert k == 3 or sh[0] > 0, (r, masks[i], sh)
                min_const = sh[0] if min_const is None else min(min_const, sh[0])
            print("r=%d leader=%d C%d: base1 shift>=0 vs all %d rivals; "
                  "min b=1 const=%d; C3 leaders at b=1=%s"
                  % (r, masks[li], k, len(reps) - 1, min_const, leaders3))
        if r in (6, 9):
            goods = []
            for i in range(len(reps)):
                if i != li:
                    sh = shift(sub(polys[i][6], polys[li][6]), 1)
                    if sh[0] > 0 and all(x >= 0 for x in sh):
                        goods.append((masks[i], sh))
            assert [g[0] for g in goods] == [C6_RIVAL[r]], (r, goods)
            print("r=%d C6: rival=%d beats leader strictly all b>=1; "
                  "rival-leader base1 shift=%s" % (r, goods[0][0], goods[0][1]))
        else:
            top6 = [i for i in range(len(reps)) if val1[i][6] == max(v[6] for v in val1)]
            assert len(top6) == 1 and masks[top6[0]] == C6_RIVAL[r], (r, top6)
            ri = top6[0]
            sh1 = shift(sub(polys[li][6], polys[ri][6]), 1)
            assert sh1[0] < 0, (r, sh1)
            exc = [(k, masks[i]) for k in range(7) for i in range(len(reps))
                   if val1[i][k] > val1[li][k]]
            assert exc == [(6, C6_RIVAL[r])], (r, exc)
            for k in range(7):
                sh = shift(sub(polys[li][k], polys[ri][k]), 2)
                assert all(x >= 0 for x in sh) and (k < 3 or sh[0] > 0), (r, k, sh)
                for i in range(len(reps)):
                    if i != li:
                        sh = shift(sub(polys[li][k], polys[i][k]), 2)
                        assert all(x >= 0 for x in sh), (r, k, masks[i], sh)
            sh2 = shift(sub(polys[li][6], polys[ri][6]), 2)
            print("r=%d C6: rival=%d beats leader at b=1 only (exceptions=%s); "
                  "leader-rival C6 base1=%s base2=%s; leader wins every k vs "
                  "this rival (strict k>=3) and every rival for all b>=2"
                  % (r, masks[ri], exc, sh1, sh2))
    print("all checks passed: C4 strict, C3 weak, all b>=1 (r=5,6,7,9)")


if __name__ == "__main__":
    main()
