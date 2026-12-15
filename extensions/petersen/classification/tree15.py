"""Petersen unbalanced spanning-tree bound for m=15..29.

Python 3.9+, standard library only.  Run with assertions enabled:

    python3 -B tree15.py

Reads small_rivals.json from this directory and writes no files.

For total edge length m=15+r (0<=r<=14) and any unbalanced nonnegative
integer length vector y on the 15 Petersen edges,

    sum_i (y_i - m/15)^2
      = r(15-r)/15 + sum_i (y_i-1)(y_i-2) >= r(15-r)/15 + 2 =: U.

Let t=m/15 and choose a positive rational a<t with 300 a^2 <= U.  The
cycle-space determinant bound for the Petersen graph gives

    C6(Petersen, y) <= 2000 (t + 5a)(t - a)^5,

with value zero when the compressed length matrix is singular.  Taking
a to be the largest four-decimal rational below sqrt(U/300) and checking
the strict inequality against C6(A_m) at every m=15..29 certifies that
every unbalanced Petersen vector is strictly below the balanced
placement A_m used in balanced.py and small.py.

The Petersen edge order and A masks come from small_rivals.json; the A
counts are recomputed here from the 2000 connected six-edge deletions.
"""
if not __debug__:
    raise SystemExit("Assertions required: run with python3 -B (no -O).")

import json
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path

DATA_PATH = Path(__file__).resolve().with_name("small_rivals.json")
SCALE = 10000


def connected_without(edges, fail_mask):
    nbr = [[] for _ in range(10)]
    for i, (u, v) in enumerate(edges):
        if not (fail_mask >> i) & 1:
            nbr[u].append(v)
            nbr[v].append(u)
    seen = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in nbr[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == 10


def validate_petersen(edges):
    assert len(edges) == 15
    degree = [0] * 10
    seen = set()
    for u, v in edges:
        assert 0 <= u < v < 10 and (u, v) not in seen
        seen.add((u, v))
        degree[u] += 1
        degree[v] += 1
    assert degree == [3] * 10
    assert connected_without(edges, 0)


def connected_six_deletions(edges):
    masks = []
    for combo in combinations(range(15), 6):
        fail_mask = 0
        for i in combo:
            fail_mask |= 1 << i
        if connected_without(edges, fail_mask):
            masks.append(fail_mask)
    return masks


def c6_at_mask(survivors, mask):
    lengths = [1 + ((mask >> i) & 1) for i in range(15)]
    total = 0
    for fail_mask in survivors:
        prod = 1
        for i in range(15):
            if (fail_mask >> i) & 1:
                prod *= lengths[i]
        total += prod
    return total


def main():
    raw = json.loads(DATA_PATH.read_text())
    assert raw.get("format") == 1
    edges = [(int(u), int(v)) for u, v in raw["petersen"]["edges"]]
    validate_petersen(edges)
    survivors = connected_six_deletions(edges)
    assert len(survivors) == raw["petersen"]["cotrees"] == 2000
    a_masks = [int(x) for x in raw["petersen"]["A_masks"]]
    assert len(a_masks) == 15
    expected_c6a = raw["petersen"]["C6A"]
    c6a = []
    for r, mask in enumerate(a_masks):
        m = 15 + r
        assert 0 <= mask < 1 << 15 and bin(mask).count("1") == r
        assert sum(1 + ((mask >> i) & 1) for i in range(15)) == m
        count = c6_at_mask(survivors, mask)
        assert count == int(expected_c6a[str(m)])
        c6a.append(count)

    for r in range(15):
        m = 15 + r
        t = Fraction(m, 15)
        u = 2 + Fraction(r * (15 - r), 15)
        k = isqrt(int(Fraction(SCALE * SCALE) * u / 300))
        a = Fraction(k, SCALE)
        next_a = Fraction(k + 1, SCALE)
        assert 0 < a < t
        assert 300 * a * a <= u < 300 * next_a * next_a
        bound = 2000 * (t + 5 * a) * (t - a) ** 5
        assert bound < c6a[r], (m, bound, c6a[r])
        margin = c6a[r] - bound
        print("m=%2d r=%2d a=%s C6(A)=%6d margin=%.6f"
              % (m, r, a, c6a[r], float(margin)), flush=True)
    print("PASS: every unbalanced Petersen length vector at m=15..29 "
          "has C6 strictly below C6(A_m)")


if __name__ == "__main__":
    main()
