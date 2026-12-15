"""Portable replay for the sharp seven-task clipping cap and its exceptions.

Run from any directory as a script with assertions enabled:

    python3 -B check.py

The checker uses only the Python standard library.  It verifies the pinned
data files in this directory, all 470,155,077 sorted six-prefixes at cap 81,
the exceptional prefix at caps 72 through 80, and the impossibility at 80.
"""
from pathlib import Path
from functools import lru_cache
from math import comb
import hashlib
import json

if not __debug__:
    raise SystemExit("enable assertions: do not run Python with -O")

HERE = Path(__file__).resolve().parent

PINS = {
    "direct81.json": "68aa47ed1abecfebf72f6b4b6e397bd64ce7f65316665bfdc3f623cf587aff6f",
    "extra78.json": "eee5b3b6a6a1d95c39188e5cbd11d607e937af4138e47849be9c7d1fd35caae4",
    "words72.json": "714859c7e0d671f4636bf0bed23f7ceca76ddaa9f49fceb054b0ba0eb557ea38",
}


def verify(q, L):
    assert 1 <= len(q) <= 6 and sorted(q) == q
    assert all(type(a) == int and 0 < a < 81 for a in q)
    assert [0] * len(q) in L[0]
    ties = [(q.index(a), q.index(a) + q.count(a))
            for a in set(q) if q.count(a) > 1]
    # Reverse induction: after k spare slots, test the next spare against layer k+1.
    nxt = None
    for layer in reversed(L):
        assert layer
        table = [[0] * a for a in q]
        for j, x in enumerate(layer):
            assert len(x) == len(q)
            bit = 1 << j
            for i, a in enumerate(x):
                assert type(a) == int and 0 <= a < q[i]
                table[i][a] |= bit
            assert all(x[l:r] == sorted(x[l:r]) for l, r in ties)
        for t in table:
            for a in range(1, len(t)):
                t[a] |= t[a - 1]
        for x in layer:
            y = [a + 1 for a in x]
            for i in range(len(q) + 1):
                z = y.copy()
                if i < len(q):
                    z[i] = 0
                if any(z[j] >= q[j] for j in range(len(q))):
                    continue
                for l, r in ties:
                    z[l:r] = sorted(z[l:r])
                T = table if i < len(q) else nxt
                assert T is not None
                live = T[0][z[0]]
                for j in range(1, len(q)):
                    live &= T[j][z[j]]
                assert live, (q, x, i)
        nxt = table


def gaps(w):
    assert isinstance(w, str) and set(w) == set("ABCDEFG")
    g = []
    for c in "ABCDEFG":
        g.append(1 + max(map(len, (w + w).split(c))))
    assert max(g) <= 81
    return sorted(g)


def classify(words, neg):
    # Bit j means record j is still applicable to this prefix.
    def table(rows, positive):
        return [[sum(1 << j for j, w in enumerate(rows)
                     if (w[i] <= b if positive else w[i] >= b))
                 for b in range(82)] for i in range(6)]
    W = table(words, True)
    N = table(neg, False)
    counts = [0, 0, 0]
    examples = []

    def visit(k, a, w, n):
        if w & W[5][a]:
            counts[0] += comb(81 - a + 6 - k, 6 - k)
        elif not w and (k == 6 and n or k < 6 and n & N[k][81]):
            counts[1] += comb(81 - a + 6 - k, 6 - k)
        elif k == 6:
            counts[2] += 1
            if len(examples) < 10:
                examples.append((a, w, n))
        else:
            for b in range(a, 82):
                visit(k + 1, b, w & W[k][b], n & N[k][b])

    visit(0, 1, (1 << len(words)) - 1, (1 << len(neg)) - 1)
    assert sum(counts) == comb(86, 6)
    print("positive negative missing", counts, sum(counts), examples, flush=True)
    return counts


q = (3, 5, 7, 7, 17)


@lru_cache(None)
def moves(x):
    y = tuple(a + 1 for a in x)
    out = []
    for i in range(6):
        z = y[:i] + (0,) + y[i + 1:] if i < 5 else y
        if all(a < b for a, b in zip(z, q)):
            out.append((i, z))
    return out


def reject(g):
    frontier = {(1, 1, 1, 1, 1): [(1, 0)]}
    for step in range(1, 2001):
        old = frontier
        nexts = {}
        for x, S in frontier.items():
            for i, z in moves(x):
                if i == 5:
                    if S[-1][1] + 1 < g:
                        nexts.setdefault(z, []).append((0, S[-1][1] + 1))
                    if S[0][0] + 1 < 53:
                        nexts.setdefault(z, []).append((S[0][0] + 1, 0))
                else:
                    for a, b in S:
                        if a + 1 < 53 and b + 1 < g:
                            nexts.setdefault(z, []).append((a + 1, b + 1))
        frontier = {}
        for x, T in nexts.items():
            best = g
            S = []
            for a, b in sorted(T):
                if b < best:
                    best = b
                    S.append((a, b))
            frontier[x] = S
        size = sum(map(len, frontier.values()))
        if not size:
            print("reject(%d): empty frontier at step %d" % (g, step), flush=True)
            return True
        if step == 300:
            snapshot = frontier
        if step > 300 and frontier == snapshot:
            print("periodic", g, 300, step, size)
            return False
        if old == frontier:
            print("fixed", g, step, size)
            return False
    raise RuntimeError("unresolved")


def main():
    print("sha256 check.py",
          hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), flush=True)
    for name, pin in PINS.items():
        got = hashlib.sha256((HERE / name).read_bytes()).hexdigest()
        print("sha256", name, got, flush=True)
        assert got == pin, (name, got, pin)

    data = json.loads((HERE / "direct81.json").read_text())
    extra78 = json.loads((HERE / "extra78.json").read_text())
    words72 = json.loads((HERE / "words72.json").read_text())
    assert isinstance(data, dict)
    assert set(data) == {"words", "extra80", "negative", "sharp"}
    assert all(isinstance(w, str) for w in data["words"])
    assert all(isinstance(w, str) for w in data["extra80"])
    assert isinstance(extra78, list) and all(isinstance(w, str) for w in extra78)
    assert isinstance(words72, list) and all(isinstance(w, str) for w in words72)
    assert len(data["words"]) == 407 and len(data["extra80"]) == 14
    assert len(extra78) == 39 and len(words72) == 37

    words = [gaps(w)[:6] for w in data["words"]]
    neg = []
    for p, L in data["negative"]:
        verify(p, L)
        neg.append(p + [81] * (6 - len(p)))
    print("words negatives states", len(words), len(neg),
          sum(len(s) for _, L in data["negative"] for s in L), flush=True)
    assert len(neg) == 379
    assert sum(len(L) for _, L in data["negative"]) == 2566
    assert sum(len(s) for _, L in data["negative"] for s in L) == 184843
    assert all(not all(a <= b for a, b in zip(w, p))
               for w in words for p in neg)
    counts = classify(words, neg)
    assert counts == [432357967, 37797110, 0], counts

    assert gaps(data["sharp"]) == [3, 5, 7, 7, 17, 53, 81]
    exception = [3, 5, 7, 7, 17, 53]

    base_gaps = [gaps(w) for w in data["words"]]
    extra80_gaps = [gaps(w) for w in data["extra80"]]
    extra78_gaps = [gaps(w) for w in extra78]
    words72_gaps = [gaps(w) for w in words72]
    assert all(g[-1] <= 72 for g in words72_gaps)

    at80 = [g[:6] for g in base_gaps + extra80_gaps if g[-1] <= 80]

    def fits(v, pool):
        return any(all(a <= b for a, b in zip(w, v)) for w in pool)

    assert [v for v in words if not fits(v, at80)] == [exception]
    for i in range(6):
        neighbor = exception.copy()
        neighbor[i] += 1
        assert fits(sorted(neighbor), at80)
    print("unique generator exception at 80", exception, flush=True)

    p0 = tuple(exception)
    faces = []
    for i in range(6):
        v = list(p0)
        v[i] += 1
        faces.append(tuple(sorted(v)))
    prefixes = sorted(set([tuple(g[:6]) for g in base_gaps] + faces))
    full = base_gaps + extra80_gaps + extra78_gaps + words72_gaps
    for K in range(72, 81):
        retained = [g[:6] for g in full if g[-1] <= K]
        if K in (72, 80):
            assert len(retained) == {72: 410, 80: 483}[K]
        missed = [list(v) for v in prefixes
                  if not any(all(a <= b for a, b in zip(w, v))
                             for w in retained)]
        assert missed == [list(p0)], (K, missed)
        print("cap", K, "retained words", len(retained),
              "uncovered", missed, flush=True)

    assert reject(80)
    print("PASS: cap-81 coverage, caps 72-80 exception checks, reject(80)",
          flush=True)


if __name__ == "__main__":
    main()
