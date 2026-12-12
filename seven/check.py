"""Reproduce the finite seven-cycle checks offline. No external packages."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

B = (1000, 802, 357, 0, 0, 357, 802)
BEST = (
    835120272979811496416987414598284593799610019430656,
    844922324243329229791816869598606150176240096184422794601490881395746406609119923976052992289924832199,
)
PUBLISHED_CODE_SCORE = (
    1428937270788077569809034108009760161810024382829366693629851609728293024517270614242712237676158811355273848616266918811495386795465280319269210226323883995087743600955667688616003388898467940194785096854280189222718600837857943405132042487245719073325640
)


def constants():
    low, high = Fraction(900968, 10**6), Fraction(900969, 10**6)
    def f(t):
        return 8*t**3 - 4*t**2 - 4*t + 1
    assert f(low) < 0 < f(high)
    for t in (low, high):
        u = 2*t*t - 1
        for b, a in zip(B[1:3], (u, 2*u*u-1)):
            assert 1000*(t+a) <= b*(1+t) <= 1001*(t+a)
    assert 1570*(1+low) < 3313*low
    h = high/(1+high)
    assert 7*h < Fraction(83, 25) and 1001*7*h*h < 1575
    assert 83*1547**96*1575**32 < 25*1570**128
    assert all(value <= 1547**(16*n) for n, value in
               [(1, BEST[0]), (2, BEST[1]), (5, PUBLISHED_CODE_SCORE)])
    assert 1000 + 2*357 > 1570
    assert BEST[1] > BEST[0]**2


def separated(x, y):
    return any((i-j) % 7 in (2, 3, 4, 5) for i, j in zip(x, y))


def walks(words):
    rows = []
    for x in words:
        row = []
        for j, y in enumerate(words):
            weight = prod(B[i-k] for i, k in zip(x, y))
            if weight:
                row.append((j, weight))
        rows.append(row)
    v = [1]*len(rows)
    for _ in range(16):
        v = [sum(w*v[j] for j, w in row) for row in rows]
        yield max(v)


def small(n):
    # Include or exclude the next available point, testing saturation at leaves.
    points = list(product(range(7), repeat=n))
    blocked = [sum(1 << j for j, y in enumerate(points) if not separated(x, y))
               for x in points]
    full = (1 << len(points)) - 1

    def visit(code, available, covered):
        if covered == full:
            yield code
        while available:
            bit = available & -available
            available -= bit
            i = bit.bit_length()-1
            yield from visit(code+[points[i]], available & ~blocked[i], covered | blocked[i])

    return visit([points[0]], full ^ blocked[0], blocked[0])


def samples():
    # Keep a pool of allowed points as a bit set. Every extension is maximal.
    rng = Random(716)
    points = list(product(range(7), repeat=3))
    allowed = [sum(1 << j for j, y in enumerate(points) if separated(x, y))
               for x in points]
    seed = ("00", "02", "14", "20", "22", "34", "41", "46", "53", "65")
    best = [int(w, 7)*7 + j for w in seed for j in (0, 2, 5)]
    score = 0
    seen = set()
    for attempt in range(5000):
        chosen = best.copy() if not attempt else []
        if attempt % 4:
            chosen = rng.sample(best, rng.randrange(5, len(best)-1))
        available = (1 << len(points))-1
        for i in chosen:
            available &= allowed[i]
        while available:
            mask = available
            for _ in range(rng.randrange(bin(mask).count("1"))):
                mask &= mask-1
            i = (mask & -mask).bit_length()-1
            chosen.append(i)
            available &= allowed[i]
        key = tuple(sorted(chosen))
        if key in seen:
            continue
        seen.add(key)
        code = [points[j] for j in key]
        assert all(separated(x, y) for x, y in combinations(code, 2))
        value = list(walks(code))[-1]
        assert value <= 1547**48, (code, value)
        if value > score:
            best, score = chosen, value
        if len(seen) == 1000:
            return score, [points[i] for i in sorted(best)]
    raise AssertionError("insufficient distinct codes")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    constants()
    for n in (1, 2):
        peak = [0]*16
        for count, code in enumerate(small(n), 1):
            peak = list(map(max, peak, walks(code)))
        assert count == (3, 15113)[n-1]
        assert peak[-1] == BEST[n-1]
        assert [k for k, s in enumerate(peak, 1) if s > 1570**(k*n)] == [1, 2, 3, 4]
        print(n, count, peak[-1])
    witness = [tuple(map(int, x)) for x in "00 02 14 20 22 34 41 46 53 65".split()]
    assert all(separated(x, y) for x, y in combinations(witness, 2))
    assert list(walks(witness))[-1] == BEST[1]
    score, code = samples()
    assert score == BEST[0]*BEST[1]
    print(3, 'sample', score, ''.join(''.join(map(str, w))+' ' for w in code))
    raw = Path(__file__).with_name("R367.txt").read_bytes()
    assert sha256(raw).hexdigest() == "a7efadd8b282ea969b1e3f8d0df55f4af9f74a821f43b66d783e73049ac96bf0"
    code = [tuple(map(int, row.split())) for row in raw.splitlines()]
    assert len(code) == 367 and all(len(w) == 5 and set(w) <= set(range(7)) for w in code)
    assert all(separated(x, y) for x, y in combinations(code, 2))
    assert list(walks(code))[-1] == PUBLISHED_CODE_SCORE < 1570**80
    print("All checks passed for n=1,2, a 1000-code sample at n=3 and R367 at n=5.")


if __name__ == "__main__":
    main()
