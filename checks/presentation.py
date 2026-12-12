"""Recompute the four interactive examples using the data embedded in the slides."""
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
import json
import re

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

html = (Path(__file__).resolve().parents[1] / "presentation/index.html").read_text()


def read(pattern):
    return re.search(pattern, html).group(1)


# A failed path must contain exactly one failed link, otherwise a node is isolated.
# Reconstruct the core directly from disjoint pairs, without the project tables.
vertices = ["".join(v) for v in combinations("01234", 2)]
edges = [(a, b) for a, b in combinations(vertices, 2) if set(a).isdisjoint(b)]
masks = json.loads(read(r'class="pair">.\+(\[[\d,]+\])\.map'))
assert masks == [683, 603]
# Break A–D in both four-computer drawings. D reaches every vertex only in the loop.
small = re.findall(r"'([0-3]{2})'", read(r"const wires=ring\?(.+?);"))
assert len(small) == 8
for start in (0, 4):
    wires = small[start:start+4]
    assert wires[3] == '30'
    for broken in (False, True):
        seen = {'3'}
        for _ in range(3):
            for pair in wires[:3 if broken else 4]:
                if seen.intersection(pair):
                    seen.update(pair)
        assert len(seen) == (1 if start and broken else 4)
counts = json.loads(read(r"const coeff=(\[.*\]);"))
assert len(counts) == 2
for mask, expected in zip(masks, counts):
    lengths = [2 + ((mask >> i) & 1) for i in range(len(edges))]
    assert sum(lengths) == 36
    results = [0] * 7
    for k in range(7):
        for lost in combinations(range(15), k):
            components = {v: v for v in vertices}
            for i, (a, b) in enumerate(edges):
                if i not in lost and components[a] != components[b]:
                    old, new = components[b], components[a]
                    for v in vertices:
                        if components[v] == old:
                            components[v] = new
            if len(set(components.values())) == 1:
                results[k] += prod(lengths[i] for i in lost)
    assert results == expected

for percent in (24, 25):
    p = Fraction(percent, 100)
    first, second = [sum(n * p**k * (1-p)**(36-k) for k, n in enumerate(row))
                     for row in counts]
    assert first > second if percent == 24 else second > first

word = read(r"const word='([A-F]+)'")
assert len(word) == 36
for ch, limit in zip("ABCDEF", (3, 4, 5, 20, 22, 36)):
    times = [i for i, v in enumerate(word) if v == ch]
    assert max(b-a for a, b in zip(times, times[1:] + [times[0]+len(word)])) == limit


def outputs(s):
    return {s[:i]+s[i+1:] for i in range(len(s))}


def compatible(words):
    return all(outputs(a).isdisjoint(outputs(b)) for a, b in combinations(words, 2))


eligible = ["".join(bits) for bits in product("01", repeat=4)
            if sum(i for i, v in enumerate(bits, 1) if v == "1") <= 8]
shown = read(r"const words=\[([01',]+)\]").replace("'", "").split(",")
assert len(shown) == 3 and set(shown) <= set(eligible) and compatible(shown)
assert not any(compatible(c) for c in combinations(eligible, 4))

assert {v: [w for w in shown if v in outputs(w)] for v in outputs("1000")} == {
    "000": ["0000"], "100": ["1100"]}
examples = re.findall(r"'([0-6]{2}(?: [0-6]{2}){8,9})'", html)
assert sorted(len(x.split()) for x in examples) == [9, 10]
for example in examples:
    for a, b in combinations(example.split(), 2):
        assert any(2 <= abs(int(i)-int(j)) <= 5 for i, j in zip(a, b))
print("Verified both layouts and the switch interval, 36 slots, four-bit maximum and both pair codes.")
