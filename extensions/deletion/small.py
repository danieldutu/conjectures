"""Finite comparison via longest common subsequences, without extension groups.

Enumerate all maximum codes at the two cutoffs for n=4..12.
Uses a greedy colouring bound as in the repository's deletion search.
"""
from itertools import product


def lcs(x, y):
    row = [0] * (len(y) + 1)
    for a in x:
        previous = row
        row = [0]
        for j, b in enumerate(y, 1):
            row.append(previous[j - 1] + 1 if a == b else max(row[-1], previous[j]))
    return row[-1]


def position_sum(x):
    return sum(i for i, bit in enumerate(x, 1) if bit == "1")


def maximum_codes(n, t):
    words = sorted(("".join(x) for x in product("01", repeat=n)
                    if position_sum(x) <= n + t), key=position_sum)
    adj = [0] * len(words)
    for a, x in enumerate(words):
        for b in range(a):
            if lcs(x, words[b]) < n - 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
    order = sorted(range(len(words)), key=lambda a: -bin(adj[a]).count("1"))
    words = [words[a] for a in order]
    adj = [sum(1 << i for i, b in enumerate(order) if adj[a] & (1 << b))
           for a in order]

    def colour(mask):
        # Each successive independent set is a new colour. Every prefix
        # can therefore supply at most its final colour number to a clique.
        order = []
        number = 0
        while mask:
            available = mask
            number += 1
            while available:
                bit = available & -available
                v = bit.bit_length() - 1
                order.append((v, number))
                mask ^= bit
                available = (available ^ bit) & ~adj[v]
        return order

    best = 0
    families = []

    def search(prefix, mask):
        nonlocal best
        if not mask and len(prefix) >= best:
            if len(prefix) > best:
                families.clear()
                best = len(prefix)
            families.append(frozenset(words[v] for v in prefix))
        for v, bound in reversed(colour(mask)):
            if len(prefix) + bound < best:
                break
            mask ^= 1 << v
            search(prefix + (v,), mask & adj[v])

    search((), (1 << len(words)) - 1)
    if len(set(families)) != len(families):
        raise AssertionError("duplicate solution")
    for code in families:
        seen = set()
        for x in code:
            outputs = {x[:j] + x[j + 1:] for j in range(n)}
            if seen & outputs:
                raise AssertionError("collision")
            seen.update(outputs)
    return best, families


def q(m):
    counts = [1] + [0] * m
    for part in range(1, m + 1):
        for i in range(m, part - 1, -1):
            counts[i] += counts[i - part]
    return counts[m]


def prediction(n, t):
    layer = {"".join(x) for x in product("01", repeat=n) if position_sum(x) == n + t}
    options = [layer]
    for h in range(4, n):
        if h * (h + 1) // 2 == n + t - 1:
            old = ("1" * (h - 1) + "01").ljust(n, "0")
            new = ("1" * h).ljust(n, "0")
            options.append((layer - {old}) | {new})
    supplements = [("0", "11"), ("001", "11")]
    if t == 5:
        supplements.extend([("0001", "11"), ("0", "101"), ("0001", "101")])
    return {frozenset(c | {x.ljust(n, "0"), y.ljust(n, "0")})
            for c in options for x, y in supplements}


if __name__ == "__main__":
    print("n t size total normalized")
    for n in range(4, 13):
        for t in (4, 5):
            best, codes = maximum_codes(n, t)
            if best != q(n + t) - {4: 3, 5: 5}[t]:
                raise AssertionError((n, t, best))
            if n >= {4: 5, 5: 7}[t] and set(codes) != prediction(n, t):
                raise AssertionError(("family disagreement", n, t))
            print(n, t, best, len(codes), sum("0" * n in code for code in codes))
