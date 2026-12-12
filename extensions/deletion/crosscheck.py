"""Cross-check selected finite calculations with literal strings and backtracking.

No column recursion, state merging, or forgetting outputs in the search.
The only import from columns is for the comparison at the end.
"""
from itertools import combinations, product


def supports(x):
    return tuple(i for i, bit in enumerate(x, 1) if bit == "1")


def cut(x):
    return {x[:j] + x[j + 1:] for j in range(len(x))}


def enumerate_choices(m, t, stop=None):
    """Enumerate all compatible representatives with at most one omission."""
    n = m - t
    options = {}
    for weight in (2, 3, 4):
        for g in combinations(range(1, m + 1), weight):
            if sum(g) != m or any(a > 2 for a in g[:-2]):
                continue
            if weight == 2 and g[0] <= t - 2:
                continue
            if stop is not None and g[-2] > stop:
                continue
            x = "".join("1" if p in g else "0" for p in range(1, m + 1))
            options[g] = [(supports(y), cut(y[:n])) for y in cut(x)
                          if y.count("1") >= 2 and "1" not in y[n:]]

    wanted = {(3, m - 3): None, (1, 2, m - 3): (1, 2),
              (1, 3, m - 4): (1, 3, m - 4), (2, 3, m - 5): (2, 3, m - 5)}
    for g in options:
        if len(g) == 2 and g[0] >= 4:
            wanted[g] = g

    def visit(todo, chosen, used, skipped):
        if not todo:
            bad = t == 4 and any(chosen[g] != w for g, w in wanted.items())
            yield skipped, bad, used
            return
        g = min(todo, key=lambda a: len(todo[a]))
        rest = {a: opts for a, opts in todo.items() if a != g}
        if not skipped:
            yield from visit(rest, {**chosen, g: None}, used, 1)
        for word, mask in todo[g]:
            reduced = {a: [(w, b) for w, b in opts if b.isdisjoint(mask)]
                       for a, opts in rest.items()}
            if sum(not opts for opts in reduced.values()) <= 1 - skipped:
                yield from visit(reduced, {**chosen, g: word}, used | mask, skipped)

    yield from visit(options, {}, set(), 0)


def direct_frontier(t, i):
    """At m=26 keep precisely those outputs using the nine named positions."""
    names = {1: 1, 2: 2, i - 1: 3, i: 4}
    names.update({26 - i - d: -d for d in range(1, 6)})
    result = set()
    for skipped, bad, used in enumerate_choices(26, t, i):
        live = set()
        for x in used:
            indices = supports(x)
            if set(indices) <= names.keys():
                live.add(tuple(names[p] for p in indices))
        result.add((skipped, bad, frozenset(live)))
    return result


def length_four():
    """Exhaust all nonempty subsets of the admissible length-four words."""
    words = ["".join(w) for w in product("01", repeat=4) if sum(supports(w)) <= 8]
    balls = {x: cut(x) for x in words}
    best = []
    for size in range(1, len(words) + 1):
        for family in combinations(words, size):
            if all(balls[a].isdisjoint(balls[b]) for a, b in combinations(family, 2)):
                if not best or size > len(best[0]):
                    best.clear()
                best.append(family)
    normalized = [c for c in best if "0000" in c]
    counts = len(best[0]), len(best), len(normalized)
    if counts != (3, 16, 9):
        raise AssertionError(counts)
    print("n=4  maximum size=3, 16 codes, 9 normalized")
    for code in normalized:
        print(" ", *code)


def main():
    length_four()
    for t in (4, 5):
        for m in range(9, 27):
            flags = {(h, b) for h, b, _ in enumerate_choices(m, t)}
            if flags != ({(1, False)} if t == 4 else set()):
                raise AssertionError((t, m, flags))
        print(f"t={t}  direct terminal checks m=9..26 passed")
        import columns
        for i, states in columns.scan(26, t):
            if i in (9, 10):
                other = direct_frontier(t, i)
                if other != columns.signature(states, i, 26):
                    raise AssertionError(("frontier disagreement", t, i))
                print(f"t={t}  m=26  i={i}  matched {len(other)} states")


if __name__ == "__main__":
    main()
