"""Finite part of the fourth- and fifth-cutoff proof. Python 3.9+.

A state is (skipped_groups, violated_prescription, live_outputs).
See README.md for the induction which makes this a finite calculation.
"""
from functools import lru_cache


@lru_cache(maxsize=None)
def deletions(word, length):
    """Supports after deleting each position, including zeros."""
    return frozenset(tuple(x - (x > pos) for x in word if x != pos)
                     for pos in range(1, length + 1))


def groups(m, t, i):
    """The selected groups in column i, excluding compulsory omissions."""
    for prefix in ((), (1,), (2,), (1, 2)):
        if not prefix and i < t - 1:
            continue
        if prefix and i <= prefix[-1]:
            continue
        j = m - sum(prefix) - i
        if j > i:
            yield prefix + (i, j)


def violates(t, group, word):
    """None means a skipped group. We test rigidity only for t=4."""
    if t == 5:
        return False
    if len(group) == 2:
        return word is not None if group[0] == 3 else word != group
    if group[:2] == (1, 2) and len(group) == 3:
        return word != (1, 2)
    if len(group) == 3 and group[:2] in ((1, 3), (2, 3)):
        return word != group
    return False


def extend(states, group, m, t):
    n = m - t
    options = [(violates(t, group, w), deletions(w, n))
               for w in deletions(group, m) if len(w) >= 2 and w[-1] <= n]
    skip_bad = violates(t, group, None)
    result = set()
    for holes, bad, used in states:
        if holes == 0:
            result.add((1, bad or skip_bad, used))
        for wrong, outputs in options:
            if used.isdisjoint(outputs):
                result.add((holes, bad or wrong, used | outputs))
    return result


def retain(outputs, i, m):
    """Forget an output only if a future group cannot produce it."""
    return frozenset(y for y in outputs
                     if all(x <= 2 or i - 1 <= x <= m - i - 1 for x in y))


def signature(states, i, m):
    """Translate a separated frontier to the common alphabet."""
    if i < 9 or m - 2 * i < 6:
        raise ValueError("outside the separated range")

    def label(x):
        if x <= 2:
            return x
        if i - 1 <= x <= i:
            return x - i + 4
        if m - i - 5 <= x <= m - i - 1:
            return x - (m - i)
        raise ValueError((x, i, m))

    return frozenset((holes, bad, frozenset(tuple(map(label, y)) for y in used))
                     for holes, bad, used in states)


def scan(m, t):
    """Yield the complete frontier after each column."""
    states = {(0, False, frozenset())}
    for i in range(2, (m - 1) // 2 + 1):
        for group in groups(m, t, i):
            states = extend(states, group, m, t)
        states = {(holes, bad, retain(used, i, m)) for holes, bad, used in states}
        yield i, states


def prove(t):
    target = {(1, False)} if t == 4 else set()
    reference = None
    for m in range(9, 27):
        for i, states in scan(m, t):
            if i >= 9 and m - 2 * i >= 6:
                current = signature(states, i, m)
                if reference is None:
                    reference = current
                if current != reference or len(current) != len(states):
                    raise AssertionError(("unequal frontiers", t, m, i))
        flags = {(holes, bad) for holes, bad, used in states}
        if flags != target:
            raise AssertionError(("unexpected terminal flags", t, m, flags))
        if m in (24, 25):
            print(f"t={t}  m={m}  terminal states={len(states)}  flags={sorted(flags)}")
    if len(reference) != {4: 228, 5: 33}[t]:
        raise AssertionError(("unexpected size", t, len(reference)))
    print(f"t={t}  m=9..26 passed, fixed set of {len(reference)} states")


if __name__ == "__main__":
    prove(4)
    prove(5)
