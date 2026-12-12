"""Check the stronger pinwheel classification on every sorted tail through 36.

Only the maximal rejected triples need graph search. Any clipped tail
beyond 36 is covered by the separate wildcard argument or written proof.
"""
from itertools import combinations_with_replacement
from pathlib import Path
from segments import bfs, word_to

FRONT = ((14, 28, 28), (20, 22, 36), (22, 22, 22))
STATES = ((1, 3, 2), (2, 1, 3))


def dominates(a, b):
    return all(x >= y for x, y in zip(a, b))


def costs():
    for start in STATES:
        tree = bfs(start)
        yield tuple(len(word_to(tree, tuple(x - 1 for x in end))) + 1
                    for end in STATES)


def feasible(periods, distances):
    """A directed cycle is necessary and sufficient in the compressed graph.

    A tail step costs d real slots. Its selected task may reach its deadline
    exactly, while every other task has to survive at least one more slot.
    Starting at zero underestimates all ages. A cycle erases that advantage
    since every finite-period task must be served on the cycle.
    """
    active, done = set(), set()

    def visit(node):
        if node in active:
            return True
        if node in done:
            return False
        active.add(node)
        state, ages = node
        for end, d in enumerate(distances[state]):
            new = tuple(a + d for a in ages)
            for task in range(3):
                if all(a <= p if i == task else a < p
                       for i, (a, p) in enumerate(zip(new, periods))):
                    nxt = new[:task] + (0,) + new[task + 1:]
                    if visit((end, nxt)):
                        return True
        active.remove(node)
        done.add(node)
        return False

    return any(visit((state, (0, 0, 0))) for state in range(2))


def main():
    proof = Path(__file__).resolve().parents[1] / 'notes' / 'pinwheel-proof.md'
    words = proof.read_text().split('```text\n')[1].split('\n```')[0].splitlines()
    assert len(words) == len(FRONT)
    for word, tail in zip(words, FRONT):
        assert set(word) == set('ABCDEF')
        gaps = tuple(max((word + word).index(c, i+1) - i
                         for i, t in enumerate(word) if t == c) for c in 'ABCDEF')
        assert gaps == (3, 4, 5) + tail
    distances = tuple(costs())
    assert distances == ((8, 6), (8, 8))
    rejected = []
    total = 0
    for triple in reversed(list(combinations_with_replacement(range(5, 37), 3))):
        total += 1
        if any(dominates(triple, t) for t in FRONT):
            continue
        if any(dominates(t, triple) for t in rejected):
            continue
        assert not feasible(triple, distances), triple
        rejected.append(triple)
    print(total, 'sorted tails checked. Maximal rejected triples:', rejected)


if __name__ == '__main__':
    main()
