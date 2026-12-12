"""Finite cross-check of the two-cost lemma by an elapsed-time state graph."""
import re
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from ages import components


def feasible(periods, short, long):
    """Start at either state with all tail ages underestimated by zero.

    A task served at the next slot may hit its deadline there. Every other
    task must retain positive slack. A directed cycle serves every task,
    removing the advantage of zero initialization.
    """
    graph = {}
    todo = [(s, (0, 0, 0)) for s in 'XY']
    while todo:
        node = todo.pop()
        if node in graph:
            continue
        src, age = node
        graph[node] = []
        for dst in 'XY':
            cost = short if src + dst == 'XY' else long
            elapsed = tuple(a + cost for a in age)
            for i in range(3):
                if all(t <= d if j == i else t < d
                       for j, (t, d) in enumerate(zip(elapsed, periods))):
                    nxt = (dst, elapsed[:i] + (0,) + elapsed[i+1:])
                    graph[node].append(nxt)
                    todo.append(nxt)
    label = components(graph)
    return any(label[s] == label[t] for s in graph for t in graph[s])


def gaps(labels, states, short, long):
    """Read elapsed gaps at a fixed walk, independently of the search."""
    last, maximum = {}, {}
    time = 0
    for ch, src, dst in zip(labels * 2, states * 2, (states[1:] + states[0]) * 2):
        if ch in last:
            maximum[ch] = max(maximum.get(ch, 0), time - last[ch])
        last[ch] = time
        time += short if src + dst == 'XY' else long
    return tuple(maximum[ch] for ch in 'DEF')


def at_least(a, b):
    return all(x >= y for x, y in zip(a, b))


def main():
    text = Path(__file__).with_suffix('.md').read_text(encoding='utf-8')
    walks = re.findall(r'`([DEF]+)` \| `([XY]+)`', text)
    assert len(walks) == 4
    total = negatives = 0
    for s, long in combinations(range(1, 9), 2):
        p = s + long
        rows = [(p, 2*p, 2*p), (max(p+s, 2*long), p+long, 2*p+long),
                (p+long, p+long, p+long), (p+s, p+long, 3*p)]
        for row, (labels, states) in zip(rows, walks):
            assert len(labels) == len(states)
            assert gaps(labels, states, s, long) == row
            assert feasible(row, s, long)
        rejected = []
        # Reverse lexicographic order visits every larger triple first.
        for tail in reversed(list(combinations_with_replacement(range(1, 3*p+1), 3))):
            total += 1
            if any(at_least(tail, row) for row in rows):
                continue
            if any(at_least(r, tail) for r in rejected):
                continue
            assert not feasible(tail, s, long), (s, long, tail)
            rejected.append(tail)
            negatives += 1
    print('28 cost pairs,', total, 'sorted tails,', negatives, 'maximal rejections')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are active.')
    main()
