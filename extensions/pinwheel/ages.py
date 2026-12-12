"""Labeled ages immediately after a recurring free slot (Python 3.9+)."""
from itertools import product


def step(ages, task):
    """Task 3 is a dot. Test the returned ages against the periods."""
    return tuple(0 if i == task else a + 1 for i, a in enumerate(ages))


def components(graph):
    """Iterative Kosaraju algorithm. Return a component label for each state."""
    reverse = {s: [] for s in graph}
    for s, edges in graph.items():
        for t in edges:
            reverse[t].append(s)

    seen, order = set(), []
    for root in graph:
        if root in seen:
            continue
        stack = [(root, False)]
        while stack:
            s, leaving = stack.pop()
            if leaving:
                order.append(s)
            elif s not in seen:
                seen.add(s)
                stack.append((s, True))
                stack.extend((t, False) for t in graph[s] if t not in seen)

    label = {}
    for root in reversed(order):
        if root in label:
            continue
        label[root] = root
        todo = [root]
        while todo:
            for t in reverse[todo.pop()]:
                if t not in label:
                    label[t] = root
                    todo.append(t)
    return label


def recurrent(periods):
    """All destinations of dot edges on cycles, with equal-period tasks distinct."""
    if len(periods) != 3 or any(type(p) is not int or p < 1 for p in periods):
        raise ValueError("expected three positive integer periods")
    graph = {}
    dots = []
    for ages in product(*(range(p) for p in periods)):
        graph[ages] = []
        for task in range(4):
            nxt = step(ages, task)
            if all(a < p for a, p in zip(nxt, periods)):
                graph[ages].append(nxt)
                if task == 3:
                    dots.append((ages, nxt))
    label = components(graph)
    return {t for s, t in dots if label[s] == label[t]}


def shortest(periods, source, targets):
    """All shortest words to each target, stopping at the first closing dot.

    Enumerating words is intended only for the four small matrices in the note.
    Retain equal-length histories for multiplicities. An earlier arrival at
    exactly the same ages always permits a shorter continuation.
    """
    from collections import deque

    todo = deque([(source, '')])
    distance = {source: 0}
    words = {t: [] for t in targets}
    while todo:
        ages, prefix = todo.popleft()
        for i, ch in enumerate('ABC.'):
            nxt = step(ages, i)
            if any(a >= p for a, p in zip(nxt, periods)):
                continue
            word = prefix + ch
            if ch == '.':
                if nxt in words and (not words[nxt] or len(words[nxt][0]) == len(word)):
                    words[nxt].append(word)
            elif distance.setdefault(nxt, len(word)) == len(word):
                todo.append((nxt, word))
    return words


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('periods', nargs=3, type=int)
    args = parser.parse_args()
    states = sorted(recurrent(args.periods))
    print(len(states), 'recurrent vectors')
    for state in states:
        print(state)
