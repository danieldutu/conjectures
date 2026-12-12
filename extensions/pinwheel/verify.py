"""Finite checks for the two-state classification and shortest six-task cycles."""
import re
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path

from ages import recurrent, shortest

HERE = Path(__file__).resolve().parent
ONE = {(2, 4, 8), (2, 4, 9), (2, 5, 8)}
MATRICES = {
    (2, 4, 10): ((8, 10), (8, 10)),
    (2, 6, 6): ((6, 8), (8, 6)),
    (3, 3, 6): ((6, 10), (10, 6)),
    (3, 4, 5): ((8, 6), (8, 8)),
}


def family(a, b, c):
    if (a, b) == (2, 4):
        return {(1, 2, j) for j in range(4, c - 3) if j != 5}
    if (a, b) == (2, 5):
        return {(1, d, j) for d in (2, 3) for j in range(d + 2, c - 3)}
    if (a, b) == (3, 3):
        return {(d, 3 - d, j) for d in (1, 2) for j in range(3, c - 2)}
    return None


def category(a, b, c):
    if a == 1 or (a == 2 and (b <= 3 or (b <= 5 and c < 8))):
        return 0
    if a >= 3 and a + b + c < 12:
        return 0
    if (a, b, c) in ONE:
        return 1
    return 2 if (a, b, c) in MATRICES else 3


def via_segments(periods):
    """Second construction. Compose paths of ordinary slots with a final dot.

    Search for a positive-length return explicitly, without using components.
    Even an empty ordinary word is allowed before a closing dot.
    """
    graph = {}
    a, b, c = periods
    for src in product(*(range(1, p) for p in periods)):
        ends = graph[src] = set()
        todo, visited = [src], {src}
        while todo:
            x, y, z = (v + 1 for v in todo.pop())
            if x < a and y < b and z < c:
                ends.add((x, y, z))
            for nxt in ((0, y, z), (x, 0, z), (x, y, 0)):
                if nxt not in visited and nxt[0] < a and nxt[1] < b and nxt[2] < c:
                    visited.add(nxt)
                    todo.append(nxt)
    result = set()
    for src, ends in graph.items():
        seen, todo = set(ends), list(ends)
        while todo and src not in seen:
            for nxt in graph[todo.pop()] - seen:
                seen.add(nxt)
                todo.append(nxt)
        if src in seen:
            result.add(src)
    return result


def census():
    counts = Counter()
    for p in combinations_with_replacement(range(2, 13), 3):
        states = recurrent(p)
        if p[-1] <= 6:
            assert states == via_segments(p), p
        k = min(len(states), 3)
        assert k == category(*p), (p, states)
        counts[k] += 1
    assert counts == {0: 32, 1: 3, 2: 4, 3: 247}
    for a, b in ((2, 4), (2, 5), (3, 3)):
        for c in range(b, 33):
            assert recurrent((a, b, c)) == family(a, b, c), (a, b, c)
    assert not recurrent((1, 8, 9))
    assert len(recurrent((4, 4, 4))) == 6
    assert (2, 3, 4) in recurrent((3, 6, 6))  # ..ACBA at the second dot
    assert (1, 2, 3) not in recurrent((3, 4, 5))  # reachable from zero, then stuck
    print('35 complete vector sets matched a separate segment search')
    print('286 triples through 12: 32 zero, 3 one, 4 two, 247 larger')
    print('Three exact families checked through c = 32')


def gaps(word, alphabet):
    result = []
    for ch in alphabet:
        pos = [i for i, t in enumerate(word) if t == ch]
        assert pos, (word, ch)
        following = pos[1:] + [pos[0] + len(word)]
        result.append(max(b - a for a, b in zip(pos, following)))
    return tuple(result)


def triples(cell):
    return [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+)\)', cell)]


def witnesses():
    checked = 0
    diagonal = {}
    matrices = set()
    for row in (HERE / 'README.md').read_text(encoding='utf-8').splitlines():
        if not row.startswith('| $(') or '`' not in row:
            continue
        cells = row.split('|')[1:-1]
        p, = triples(cells[0])
        if len(cells) == 3:
            words = re.findall(r'`([ABC]+\.)`', cells[1])
            vectors = triples(cells[2])
            assert len(words) == len(vectors) > 0, row
            for w, v in zip(words, vectors):
                assert all(g <= d for g, d in zip(gaps(w, 'ABC'), p)), (p, w)
                assert tuple(w[::-1].index(ch) for ch in 'ABC') == v, (v, w)
                diagonal[p, v] = w
                checked += 1
        else:
            assert len(cells) == 5, row
            u, v = triples(cells[1])
            assert [u, v] == sorted(recurrent(p)), p
            assert tuple(map(int, re.findall(r'\d+', cells[2]))) == sum(MATRICES[p], ())
            paths = [shortest(p, src, (u, v)) for src in (u, v)]
            assert cells[3].strip(' `') in paths[0][v]
            assert cells[4].strip(' `') in paths[1][u]
            both = cells[3].strip(' `') + cells[4].strip(' `')
            assert all(g <= d for g, d in zip(gaps(both, 'ABC'), p)), (p, both)
            for i, src in enumerate((u, v)):
                key = ((2, 4, 8), u) if p == (2, 4, 10) and src == u else (p, src)
                assert diagonal[key] in paths[i][src], key
                for j, dst in enumerate((u, v)):
                    assert len(paths[i][dst][0]) == MATRICES[p][i][j], (src, dst)
            matrices.add(p)
    assert checked == 15 and matrices == set(MATRICES)
    print('15 cyclic witnesses and 4 transition matrices checked')


def cycles():
    p = (3, 4, 5)
    states = sorted(recurrent(p))
    paths = {s: shortest(p, s, states) for s in states}
    assert all(len(words) == 1 for row in paths.values() for words in row.values())
    classes = {}
    for t in (3, 4, 5):
        limit = 7 * t + t % 2
        for walk in product(states, repeat=t):
            pieces = [paths[walk[i-1]][walk[i]][0][:-1] for i in range(t)]
            if sum(map(len, pieces)) + t != limit:
                continue
            for labels in product('DEF', repeat=t):
                if len(set(labels)) < 3:
                    continue
                word = ''.join(seg + ch for seg, ch in zip(pieces, labels))
                g = gaps(word, 'ABCDEF')
                assert g[:3] == p, word
                if (t >= 4 and g[3] >= 22) or (t == 5 and g[4] >= 28):
                    continue
                classes[min(word[i:] + word[:i] for i in range(limit))] = g[3:]
    expected = {(22, 22, 22): 12, (14, 28, 28): 2, (20, 28, 28): 2, (20, 22, 36): 4}
    assert Counter(classes.values()) == expected, Counter(classes.values())
    rows = (HERE / 'cycles.md').read_text(encoding='utf-8').splitlines()
    examples = 0
    for row in rows:
        match = re.fullmatch(r'\| (\d+) \| `([A-F]+)` \| (.+) \|', row)
        if match:
            n, word, cell = match.groups()
            tail, = triples(cell)
            assert len(word) == int(n) and gaps(word, 'ABCDEF') == p + tail
            assert classes[min(word[i:] + word[:i] for i in range(len(word)))] == tail
            examples += 1
    assert examples == 3
    print('Shortest cycles up to rotation, grouped by exact tail gaps:', expected)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are active.')
    census()
    witnesses()
    cycles()
