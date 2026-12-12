#!/usr/bin/env python3
"""Shortest prefix segments between tail slots for periods (3, 4, 5).

Segment: start after a tail slot, run only prefix tasks 0, 1, 2, then a
closing tail increments all ages. So s -> t is a legal prefix word from
s to t-(1,1,1), then that increment. Distance = prefix slots (+1 tail).
Post-tail ages are distinct positive and below the periods: the tail
reset none, legality bounds each, and last prefix runs were distinct.

Replacement never hurts: keep a feasible schedule's endpoints and tail
assignments, swap in shortest same-endpoint words. Boundaries are
unchanged, replay keeps prefix ages below periods, segments are no
longer, so gaps between runs of any tail task do not grow.

Pruning: recurring post-tail states in a periodic schedule lie on a
directed cycle of the segment graph; states on no cycle cannot recur.
Scope: segment graph only; no tail periods, no full feasibility solver.
"""
import itertools
from collections import deque

P = (3, 4, 5)

def step(state, choice):
    nxt = tuple(0 if i == choice else a + 1 for i, a in enumerate(state))
    return nxt if all(v < p for v, p in zip(nxt, P)) else None

def bfs(src):
    prev = {src: None}; queue = deque([src])
    while queue:
        state = queue.popleft()
        for choice in range(3):
            nxt = step(state, choice)
            if nxt is not None and nxt not in prev:
                prev[nxt] = (state, choice); queue.append(nxt)
    return prev

def word_to(prev, dst):
    word = []
    while prev[dst] is not None:
        parent, choice = prev[dst]; word.append(choice); dst = parent
    return tuple(reversed(word))

def replay(src, word, dst):
    state = src
    for choice in word:
        state = step(state, choice); assert state is not None
    assert tuple(a + 1 for a in state) == dst

def show(dist, idx):
    print("     " + " ".join("%2d" % j for j in idx))
    for i in idx:
        print(" %2d: " % i + " ".join("%2s" % ("." if dist[i][j] is None else dist[i][j]) for j in idx))

def fmt(w):
    return "." if w is None else ("-" if not w else "".join(map(str, w)))

def main():
    states = [s for s in itertools.product(range(1, 3), range(1, 4), range(1, 5)) if len(set(s)) == 3]
    assert all(all(0 < a < p for a, p in zip(s, P)) for s in states)
    n = len(states); dist = [[None] * n for _ in range(n)]; words = [[None] * n for _ in range(n)]
    for i, src in enumerate(states):
        prev = bfs(src)
        for j, dst in enumerate(states):
            before = tuple(a - 1 for a in dst)
            if before in prev:
                word = word_to(prev, before); replay(src, word, dst)
                dist[i][j] = len(word); words[i][j] = word
    succ = [[j for j in range(n) if dist[i][j] is not None] for i in range(n)]
    reach = []
    for i in range(n):
        seen, stack = {i}, [i]
        while stack:
            for j in succ[stack.pop()]:
                if j not in seen:
                    seen.add(j); stack.append(j)
        reach.append(seen)
    on_cycle = [i for i in range(n) if any(i in reach[j] for j in succ[i])]
    print("states after a tail slot (distinct positive ages < %s):" % (P,))
    for i, s in enumerate(states):
        print("  %d: %s%s" % (i, s, "" if i in on_cycle else "  [pruned: on no cycle]"))
    print("\ndistance matrix D[i][j] = prefix slots i -> j ('.' unreachable):"); show(dist, range(n))
    print("\npruned to cycle states %s:" % (on_cycle,)); show(dist, on_cycle)
    print("\nshortest words i -> j ('-' empty, '.' unreachable):")
    for i in range(n):
        print("  %d: %s" % (i, " ".join("%d:%s" % (j, fmt(words[i][j])) for j in range(n))))
    print("\nall finite segments asserted by direct replay; %d states kept" % len(on_cycle))

if __name__ == "__main__":
    main()
