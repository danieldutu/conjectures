#!/usr/bin/env python3
"""Independent verifier: sharp pinwheel cap 36 for prefix (3,4,5).

Claim checked (RESEARCH.md section 1).  For 5<=x<=y<=z, every feasible
(3,4,5,x,y,z) stays feasible after clipping each period at 36.  Clipping
with z<=36 is the identity, leaving tails (u,v,36), 5<=u<=v<=36: 528 pairs.

Model.  Ages a_i in [0,p_i), start all zero.  Scheduling task c resets a_c
to 0 and increments the rest; a step is illegal if an incremented age
reaches its period.  Wildcard (free slot) increments every age.  This is
exactly "task i in every block of p_i consecutive slots" (gap <= p_i,
first occurrence within the first p_i slots).

Reduction.  For a tail (u,v,36) let
  Q1: (3,4,5,u,v,36) feasible;
  Q2: tracked tasks (periods of (3,4,5,u,v,36) below 36) admit a reachable
      cycle containing a wildcard.
Q2 holds iff some feasible tuple clips to (u,v,36): erase tasks with
period >=36 (each occurs at least every p_i slots, hence infinitely often,
giving recurrent wildcards); conversely rotate h copies of a wildcard
cycle, assign wildcards to the h omitted tasks, give them period
max(36, full cycle length).  Clipping preserves feasibility iff Q2=>Q1
for all 528 tails.

Monotonicity.  Q1 and Q2 are upward closed in (u,v): a word for smaller
periods has all gaps <= the smaller periods <= the larger ones; for Q2
also erase a task that reaches 36 in the larger pair (its slots become
wildcards, other gaps unchanged).

Method.  Exact reachable age graphs (breadth-first from zero ages).
The (3,4,5) prefix keeps these graphs small (thousands of states), so no
lossy compression is needed.  Small-age Pareto compression was tested
and rejected: a dominator with large ages 0 resets omitted large tasks
for free, producing spurious cycles (bounded brute-force mismatch e.g.
tracked (3,4,5,5,6): full graph Q2-negative, Pareto graph positive).
Decisions: Q1 iff reachable cycle in the task-only graph; Q2 iff a
wildcard edge lies inside a reachable SCC (equivalently a wildcard-to-
wildcard segment cycle).  Positive certificates are cyclic words
extracted from SCC paths (prefix from the BFS tree).  Negative
certificates are the reachable state set with integer ranks: closed
under successors, nonincreasing, strict on wildcards (Q2) resp. every
move (Q1).  A checker below re-simulates every word, measures
wraparound gaps, and regenerates every legal transition from every
certified state.  Frontier: per-row least Q2-positives are found by
binary search with monotonicity inference; only global minimal
positives (Q1 words + Q2 words) and global maximal negatives (Q2 ranks)
are certified directly, and a brute-force partition check covers all
528 pairs.  Calibration: the known exact threshold for (3,4,5,20,22)
must come out at last period 36 (35 infeasible, 36 feasible).
"""

import sys
import time
from collections import deque

WILD = -1


def legal(state, periods, choice):
    if choice == WILD:
        return all(a + 1 < p for a, p in zip(state, periods))
    for i, (a, p) in enumerate(zip(state, periods)):
        if i != choice and a + 1 >= p:
            return False
    return True


def succ(state, choice):
    if choice == WILD:
        return tuple(a + 1 for a in state)
    return tuple(0 if i == choice else a + 1 for i, a in enumerate(state))


def build_reachable(periods, allow_wild):
    """BFS reachable age graph.  Returns (states, adjc, adj, radj, parent):
    adjc[i] = [(choice, succ_id)], parent[i] = (pred_id, choice)."""
    choices = list(range(len(periods))) + ([WILD] if allow_wild else [])
    init = tuple(0 for _ in periods)
    states = [init]
    index = {init: 0}
    adjc = [None]
    adj = [None]
    radj = [[]]
    parent = [(-1, None)]
    dq = deque([0])
    while dq:
        i = dq.popleft()
        s = states[i]
        outc = []
        out = []
        for c in choices:
            if legal(s, periods, c):
                t = succ(s, c)
                j = index.get(t)
                if j is None:
                    j = len(states)
                    index[t] = j
                    states.append(t)
                    adjc.append(None)
                    adj.append(None)
                    radj.append([])
                    parent.append((i, c))
                    dq.append(j)
                outc.append((c, j))
                out.append(j)
                radj[j].append(i)
        adjc[i] = outc
        adj[i] = out
    return states, adjc, adj, radj, parent


def sccs(n, adj, radj):
    """Kosaraju (iterative).  Returns (comp list, num_components)."""
    visited = [False] * n
    order = []
    for s0 in range(n):
        if visited[s0]:
            continue
        stack = [(s0, 0)]
        visited[s0] = True
        while stack:
            v, idx = stack[-1]
            if idx < len(adj[v]):
                stack[-1] = (v, idx + 1)
                w = adj[v][idx]
                if not visited[w]:
                    visited[w] = True
                    stack.append((w, 0))
            else:
                order.append(v)
                stack.pop()
    comp = [-1] * n
    cid = 0
    for s0 in reversed(order):
        if comp[s0] >= 0:
            continue
        stack = [s0]
        comp[s0] = cid
        while stack:
            v = stack.pop()
            for w in radj[v]:
                if comp[w] < 0:
                    comp[w] = cid
                    stack.append(w)
        cid += 1
    return comp, cid


def _topo_order(n, adj):
    indeg = [0] * n
    for v in range(n):
        for w in adj[v]:
            indeg[w] += 1
    dq = deque([v for v in range(n) if indeg[v] == 0])
    order = []
    while dq:
        v = dq.popleft()
        order.append(v)
        for w in adj[v]:
            indeg[w] -= 1
            if indeg[w] == 0:
                dq.append(w)
    return order


def q2_ranks(states, adjc, adj, radj):
    """Rank per state for a Q2-negative reachable graph: longest
    wildcard-weighted path in the SCC condensation DAG."""
    n = len(states)
    comp, cid = sccs(n, adj, radj)
    cadj = [set() for _ in range(cid)]
    cwt = {}  # (c1,c2) -> 1 if any wildcard edge c1->c2 else 0 (max)
    for v in range(n):
        for c, w in adjc[v]:
            a, b = comp[v], comp[w]
            if a != b:
                cadj[a].add(b)
                key = (a, b)
                val = 1 if c == WILD else 0
                if val > cwt.get(key, -1):
                    cwt[key] = val
    cadj = [sorted(s) for s in cadj]
    order = _topo_order(cid, cadj)
    assert len(order) == cid
    crank = [0] * cid
    for a in reversed(order):
        best = 0
        for b in cadj[a]:
            cand = crank[b] + cwt[(a, b)]
            if cand > best:
                best = cand
        crank[a] = best
    return [crank[comp[v]] for v in range(n)], comp, cid


def q1_ranks(states, adjc, adj, radj):
    """Rank per state for a Q1-negative (acyclic) reachable graph:
    longest path (in edges) to a sink."""
    n = len(states)
    order = _topo_order(n, adj)
    assert len(order) == n, "cycle detected while ranking"
    rank = [0] * n
    for v in reversed(order):
        best = 0
        for w in adj[v]:
            if rank[w] + 1 > best:
                best = rank[w] + 1
        rank[v] = best
    return rank


def path_within_scc(adjc, comp, target, start, goal):
    """BFS shortest choice path start->goal inside one SCC."""
    if start == goal:
        return []
    prev = {start: None}
    dq = deque([start])
    while dq:
        v = dq.popleft()
        for c, w in adjc[v]:
            if comp[w] == target and w not in prev:
                prev[w] = (v, c)
                if w == goal:
                    dq.clear()
                    break
                dq.append(w)
    assert goal in prev, "no SCC path"
    out = []
    v = goal
    while prev[v] is not None:
        pv, c = prev[v]
        out.append(c)
        v = pv
    out.reverse()
    return out


def prefix_choices(parent, node):
    """BFS-tree choices from the initial state (id 0) to node."""
    out = []
    while parent[node][0] >= 0:
        pred, c = parent[node]
        out.append(c)
        node = pred
    out.reverse()
    return out


def extract_q2_word(periods):
    """Cyclic wildcard word from a wildcard edge inside an SCC:
    SCC path back from its head plus the wildcard edge itself.
    Returns (prefix, cycle, start_state) or None if Q2-negative."""
    states, adjc, adj, radj, parent = build_reachable(periods, True)
    comp, cid = sccs(len(states), adj, radj)
    for v in range(len(states)):
        for c, w in adjc[v]:
            if c == WILD and comp[v] == comp[w]:
                back = path_within_scc(adjc, comp, comp[w], w, v)
                cycle = back + [WILD]
                return (prefix_choices(parent, w), cycle, states[w])
    return None


def extract_q1_word_scc(periods):
    """Cyclic task word from a cyclic SCC (fallback finder)."""
    states, adjc, adj, radj, parent = build_reachable(periods, False)
    comp, cid = sccs(len(states), adj, radj)
    sizes = {}
    for x in comp:
        sizes[x] = sizes.get(x, 0) + 1
    for v in range(len(states)):
        for c, w in adjc[v]:
            if comp[v] == comp[w] and (sizes[comp[v]] > 1 or w == v):
                if w == v:
                    cycle = [c]
                else:
                    cycle = [c] + path_within_scc(adjc, comp, comp[v], w, v)
                return (prefix_choices(parent, v), cycle, states[v])
    return None


def _ordered_choices(state, periods, allow_wild, wild_first):
    tasks = [c for c in range(len(periods)) if legal(state, periods, c)]
    tasks.sort(key=lambda c: (-(state[c] / float(periods[c] - 1)), c))
    if allow_wild and legal(state, periods, WILD):
        return ([WILD] + tasks) if wild_first else (tasks + [WILD])
    return tasks


def find_cycle_dfs(periods, allow_wild, require_wild, wild_first,
                   max_expand=400000):
    """Exact DFS for a short genuine cycle.  Returns (status, cert) with
    status 'found'|'exhausted'|'limit'; cert=(prefix, cycle, start)."""
    init = tuple(0 for _ in periods)
    color = {init: 1}
    pos = {init: 0}
    path = [init]
    path_choices = []
    frames = [[_ordered_choices(init, periods, allow_wild, wild_first), 0]]
    expanded = 0
    while path:
        v = path[-1]
        chs, idx = frames[-1]
        if idx >= len(chs):
            color[v] = 2
            del pos[v]
            path.pop()
            frames.pop()
            if path_choices and len(path_choices) == len(path):
                path_choices.pop()
            continue
        frames[-1][1] = idx + 1
        c = chs[idx]
        if not legal(v, periods, c):
            continue
        expanded += 1
        if expanded > max_expand:
            return "limit", None
        w = succ(v, c)
        cw = color.get(w, 0)
        if cw == 1:
            p = pos[w]
            cycle = path_choices[p:] + [c]
            if (not require_wild) or (WILD in cycle):
                return "found", (path_choices[:p], cycle, w)
            continue
        if cw == 0:
            color[w] = 1
            path.append(w)
            pos[w] = len(path) - 1
            path_choices.append(c)
            frames.append([_ordered_choices(w, periods, allow_wild,
                                            wild_first), 0])
    return "exhausted", None


def find_word(periods, allow_wild, require_wild):
    """DFS first (short words); SCC extraction as complete fallback."""
    status, cert = find_cycle_dfs(periods, allow_wild, require_wild, True)
    if status == "found" and cert is not None:
        return cert
    if allow_wild:
        return extract_q2_word(periods)
    return extract_q1_word_scc(periods)


def q2_decision(periods):
    states, adjc, adj, radj, parent = build_reachable(periods, True)
    comp, cid = sccs(len(states), adj, radj)
    for v in range(len(states)):
        for c, w in adjc[v]:
            if c == WILD and comp[v] == comp[w]:
                return True
    return False


# ---------------------------------------------------------------- checker

def check_word(periods, cert, require_wild):
    """Independently simulate prefix+cycle, regenerate every transition,
    and measure wraparound gaps.  Raises AssertionError on any defect."""
    prefix, cycle, start = cert
    assert cycle, "empty cycle"
    s = tuple(0 for _ in periods)
    for c in prefix:
        assert legal(s, periods, c), "illegal prefix step"
        s = succ(s, c)
    assert s == start, "prefix does not reach cycle start"
    for c in cycle:
        assert legal(s, periods, c), "illegal cycle step"
        s = succ(s, c)
    assert s == start, "cycle does not close"
    if require_wild:
        assert WILD in cycle, "no wildcard in cycle"
    L = len(cycle)
    for i, p in enumerate(periods):
        places = [t for t, c in enumerate(cycle) if c == i]
        assert places, "task %d absent from cycle" % i
        gaps = [places[k + 1] - places[k] for k in range(len(places) - 1)]
        gaps.append(L - places[-1] + places[0])
        assert max(gaps) <= p, "task %d gap %d > period %d" % (i, max(gaps), p)
    return True


def check_rank(periods, certified, ranks, allow_wild, strict_all):
    """Regenerate every legal transition from every certified state.
    certified: set of states; ranks: dict state->int."""
    init = tuple(0 for _ in periods)
    assert init in certified, "initial state not certified"
    choices = list(range(len(periods))) + ([WILD] if allow_wild else [])
    for s in certified:
        r = ranks[s]
        assert isinstance(r, int) and r >= 0, "bad rank"
        for c in choices:
            if legal(s, periods, c):
                t = succ(s, c)
                assert t in certified, "successor not certified (not closed)"
                if strict_all or c == WILD:
                    assert r > ranks[t], "rank must strictly decrease"
                else:
                    assert r >= ranks[t], "rank must not increase"
    return True


def tracked_periods(u, v):
    ps = [3, 4, 5]
    if u < 36:
        ps.append(u)
    if v < 36:
        ps.append(v)
    return tuple(ps)


# ---------------------------------------------------------------- frontier

class FrontierSearch(object):
    """Per-row least Q2-positive by binary search; monotonicity inference
    (known positive <= pair, known negative >= pair) avoids retests."""

    def __init__(self):
        self.pos = []   # directly tested positive pairs
        self.neg = []   # directly tested negative pairs
        self.calls = 0

    def _inferred(self, u, v):
        for a, b in self.pos:
            if a <= u and b <= v:
                return True
        for a, b in self.neg:
            if a >= u and b >= v:
                return False
        return None

    def test(self, u, v):
        r = self._inferred(u, v)
        if r is not None:
            return r
        self.calls += 1
        r = q2_decision(tracked_periods(u, v))
        (self.pos if r else self.neg).append((u, v))
        return r

    def threshold(self, u, prev_t):
        if prev_t is not None and prev_t < u:
            assert self.test(u, u)
            return u
        hi = 36 if prev_t is None else prev_t
        if not self.test(u, hi):
            return None
        lo = u
        while lo < hi:
            mid = (lo + hi) // 2
            if self.test(u, mid):
                hi = mid
            else:
                lo = mid + 1
        return lo


def _minimal(cands):
    return sorted([c for c in cands
                   if not any(d != c and d[0] <= c[0] and d[1] <= c[1]
                              for d in cands)])


def _maximal(cands):
    return sorted([c for c in cands
                   if not any(d != c and d[0] >= c[0] and d[1] >= c[1]
                              for d in cands)])


def main():
    t0 = time.time()
    search = FrontierSearch()
    thresholds = {}
    prev_t = None
    for u in range(5, 37):
        thresholds[u] = search.threshold(u, prev_t)
        prev_t = thresholds[u]
    pos_cands = [(u, thresholds[u]) for u in range(5, 37)
                 if thresholds[u] is not None]
    neg_cands = []
    for u in range(5, 37):
        t = thresholds[u]
        nv = 36 if t is None else t - 1
        if nv >= u:
            neg_cands.append((u, nv))
    min_pos = _minimal(pos_cands)
    max_neg = _maximal(neg_cands)
    print("thresholds:", {u: thresholds[u] for u in range(5, 37)})
    print("Q2 search direct calls: %d (%.1fs)" % (search.calls, time.time() - t0))
    print("minimal Q2-positive:", min_pos)
    print("maximal Q2-negative:", max_neg)

    # Partition: every one of the 528 tails is above a minimal positive
    # xor below a maximal negative (monotonicity extends the frontier).
    assert len(min_pos) + len(max_neg) >= 2
    for u in range(5, 37):
        for v in range(u, 37):
            above = any(a <= u and b <= v for a, b in min_pos)
            below = any(a >= u and b >= v for a, b in max_neg)
            assert above != below, "partition fails at (%d,%d)" % (u, v)
    print("partition of 528 tails by dominance: OK")

    # Certificates at minimal positives: Q2 wildcard words and Q1 words.
    q1_words = {}
    for (u, v) in min_pos:
        tp = tracked_periods(u, v)
        cert = find_word(tp, True, True)
        assert cert is not None, "no Q2 word at %r" % ((u, v),)
        check_word(tp, cert, True)
        periods6 = (3, 4, 5, u, v, 36)
        cert6 = find_word(periods6, False, False)
        assert cert6 is not None, "no Q1 word at %r" % (periods6,)
        check_word(periods6, cert6, False)
        q1_words[(u, v)] = cert6
        print("positive (%d,%d): Q2 word len=%d, Q1 word len=%d prefix=%d"
              % (u, v, len(cert[1]), len(cert6[1]), len(cert6[0])))

    # Dominance instantiation for Q1: each minimal word's wraparound gap
    # maxima fit every tail above its pair (periods only grow).
    covered = 0
    for (u0, v0), cert6 in q1_words.items():
        cyc = cert6[1]
        maxima = []
        for i in range(6):
            places = [t for t, c in enumerate(cyc) if c == i]
            gaps = [places[k + 1] - places[k]
                    for k in range(len(places) - 1)]
            gaps.append(len(cyc) - places[-1] + places[0])
            maxima.append(max(gaps))
        for u in range(max(5, u0), 37):
            for v in range(max(u, v0), 37):
                tp = (3, 4, 5, u, v, 36)
                assert all(maxima[i] <= tp[i] for i in range(6))
                covered += 1
    print("Q1 words dominate %d tail instances (with multiplicity): OK"
          % covered)

    # Certificates at maximal negatives: Q2 rank certificates.
    for (u, v) in max_neg:
        tp = tracked_periods(u, v)
        states, adjc, adj, radj, parent = build_reachable(tp, True)
        ranks_list, comp, cid = q2_ranks(states, adjc, adj, radj)
        # builder assertion: no wildcard edge inside an SCC
        for i in range(len(states)):
            for c, w in adjc[i]:
                assert not (c == WILD and comp[i] == comp[w]), \
                    "unexpected wildcard cycle at %r" % ((u, v),)
        certified = set(states)
        ranks = {s: ranks_list[i] for i, s in enumerate(states)}
        check_rank(tp, certified, ranks, True, False)
        print("negative (%d,%d): rank cert states=%d maxrank=%d"
              % (u, v, len(certified), max(ranks_list)))

    # Calibration: exact threshold 36 for (3,4,5,20,22).
    p36 = (3, 4, 5, 20, 22, 36)
    cert36 = q1_words.get((20, 22))
    if cert36 is None:
        cert36 = find_word(p36, False, False)
        assert cert36 is not None, "no word for (20,22,36)"
        check_word(p36, cert36, False)
    else:
        check_word(p36, cert36, False)
    p35 = (3, 4, 5, 20, 22, 35)
    states, adjc, adj, radj, parent = build_reachable(p35, False)
    ranks_list = q1_ranks(states, adjc, adj, radj)
    certified = set(states)
    ranks = {s: ranks_list[i] for i, s in enumerate(states)}
    check_rank(p35, certified, ranks, False, True)
    print("threshold: (20,22,35) infeasible cert states=%d; "
          "(20,22,36) feasible word len=%d" %
          (len(certified), len(cert36[1])))

    print("CONCLUSION: Q2 minimal positives carry Q1 words, hence "
          "Q2=>Q1 on all 528 tails by monotonicity; clipping at 36 "
          "preserves feasibility for (3,4,5,x,y,z), 5<=x<=y<=z.")
    print("elapsed %.1fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
