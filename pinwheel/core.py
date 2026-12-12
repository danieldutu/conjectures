"""Core search for the pinwheel prefix (3, 4, 5) at cap 36.

Standard library only, Python 3.9+.  See README.md for the method.

Schedules: task i has period p_i and must occur in every block of p_i
consecutive slots.  State = ages (slots since last occurrence, 0 at the
start).  Choosing task i resets age i to 0 and increments the others;
any age reaching its period rejects the move.  A wildcard move increments
every tracked age (it stands for a slot taken by an untracked task).
Feasibility is a reachable cycle; recurrent wildcards are a reachable
cycle containing a wildcard edge.
"""
from collections import deque

CAP = 36
PREFIX = (3, 4, 5)


def successors(state, periods, wildcard=False):
    """Yield (label, next_state).  Label is a task index, or -1 wildcard."""
    n = len(periods)
    if wildcard:
        nxt = []
        ok = True
        for j in range(n):
            v = state[j] + 1
            if v >= periods[j]:
                ok = False
                break
            nxt.append(v)
        if ok:
            yield -1, tuple(nxt)
    for i in range(n):
        nxt = []
        ok = True
        for j in range(n):
            if j == i:
                nxt.append(0)
            else:
                v = state[j] + 1
                if v >= periods[j]:
                    ok = False
                    break
                nxt.append(v)
        if ok:
            yield i, tuple(nxt)


def _ordered(state, periods, wildcard=False):
    """Successors with the most urgent task first (heuristic only)."""
    opts = list(successors(state, periods, wildcard))
    if len(opts) > 1:
        opts.sort(key=lambda kv: 0.0 if kv[0] < 0 else -(state[kv[0]] / periods[kv[0]]))
    return opts


def find_cycle(periods):
    """Return (prefix_word, cycle_word) for a reachable cycle, else None.

    prefix_word leads from the all-zero state to the cycle entry state;
    cycle_word (labels over task indices) returns to that state.
    Iterative DFS with white/gray/black colouring; a back edge to a gray
    state closes a reachable cycle.  Complete: exhausting the reachable
    graph without a back edge proves there is no reachable cycle.
    """
    periods = tuple(periods)
    start = (0,) * len(periods)
    color = {start: 1}  # 1 gray, 2 black
    # Stack frames: [state, ordered successor list, next index]
    stack = [[start, _ordered(start, periods), 0]]
    path_states = [start]
    path_labels = []  # label from path_states[k] to path_states[k+1]
    while stack:
        frame = stack[-1]
        state, opts, idx = frame
        if idx >= len(opts):
            color[state] = 2
            stack.pop()
            path_states.pop()
            if path_labels and stack:
                path_labels.pop()
            continue
        frame[2] = idx + 1
        label, nxt = opts[idx]
        c = color.get(nxt, 0)
        if c == 1:
            entry = path_states.index(nxt)
            prefix = list(path_labels[:entry])
            cycle = list(path_labels[entry:]) + [label]
            return prefix, cycle
        if c == 2:
            continue
        color[nxt] = 1
        path_labels.append(label)
        path_states.append(nxt)
        stack.append([nxt, _ordered(nxt, periods), 0])
    return None


def reachable_graph(periods, wildcard=False):
    """BFS over the reachable graph.  Returns (order, adjacency).

    adjacency[state] = list of (label, next_state), in label order with
    the wildcard (if any) last-listed via successors(); order is BFS order.
    """
    periods = tuple(periods)
    start = (0,) * len(periods)
    order = [start]
    seen = {start}
    adj = {}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        outs = list(successors(state, periods, wildcard=wildcard))
        adj[state] = outs
        for _label, nxt in outs:
            if nxt not in seen:
                seen.add(nxt)
                order.append(nxt)
                queue.append(nxt)
    return order, adj


def sccs(order, adj):
    """Iterative Kosaraju.  Returns (component_id dict, n_components)."""
    visited = set()
    finish_order = []
    for root in order:
        if root in visited:
            continue
        stack = [(root, 0)]
        visited.add(root)
        while stack:
            node, idx = stack[-1]
            outs = adj.get(node, [])
            if idx < len(outs):
                stack[-1] = (node, idx + 1)
                nxt = outs[idx][1]
                if nxt not in visited:
                    visited.add(nxt)
                    stack.append((nxt, 0))
            else:
                finish_order.append(node)
                stack.pop()
    radj = {s: [] for s in order}
    for s in order:
        for _label, nxt in adj.get(s, []):
            radj[nxt].append(s)
    comp = {}
    cid = 0
    for root in reversed(finish_order):
        if root in comp:
            continue
        stack = [root]
        comp[root] = cid
        while stack:
            node = stack.pop()
            for nxt in radj.get(node, []):
                if nxt not in comp:
                    comp[nxt] = cid
                    stack.append(nxt)
        cid += 1
    return comp, cid


def ranks_from_sccs(order, adj, comp, ncomp):
    """Longest-path rank in the condensation DAG (0 at sinks)."""
    cadj = [set() for _ in range(ncomp)]
    for s in order:
        cs = comp[s]
        for _label, nxt in adj.get(s, []):
            cn = comp[nxt]
            if cn != cs:
                cadj[cs].add(cn)
    rank_c = [0] * ncomp
    # Kahn from sinks backwards: process nodes in reverse topological order.
    indeg = [0] * ncomp
    for c in range(ncomp):
        for d in cadj[c]:
            indeg[d] += 1
    queue = deque([c for c in range(ncomp) if indeg[c] == 0])
    topo = []
    while queue:
        c = queue.popleft()
        topo.append(c)
        for d in cadj[c]:
            indeg[d] -= 1
            if indeg[d] == 0:
                queue.append(d)
    for c in reversed(topo):
        if cadj[c]:
            rank_c[c] = 1 + max(rank_c[d] for d in cadj[c])
    return {s: rank_c[comp[s]] for s in order}


def negative_certificate(periods, wildcard=False):
    """Reachable set + ranks when the answer is negative.

    Ordinary case (wildcard=False): valid only if no reachable cycle;
    ranks then strictly decrease on every move.  Wildcard case: valid
    only if no wildcard edge lies inside a reachable SCC; ranks are
    nonincreasing everywhere and strictly decrease on wildcard moves.
    Returns dict with states (set), rank (dict), comp, adjacency, order.
    Raises ValueError if the answer is actually positive.
    """
    order, adj = reachable_graph(periods, wildcard=wildcard)
    comp, ncomp = sccs(order, adj)
    if not wildcard:
        # A cycle exists iff some SCC has an internal edge.
        for s in order:
            for _label, nxt in adj[s]:
                if comp[nxt] == comp[s]:
                    raise ValueError("positive: reachable cycle exists")
    else:
        for s in order:
            for label, nxt in adj[s]:
                if label == -1 and comp[nxt] == comp[s]:
                    raise ValueError("positive: wildcard cycle exists")
    rank = ranks_from_sccs(order, adj, comp, ncomp)
    return {"periods": tuple(periods), "wildcard": wildcard,
            "states": set(order), "order": order, "adj": adj,
            "comp": comp, "rank": rank}


def check_negative_certificate(cert):
    """Independently re-derive transitions and audit a negative cert."""
    periods = cert["periods"]
    wildcard = cert["wildcard"]
    states = cert["states"]
    rank = cert["rank"]
    start = (0,) * len(periods)
    if start not in states:
        return False, "initial state missing"
    for state, outs in cert["adj"].items():
        expect = list(successors(state, periods, wildcard=wildcard))
        if sorted(outs) != sorted(expect):
            return False, "adjacency mismatch at %r" % (state,)
        for label, nxt in outs:
            if nxt not in states:
                return False, "not closed under successors"
            if rank[nxt] > rank[state]:
                return False, "rank increases"
            if not wildcard or label == -1:
                if rank[nxt] >= rank[state]:
                    return False, "rank not strict where required"
    return True, "ok (%d states)" % len(states)


def wildcard_witness(tracked_periods):
    """Decide the wildcard question for one tracked period list.

    Returns a closed walk (labels over tracked indices, -1 = wildcard)
    based at a reachable state, or None if no reachable cycle contains
    a wildcard edge.  The walk starts and ends at the source of its
    wildcard edge, so repeating it forever is a valid tracked schedule
    with recurrent wildcards.
    """
    periods = tuple(tracked_periods)
    order, adj = reachable_graph(periods, wildcard=True)
    comp, _ncomp = sccs(order, adj)
    # BFS parents from start (for init -> u) and helper for v -> u.
    def bfs_path(src, dst):
        if src == dst:
            return []
        prev = {src: None}
        queue = deque([src])
        while queue:
            node = queue.popleft()
            for label, nxt in adj.get(node, []):
                if nxt not in prev:
                    prev[nxt] = (node, label)
                    if nxt == dst:
                        path = []
                        cur = nxt
                        while prev[cur] is not None:
                            pnode, lab = prev[cur]
                            path.append(lab)
                            cur = pnode
                        path.reverse()
                        return path
                    queue.append(nxt)
        return None

    for u in order:
        for label, v in adj.get(u, []):
            if label == -1 and comp[v] == comp[u]:
                back = bfs_path(v, u)
                if back is None:
                    continue
                return [-1] + back
    return None


def simulate(periods, word, start=None):
    """Apply a word (task labels, -1 wildcard) from start ages.

    Returns the final state, or None if some move is rejected.
    """
    periods = tuple(periods)
    state = tuple(start) if start is not None else (0,) * len(periods)
    for label in word:
        nxt = None
        for lab, cand in successors(state, periods, wildcard=True):
            if lab == label:
                nxt = cand
                break
        if nxt is None:
            return None
        state = nxt
    return state


def cyclic_gaps(word):
    """Cyclic gaps between consecutive occurrences, by label."""
    positions = {}
    for pos, lab in enumerate(word):
        if lab >= 0:
            positions.setdefault(lab, []).append(pos)
    gaps = {}
    n = len(word)
    for lab, occ in positions.items():
        gs = [occ[k + 1] - occ[k] for k in range(len(occ) - 1)]
        gs.append(n - occ[-1] + occ[0])
        gaps[lab] = gs
    return gaps


def clipped(periods, cap=CAP):
    return tuple(min(p, cap) for p in periods)


def tracked_for_tail(u, v):
    """Tracked periods / original indices for Q2 at clipped tail (u, v, 36)."""
    idx = [0, 1, 2]
    periods = [3, 4, 5]
    if u < CAP:
        idx.append(3)
        periods.append(u)
    if v < CAP:
        idx.append(4)
        periods.append(v)
    return tuple(periods), idx


def omitted_for_tail(u, v):
    """Original task indices omitted in Q2 at tail (u, v, 36): suffix."""
    out = []
    if u == CAP:
        out.append(3)
    if v == CAP:
        out.append(4)
    out.append(5)
    return out


def counterexample_from_wildcard(u, v, walk):
    """Build the six-task cyclic word from a wildcard walk (falsifier).

    walk labels are over tracked indices; -1 = wildcard.  Concatenate h
    copies (h = number omitted tasks), rotate wildcard assignments per
    copy.  Returns (original_periods, clipped_periods, word).
    """
    _tracked, idx = tracked_for_tail(u, v)
    omitted = omitted_for_tail(u, v)
    h = len(omitted)
    total_len = h * len(walk)
    p_big = max(CAP, total_len)
    original = [3, 4, 5, u, v, p_big]
    # Omitted tasks all get p_big; tracked keep u/v.
    for t in omitted:
        original[t] = p_big
    word = []
    for c in range(h):
        k = 0
        for lab in walk:
            if lab == -1:
                word.append(omitted[(c + k) % h])
                k += 1
            else:
                word.append(idx[lab])
    return tuple(original), (3, 4, 5, u, v, CAP), word
