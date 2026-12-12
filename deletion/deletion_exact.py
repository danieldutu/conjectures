"""Exact solvers for the n+4 single-deletion packing problem.

Generic method: maximum clique in the complement of the conflict graph
(vertices are admissible words, edges join non-conflicting pairs), solved
by a Tomita-style branch-and-bound with greedy coloring bounds (MCQ).
Structured method: with T the top layer (verified a code), every code F
satisfies |F| <= |T| + (|B| - |H(B)|) where B = F below T and H(B) is the
set of top words sharing an output with B; a branch-and-bound over below
words maximises |B| - |H(B)| directly.  Both are exact when they report
"proven" and stop deterministically at a node limit otherwise.
"""

from __future__ import annotations

import sys

from deletion_model import (
    admissible_words,
    below_layer,
    build_top_by_output,
    conflict_masks,
    construction_words,
    is_code,
    mask_indices,
    popcount,
    position_sum,
    top_layer,
    top_neighbors,
    word_of_support,
)

sys.setrecursionlimit(100000)


def _complement_adjacency(n_words, conflict):
    full = (1 << n_words) - 1
    return [full & ~(1 << i) & ~conflict[i] for i in range(n_words)]


def _reorder_by_degree(adj):
    order = sorted(range(len(adj)), key=lambda i: (-popcount(adj[i]), i))
    new_index = {old: new for new, old in enumerate(order)}
    new_adj = [0] * len(adj)
    for old, new in new_index.items():
        mask = 0
        for nb in mask_indices(adj[old]):
            mask |= 1 << new_index[nb]
        new_adj[new] = mask
    return new_adj, order, new_index


def _color_sort(mask, adj):
    """Greedy coloring of the complement graph restricted to mask.

    Returns (order, bounds): bounds[i] is the color of order[i]; color
    classes are independent in the complement graph, so any clique inside
    order[:i+1] has size at most bounds[i].
    """
    order = []
    bounds = []
    remaining = mask
    color = 0
    while remaining:
        color += 1
        avail = remaining
        while avail:
            low = avail & -avail
            v = low.bit_length() - 1
            order.append(v)
            bounds.append(color)
            remaining &= ~low
            avail &= ~low
            avail &= ~adj[v]
    return order, bounds


def _greedy_clique(adj, start):
    clique = [start]
    candidates = adj[start]
    while candidates:
        best_v = None
        best_key = None
        for v in mask_indices(candidates):
            key = (-popcount(candidates & adj[v]), v)
            if best_key is None or key < best_key:
                best_key = key
                best_v = v
        clique.append(best_v)
        candidates &= adj[best_v]
    return clique


def solve_generic(n, node_limit=2000000):
    words = admissible_words(n)
    conflict = conflict_masks(words)
    comp = _complement_adjacency(len(words), conflict)
    adj, order_old, new_index = _reorder_by_degree(comp)

    construction = construction_words(n)
    seed = [new_index[words.index(w)] for w in construction]
    best_clique = list(seed)
    best = [len(seed)]

    starts = sorted(range(len(words)), key=lambda i: (-popcount(adj[i]), i))[:64]
    for s in starts:
        cand = _greedy_clique(adj, s)
        if len(cand) > best[0]:
            best[0] = len(cand)
            best_clique = list(cand)

    full_mask = (1 << len(words)) - 1
    root_order, root_bounds = _color_sort(full_mask, adj)
    root_bound = root_bounds[-1] if root_bounds else 0
    state = {"nodes": 0, "aborted": False}

    def expand(depth, corder, cbounds, clique):
        state["nodes"] += 1
        if node_limit is not None and state["nodes"] > node_limit:
            state["aborted"] = True
            return
        prefix = [0] * (len(corder) + 1)
        for i, v in enumerate(corder):
            prefix[i + 1] = prefix[i] | (1 << v)
        for i in range(len(corder) - 1, -1, -1):
            if state["aborted"]:
                return
            if depth + cbounds[i] <= best[0]:
                return
            v = corder[i]
            new_mask = prefix[i] & adj[v]
            if new_mask:
                o2, b2 = _color_sort(new_mask, adj)
                clique.append(v)
                expand(depth + 1, o2, b2, clique)
                clique.pop()
            elif depth + 1 > best[0]:
                best[0] = depth + 1
                best_clique[:] = clique + [v]

    expand(0, root_order, root_bounds, [])
    best_words = sorted(
        (words[order_old[i]] for i in best_clique),
        key=lambda w: (position_sum(w), w),
    )
    return {
        "status": "limit" if state["aborted"] else "proven",
        "optimum": None if state["aborted"] else best[0],
        "best_size": best[0],
        "best_words": best_words,
        "root_color_bound": root_bound,
        "nodes": state["nodes"],
        "n_admissible": len(words),
        "construction_size": len(construction),
        "construction_is_code": is_code(construction),
        "top_is_code": is_code(top_layer(n)),
    }


def _delta_setup(n):
    below = below_layer(n)
    top = top_layer(n)
    by_output = build_top_by_output(top)
    top_mask = [top_neighbors(w, by_output) for w in below]
    conflict = conflict_masks(below)
    return below, top, top_mask, conflict


def delta_value(below_words_subset, n):
    """|B| - |H(B)| for a list of below words."""
    below, _top, top_mask, _conf = _delta_setup(n)
    index = {w: i for i, w in enumerate(below)}
    blocked = 0
    for w in below_words_subset:
        blocked |= top_mask[index[w]]
    return len(below_words_subset) - popcount(blocked), popcount(blocked)


def solve_delta(n, node_limit=400000):
    below, top, top_mask, conflict = _delta_setup(n)
    if not is_code(top):
        return {"status": "skipped_top_not_code", "delta": None,
                "best_below_words": [], "nodes": 0,
                "n_below": len(below), "n_top": len(top)}
    seed_words = ["0" * n, word_of_support(n, (1, 2))]
    index = {w: i for i, w in enumerate(below)}
    seed_blocked = 0
    for w in seed_words:
        seed_blocked |= top_mask[index[w]]
    best = [len(seed_words) - popcount(seed_blocked)]
    best_below = [list(seed_words)]
    state = {"nodes": 0, "aborted": False}

    def greedy(start):
        chosen = []
        blocked = 0
        candidates = (1 << len(below)) - 1
        if start is not None:
            chosen.append(start)
            blocked |= top_mask[start]
            candidates &= ~((1 << start) | conflict[start])
        while candidates:
            pick = None
            pick_key = None
            for v in mask_indices(candidates):
                new = popcount(top_mask[v] & ~blocked)
                key = (new, v)
                if pick_key is None or key < pick_key:
                    pick_key = key
                    pick = v
            if pick_key[0] >= 1:
                break
            chosen.append(pick)
            blocked |= top_mask[pick]
            candidates &= ~((1 << pick) | conflict[pick])
        return chosen, blocked

    for s in [None] + list(range(len(below))):
        chosen, blocked = greedy(s)
        val = len(chosen) - popcount(blocked)
        if val > best[0]:
            best[0] = val
            best_below[0] = [below[i] for i in chosen]

    def search(candidates, chosen, blocked, value):
        state["nodes"] += 1
        if node_limit is not None and state["nodes"] > node_limit:
            state["aborted"] = True
            return
        if value > best[0]:
            best[0] = value
            best_below[0] = [below[i] for i in chosen]
        if value + popcount(candidates) <= best[0]:
            return
        pick = None
        pick_key = None
        for v in mask_indices(candidates):
            new = popcount(top_mask[v] & ~blocked)
            key = (new, v)
            if pick_key is None or key < pick_key:
                pick_key = key
                pick = v
        v = pick
        new_blocked = blocked | top_mask[v]
        gain = 1 - popcount(top_mask[v] & ~blocked)
        chosen.append(v)
        search(candidates & ~((1 << v) | conflict[v]), chosen, new_blocked,
               value + gain)
        chosen.pop()
        if state["aborted"]:
            return
        search(candidates & ~(1 << v), chosen, blocked, value)

    search((1 << len(below)) - 1, [], 0, 0)
    blocked_best = 0
    for w in best_below[0]:
        blocked_best |= top_mask[index[w]]
    return {
        "status": "limit" if state["aborted"] else "proven",
        "delta": None if state["aborted"] else best[0],
        "best_below_size": len(best_below[0]),
        "blocked_top": popcount(blocked_best),
        "best_below_words": sorted(
            best_below[0], key=lambda w: (position_sum(w), w)),
        "nodes": state["nodes"],
        "n_below": len(below),
        "n_top": len(top),
    }


def max_code_naive(n):
    """Independent plain branch-and-bound maximum code (small n only)."""
    words = admissible_words(n)
    conflict = conflict_masks(words)
    best = {"size": -1, "words": []}

    def search(candidates, chosen):
        if len(chosen) + popcount(candidates) <= best["size"]:
            return
        if not candidates:
            if len(chosen) > best["size"]:
                best["size"] = len(chosen)
                best["words"] = [words[i] for i in chosen]
            return
        low = candidates & -candidates
        v = low.bit_length() - 1
        chosen.append(v)
        search(candidates & ~((1 << v) | conflict[v]), chosen)
        chosen.pop()
        search(candidates & ~low, chosen)

    search((1 << len(words)) - 1, [])
    return best["size"], sorted(
        best["words"], key=lambda w: (position_sum(w), w))
