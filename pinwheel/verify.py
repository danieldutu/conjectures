"""Independent checker for pinwheel/evidence.json.

Usage (from the repository root):
    python3 -B pinwheel/verify.py              # words + dominance coverage
    python3 -B pinwheel/verify.py --full       # also regenerate negative graphs
    python3 -B pinwheel/verify.py --full --evidence PATH

This file deliberately does not import core.py.  Transitions, simulation,
gap checks, SCCs and ranks are reimplemented here from the specification:
ages start at zero; scheduling task i resets age i and increments the
rest, rejecting any age that reaches its period; a wildcard increments
every tracked age.

Default mode checks every stored cyclic word (closure from the zero
state plus cyclic gaps) and enumerates all 528 tails to confirm each is
covered either by a least-feasible word (monotonicity upward in v) or by
a maximal infeasible point that is both ordinarily infeasible and
wildcard-negative (inheritance downward, see README.md).
--full additionally regenerates each negative reachable graph, compares
state count and sha256 with the evidence, and audits integer ranks:
nonincreasing on every move, strictly decreasing on wildcard moves
(wildcard graphs) and on every move (ordinary graphs).
"""
import hashlib
import json
import os
import sys
from collections import deque

CAP = 36


def moves(state, periods, wildcard):
    """All legal (label, next_state) from state, reimplemented."""
    out = []
    n = len(periods)
    if wildcard:
        cand = tuple(state[j] + 1 for j in range(n))
        if all(cand[j] < periods[j] for j in range(n)):
            out.append((-1, cand))
    for i in range(n):
        cand = tuple(0 if j == i else state[j] + 1 for j in range(n))
        if all(cand[j] < periods[j] for j in range(n)):
            out.append((i, cand))
    return out


def run_word(periods, word):
    state = (0,) * len(periods)
    for lab in word:
        nxt = None
        for l2, cand in moves(state, periods, lab == -1):
            if l2 == lab:
                nxt = cand
                break
        if nxt is None:
            return None
        state = nxt
    return state


def gap_ok(word, periods):
    """Every label 0..len(periods)-1 occurs; cyclic gaps within periods."""
    n = len(word)
    if any(type(t) is not int or not 0 <= t < len(periods) for t in word):
        return False
    for i in range(len(periods)):
        occ = [k for k in range(n) if word[k] == i]
        if not occ:
            return False
        gaps = [occ[k + 1] - occ[k] for k in range(len(occ) - 1)]
        gaps.append(n - occ[-1] + occ[0])
        if max(gaps) > periods[i]:
            return False
    return True


def reachable(periods, wildcard):
    start = (0,) * len(periods)
    adj = {start: None}
    order = [start]
    queue = deque([start])
    while queue:
        s = queue.popleft()
        outs = moves(s, periods, wildcard)
        adj[s] = outs
        for _lab, nxt in outs:
            if nxt not in adj:
                adj[nxt] = None
                order.append(nxt)
                queue.append(nxt)
    return order, adj


def digest_of(adj):
    h = hashlib.sha256()
    for state in sorted(adj):
        for label, nxt in sorted(adj[state]):
            h.update(("%r>%d>%r\n" % (state, label, nxt)).encode())
    return h.hexdigest()


def scc_and_ranks(order, adj):
    # Kosaraju, iterative.
    seen = set()
    finish = []
    for root in order:
        if root in seen:
            continue
        stack = [(root, 0)]
        seen.add(root)
        while stack:
            node, idx = stack[-1]
            outs = adj[node]
            if idx < len(outs):
                stack[-1] = (node, idx + 1)
                nxt = outs[idx][1]
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append((nxt, 0))
            else:
                finish.append(node)
                stack.pop()
    radj = {s: [] for s in order}
    for s in order:
        for _lab, nxt in adj[s]:
            radj[nxt].append(s)
    comp = {}
    cid = 0
    for root in reversed(finish):
        if root in comp:
            continue
        stack = [root]
        comp[root] = cid
        while stack:
            node = stack.pop()
            for nxt in radj[node]:
                if nxt not in comp:
                    comp[nxt] = cid
                    stack.append(nxt)
        cid += 1
    # Longest-path ranks on the condensation DAG.
    cadj = [set() for _ in range(cid)]
    for s in order:
        for _lab, nxt in adj[s]:
            if comp[nxt] != comp[s]:
                cadj[comp[s]].add(comp[nxt])
    indeg = [0] * cid
    for c in range(cid):
        for d in cadj[c]:
            indeg[d] += 1
    queue = deque([c for c in range(cid) if indeg[c] == 0])
    topo = []
    while queue:
        c = queue.popleft()
        topo.append(c)
        for d in cadj[c]:
            indeg[d] -= 1
            if indeg[d] == 0:
                queue.append(d)
    rank_c = [0] * cid
    for c in reversed(topo):
        if cadj[c]:
            rank_c[c] = 1 + max(rank_c[d] for d in cadj[c])
    return comp, {s: rank_c[comp[s]] for s in order}


def audit_negative(periods, wildcard, expect_states, expect_sha):
    order, adj = reachable(tuple(periods), wildcard)
    if len(order) != expect_states:
        return False, "state count %d != %d" % (len(order), expect_states)
    if digest_of(adj) != expect_sha:
        return False, "digest mismatch"
    comp, rank = scc_and_ranks(order, adj)
    start = (0,) * len(periods)
    if start not in adj:
        return False, "initial state missing"
    for s in order:
        for lab, nxt in adj[s]:
            if nxt not in adj:
                return False, "not closed"
            if rank[nxt] > rank[s]:
                return False, "rank increases"
            if lab == -1 and rank[nxt] >= rank[s]:
                return False, "wildcard rank not strict"
            if not wildcard and rank[nxt] >= rank[s]:
                return False, "ordinary rank not strict"
    return True, "ok (%d states)" % len(order)


def main(argv):
    full = "--full" in argv
    here = os.path.dirname(os.path.abspath(__file__))
    ev_path = os.path.join(here, "evidence.json")
    if "--evidence" in argv:
        ev_path = argv[argv.index("--evidence") + 1]
    with open(ev_path) as fh:
        ev = json.load(fh)
    failures = []

    def check(cond, msg):
        print(("PASS " if cond else "FAIL ") + msg)
        if not cond:
            failures.append(msg)

    rows = {r["u"]: r for r in ev["rows"]}
    check(sorted(rows) == list(range(5, 37)), "rows u=5..36 present")
    check(ev["tail_count"] == sum(37 - u for u in range(5, 37)) == 528,
          "tail count 528")

    check(len(ev["rows"]) == 32 and ev["cap"] == CAP and ev["prefix"] == [3, 4, 5],
          "unique rows and correct prefix and cap")
    for u, row in rows.items():
        v = row["least_feasible_v"]
        mx = row["maximal_infeasible"]
        if v is not None:
            check(u <= v <= CAP, "feasible threshold in range")
        last = CAP if v is None else v - 1
        check((mx is None) == (last < u), "negative frontier present exactly when required")
        if mx is not None:
            check(mx["v"] == last, "negative frontier adjacent to feasible interval")
            p = [3, 4, 5, u, last, CAP]
            check(mx["ordinary"]["periods"] == p, "ordinary graph matches claimed instance")
            if mx["wildcard"] is not None:
                check(mx["wildcard"]["tracked_periods"] == [x for x in p if x < CAP],
                      "wildcard graph matches claimed instance")

    # Words.
    for u in sorted(rows):
        r = rows[u]
        if r["least_feasible_v"] is None:
            continue
        v = r["least_feasible_v"]
        periods = (3, 4, 5, u, v, CAP)
        pre, cyc = r["word"]["prefix"], r["word"]["cycle"]
        s1 = run_word(periods, pre)
        s2 = run_word(periods, pre + cyc)
        check(s1 is not None and s1 == s2 and gap_ok(cyc, periods),
              "word u=%d v=%d closes, gaps ok (cycle %d)" % (u, v, len(cyc)))

    # Threshold word at 36 (35 is audited under --full).
    thr = ev["threshold_20_22"]
    check(gap_ok(thr["at_36"]["cycle_word"], (3, 4, 5, 20, 22, 36)),
          "threshold word gaps ok at (20,22,36)")

    # Dominance coverage of all 528 tails.
    n_feas = n_inherit = n_bad = 0
    falsified = ev.get("falsified")
    for u in range(5, 37):
        r = rows[u]
        v_star = r["least_feasible_v"]
        mx = r["maximal_infeasible"]
        for v in range(u, 37):
            if v_star is not None and v >= v_star:
                n_feas += 1
            elif mx is not None and v <= mx["v"] and mx["wildcard"] is not None:
                n_inherit += 1
            else:
                n_bad += 1
    check(n_bad == 0 and n_feas + n_inherit == 528,
          "coverage: %d feasible-word, %d maximal-inheritance, %d bad"
          % (n_feas, n_inherit, n_bad))

    if falsified is not None:
        orig = tuple(falsified["original_periods"])
        clip = tuple(falsified["clipped_periods"])
        w = falsified["word"]
        check(gap_ok(w, orig), "counterexample word valid for original")
        check(not gap_ok(w, clip), "counterexample word invalid for clip")

    if full:
        for u in sorted(rows):
            mx = rows[u]["maximal_infeasible"]
            if mx is None:
                continue
            o = mx["ordinary"]
            ok, msg = audit_negative(o["periods"], False,
                                     o["states"], o["sha256"])
            check(ok, "ordinary negative u=%d v=%d: %s" % (u, mx["v"], msg))
            if mx["wildcard"] is not None:
                w = mx["wildcard"]
                ok, msg = audit_negative(w["tracked_periods"], True,
                                         w["states"], w["sha256"])
                check(ok, "wildcard negative u=%d v=%d: %s" % (u, mx["v"], msg))
        t35 = thr["at_35"]
        ok, msg = audit_negative([3, 4, 5, 20, 22, 35], False,
                                 t35["states"], t35["sha256"])
        check(ok, "threshold 35 negative: %s" % msg)

    print("RESULT: %s (%d failures)" % ("FAIL" if failures else "PASS",
                                        len(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
