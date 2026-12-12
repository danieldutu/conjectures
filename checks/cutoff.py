#!/usr/bin/env python3
"""Stress test for the low-weight core of notes/cutoff-proof.md.

For each n, let m = n + 4.  Every relevant group is a distinct-part
partition of m, read as the support of an m-bit extension E.  Candidates
are generated directly from the one-bit deletions of E: keep a deletion
only when it is a padded word (support inside 1..n, i.e. the last three
bits zero) of weight at least two (singletons excluded).  Groups tested:

* pairs (i, m - i) for 3 <= i <= floor((n + 3) / 2);
* triples (1, j, d) with d = n + 3 - j, for 2 <= j <= s + 1 when n = 2s,
  and for j in {2, 3} when n is odd (the two groups used by the proof).

A compatible selection picks one candidate per group so that the
one-deletion balls of the stripped length-n words are pairwise disjoint.
The proof claims no such selection exists.  This script also checks that
the generated candidates are exactly the A/B/C pairs and the listed
triples/pairs of the proof, and that stripped and padded disjointness
agree on these candidates.

Usage: python3 -B checks/cutoff.py [START END]   (default: 4 28)
Exit status 0 iff every tested n is infeasible and all checks pass.
Standard library only; no imports from other project code.
"""

import sys
import time


def extension_deletions(partition, m):
    """Distinct supports of the length-(m-1) one-bit deletions of E."""
    out = set()
    for deleted in range(1, m + 1):
        out.add(tuple(p - 1 if p > deleted else p
                      for p in partition if p != deleted))
    return out


def candidates(partition, n, m):
    """Padded, weight >= 2 deletions of the extension, sorted."""
    kept = [s for s in extension_deletions(partition, m)
            if len(s) >= 2 and s[-1] <= n]
    return sorted(kept)


def deletion_ball(support, length):
    """Deletion outputs (as supports) of a word of the given length."""
    return {tuple(p if p < d else p - 1 for p in support if p != d)
            for d in range(1, length + 1)}


def valid_support(support, n):
    return (len(support) >= 2
            and all(1 <= p <= n for p in support)
            and all(a < b for a, b in zip(support, support[1:])))


def expected_pair(i, m, n):
    raw = [(i, m - i), (i, m - i - 1), (i - 1, m - i - 1)]  # A_i, B_i, C_i
    return sorted(s for s in raw if valid_support(s, n))


def expected_triple(j, d, n):
    raw = [(1, j, d), (1, j, d - 1), (1, j - 1, d - 1),
           (j - 1, d - 1), (1, d - 1), (1, j)]
    return sorted({s for s in raw if valid_support(s, n)})


def groups_for(n):
    m = n + 4
    groups = []
    for i in range(3, (n + 3) // 2 + 1):
        groups.append(("pair(%d,%d)" % (i, m - i), (i, m - i), i, None))
    if n % 2 == 0:
        js = range(2, n // 2 + 2)
    else:
        js = (2, 3) if n >= 5 else ()
    for j in js:
        d = n + 3 - j
        groups.append(("triple(1,%d,%d)" % (j, d), (1, j, d), j, d))
    return groups, m


def search(masks):
    """MRV backtracking search for a pairwise compatible selection.

    masks[g] holds one output-bitmask per candidate of group g.
    Returns (selection or None, nodes explored).  Deterministic.
    """
    choice = [None] * len(masks)
    nodes = [0]

    def dfs(assigned, used):
        nodes[0] += 1
        if assigned == len(masks):
            return True
        best_g, best_ok = -1, None
        for g in range(len(masks)):
            if choice[g] is not None:
                continue
            ok = [c for c, mask in enumerate(masks[g]) if not mask & used]
            if not ok:
                return False
            if best_ok is None or len(ok) < len(best_ok):
                best_g, best_ok = g, ok
                if len(ok) == 1:
                    break
        for c in best_ok:
            choice[best_g] = c
            if dfs(assigned + 1, used | masks[best_g][c]):
                return True
            choice[best_g] = None
        return False

    found = dfs(0, 0)
    return (list(choice) if found else None), nodes[0]


def padded_mismatches(all_cands, n):
    """Count candidate pairs where stripped/padded disjointness differ."""
    stripped = [[deletion_ball(s, n) for s in cands] for cands in all_cands]
    padded = [[deletion_ball(s, n + 3) for s in cands] for cands in all_cands]
    bad = 0
    for a in range(len(all_cands)):
        for b in range(a + 1, len(all_cands)):
            for i, sa in enumerate(stripped[a]):
                for j, sb in enumerate(stripped[b]):
                    if bool(sa & sb) != bool(padded[a][i] & padded[b][j]):
                        bad += 1
    return bad


def test_n(n):
    groups, m = groups_for(n)
    flaws = []
    all_cands = []
    for label, partition, p, q in groups:
        if sum(partition) != m or not valid_support(partition, m):
            flaws.append("%s: bad partition %s" % (label, partition))
        got = candidates(partition, n, m)
        want = expected_pair(p, m, n) if q is None else expected_triple(p, q, n)
        if got != want:
            flaws.append("%s: candidates %s != proof list %s"
                         % (label, got, want))
        if not got:
            flaws.append("%s: no padded weight>=2 candidate" % label)
        all_cands.append(got)
    bad = padded_mismatches(all_cands, n)
    if bad:
        flaws.append("stripped/padded disjointness differs on %d pairs" % bad)
    # Bitmask each candidate's stripped deletion ball, then search.
    index = {}
    masks = []
    for cands in all_cands:
        group_masks = []
        for s in cands:
            mask = 0
            for out in deletion_ball(s, n):
                mask |= 1 << index.setdefault(out, len(index))
            group_masks.append(mask)
        masks.append(group_masks)
    selection, nodes = search(masks)
    return groups, all_cands, selection, nodes, flaws


def main(argv):
    start, end = (int(argv[1]), int(argv[2])) if len(argv) == 3 else (4, 28)
    if len(argv) not in (1, 3) or start > end:
        print("usage: cutoff.py [START END]", file=sys.stderr)
        return 2
    t0 = time.monotonic()
    failures = 0
    for n in range(start, end + 1):
        groups, all_cands, selection, nodes, flaws = test_n(n)
        counts = ",".join(str(len(c)) for c in all_cands)
        if selection is None:
            verdict = "INFEASIBLE"
        else:
            verdict = "FEASIBLE"
            failures += 1
            for (label, _, _, _), cands, c in zip(groups, all_cands, selection):
                print("  counterexample %s -> %s" % (label, cands[c]))
        if flaws:
            failures += 1
            verdict += "+FLAWS"
            for flaw in flaws:
                print("  flaw n=%d: %s" % (n, flaw))
        print("n=%d groups=%d candidates=[%s] nodes=%d %s"
              % (n, len(groups), counts, nodes, verdict))
    elapsed = time.monotonic() - t0
    print("tested n=%d..%d in %.2fs: %s"
          % (start, end, elapsed, "FAIL" if failures else "all infeasible"))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
