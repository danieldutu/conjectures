"""Run the full cap-36 frontier computation and write evidence.json.

Usage (from the repository root):
    python3 -B pinwheel/run_search.py
    python3 -B pinwheel/run_search.py --output PATH

For each row u in 5..36 this finds the least feasible v for
(3, 4, 5, u, v, 36) by binary search (feasibility is monotone in v),
stores the cyclic word at that least feasible pair, and at the maximal
infeasible pair of the row checks (a) ordinary infeasibility and
(b) the wildcard question, recording reachable-state counts and a
sha256 digest of each reachable graph instead of the graph itself.
Negative graphs are regenerated on demand by verify.py --full.

Exit status 0 = hypothesis holds for every tail (all maximal
infeasible points are wildcard-negative); 2 = a counterexample was
constructed and stored in the evidence file.
"""
import hashlib
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core  # noqa: E402


def digest_of(adj):
    h = hashlib.sha256()
    for state in sorted(adj):
        for label, nxt in sorted(adj[state]):
            h.update(("%r>%d>%r\n" % (state, label, nxt)).encode())
    return h.hexdigest()


def least_feasible_v(u):
    lo, hi, best = u, core.CAP, None
    while lo <= hi:
        mid = (lo + hi) // 2
        if core.find_cycle((3, 4, 5, u, mid, core.CAP)) is not None:
            best = mid
            hi = mid - 1
        else:
            lo = mid + 1
    return best


def maximal_entry(u, m):
    """Ordinary + wildcard negative data at maximal infeasible (u, m)."""
    cert = core.negative_certificate((3, 4, 5, u, m, core.CAP))
    ok, msg = core.check_negative_certificate(cert)
    assert ok, msg
    tracked, _idx = core.tracked_for_tail(u, m)
    walk = core.wildcard_witness(tracked)
    entry = {"v": m,
             "ordinary": {"periods": [3, 4, 5, u, m, core.CAP],
                          "states": len(cert["states"]),
                          "sha256": digest_of(cert["adj"])},
             "wildcard": None}
    if walk is None:
        wcert = core.negative_certificate(tracked, wildcard=True)
        ok, msg = core.check_negative_certificate(wcert)
        assert ok, msg
        entry["wildcard"] = {"tracked_periods": list(tracked),
                             "states": len(wcert["states"]),
                             "sha256": digest_of(wcert["adj"])}
    return entry, walk


def main(argv):
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "evidence.json")
    if "--output" in argv:
        out_path = argv[argv.index("--output") + 1]
    t0 = time.time()
    rows = []
    falsified = None
    for u in range(5, core.CAP + 1):
        v_star = least_feasible_v(u)
        row = {"u": u, "least_feasible_v": v_star,
               "word": None, "maximal_infeasible": None}
        if v_star is not None:
            prefix, cycle = core.find_cycle((3, 4, 5, u, v_star, core.CAP))
            row["word"] = {"prefix": prefix, "cycle": cycle}
            m = v_star - 1 if v_star > u else None
        else:
            m = core.CAP
        if m is not None:
            entry, walk = maximal_entry(u, m)
            row["maximal_infeasible"] = entry
            if walk is not None and falsified is None:
                original, clipped_p, word = \
                    core.counterexample_from_wildcard(u, m, walk)
                falsified = {"tail": [u, m, core.CAP],
                             "original_periods": list(original),
                             "clipped_periods": list(clipped_p),
                             "word": word}
        rows.append(row)
        print("u=%2d least_feasible_v=%s maximal=%s (%.1fs)" % (
            u, v_star,
            None if row["maximal_infeasible"] is None
            else row["maximal_infeasible"]["v"],
            time.time() - t0), flush=True)

    # Known sharpness check: last-period threshold 36 for (3, 4, 5, 20, 22).
    thr35 = core.negative_certificate((3, 4, 5, 20, 22, 35))
    ok, msg = core.check_negative_certificate(thr35)
    assert ok, msg
    _pre, cyc36 = core.find_cycle((3, 4, 5, 20, 22, 36))
    threshold = {
        "first_five": [3, 4, 5, 20, 22],
        "at_35": {"feasible": False, "states": len(thr35["states"]),
                  "sha256": digest_of(thr35["adj"])},
        "at_36": {"feasible": True, "cycle_word": cyc36},
    }

    evidence = {
        "problem": "clipping feasible (3,4,5,x,y,z) periods at cap 36",
        "cap": core.CAP,
        "prefix": [3, 4, 5],
        "tail_count": 528,
        "rows": rows,
        "threshold_20_22": threshold,
        "falsified": falsified,
        "conclusion": ("COUNTEREXAMPLE FOUND" if falsified else
                       "holds: every clipped tail (u,v,36) with a "
                       "wildcard-positive answer is feasible; equivalently "
                       "every maximal infeasible tail is wildcard-negative"),
        "elapsed_seconds": round(time.time() - t0, 1),
    }
    with open(out_path, "w") as fh:
        json.dump(evidence, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print("wrote %s" % out_path)
    print(evidence["conclusion"])
    return 2 if falsified else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
