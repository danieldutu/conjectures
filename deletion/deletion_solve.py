"""Exact optima for one or more lengths, with deterministic JSON output.

Run python3 -B deletion/deletion_solve.py --ns 4,5,6 --out replay.json
Node limits are deterministic stopping points; a run that hits a limit
reports status "limit" and claims no optimum.
"""

from __future__ import annotations

import argparse
import json
import sys

from deletion_exact import solve_delta, solve_generic
from deletion_model import (
    admissible_words,
    below_layer,
    construction_words,
    distinct_partitions_q,
    top_layer,
)


def solve_one(n, generic_node_limit, delta_node_limit, run_delta):
    m = n + 4
    q = distinct_partitions_q(m)
    generic = solve_generic(n, node_limit=generic_node_limit)
    entry = {
        "n": n,
        "m": m,
        "q": q,
        "predicted": q - 3,
        "n_admissible": len(admissible_words(n)),
        "n_top": len(top_layer(n)),
        "n_below": len(below_layer(n)),
        "construction": construction_words(n),
        "construction_size": len(construction_words(n)),
        "construction_is_code": generic["construction_is_code"],
        "top_is_code": generic["top_is_code"],
        "status": generic["status"],
        "optimum": generic["optimum"],
        "best_size": generic["best_size"],
        "best_words": generic["best_words"],
        "generic": {
            "method": "max-clique branch-and-bound with coloring bounds (MCQ)",
            "status": generic["status"],
            "nodes": generic["nodes"],
            "root_color_bound": generic["root_color_bound"],
        },
    }
    if generic["status"] == "proven":
        entry["hypothesis"] = (
            "holds" if generic["optimum"] == q - 3 else "refuted")
    else:
        entry["hypothesis"] = "undecided_limit"
    if run_delta:
        delta = solve_delta(n, node_limit=delta_node_limit)
        entry["delta"] = {
            "method": "branch-and-bound maximising |B|-|H(B)| over below words",
            "status": delta["status"],
            "delta": delta["delta"],
            "nodes": delta["nodes"],
            "best_below_size": delta.get("best_below_size"),
            "blocked_top": delta.get("blocked_top"),
            "best_below_words": delta.get("best_below_words", []),
        }
    return entry


def write_results(entries, out_path):
    entries = sorted(entries, key=lambda e: e["n"])
    payload = {"results": entries}
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=1, sort_keys=True)
        fh.write("\n")
    return payload


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ns", default="4,5,6",
                        help="comma-separated lengths, e.g. 4,5,6")
    parser.add_argument("--out", default="deletion/results.json")
    parser.add_argument("--merge", nargs="*", default=None,
                        help="merge existing per-length result files instead")
    parser.add_argument("--generic-node-limit", type=int, default=2000000)
    parser.add_argument("--delta-node-limit", type=int, default=400000)
    parser.add_argument("--delta-upto", type=int, default=6,
                        help="also run the delta solver for n <= this value")
    args = parser.parse_args(argv)

    if args.merge is not None:
        entries = []
        for path in args.merge:
            with open(path, "r", encoding="utf-8") as fh:
                entries.extend(json.load(fh)["results"])
        write_results(entries, args.out)
        print("merged %d entries -> %s" % (len(entries), args.out))
        return 0

    entries = []
    for token in args.ns.split(","):
        token = token.strip()
        if not token:
            continue
        n = int(token)
        entry = solve_one(n, args.generic_node_limit,
                          args.delta_node_limit, n <= args.delta_upto)
        entries.append(entry)
        print("n=%d status=%s optimum=%r best_size=%d predicted=%d "
              "generic_nodes=%d delta=%s"
              % (n, entry["status"], entry["optimum"], entry["best_size"],
                 entry["predicted"], entry["generic"]["nodes"],
                 entry.get("delta", {}).get("status", "not_run")))
    write_results(entries, args.out)
    print("wrote %s" % args.out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
