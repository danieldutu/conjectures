"""Independent checker: LCS-based verification of results.json.

This module deliberately imports nothing from the solver modules.  Two
distinct words share a one-deletion output iff their longest common
subsequence has length n-1, so a family is a code iff every pair has
LCS length at most n-2.  q(m) is recomputed by generating distinct-part
partitions recursively, and the top-layer size by enumerating subsets.
"""

from __future__ import annotations

import json
import sys


def lcs_length(a, b):
    prev = [0] * (len(b) + 1)
    for ca in a:
        cur = [0] * (len(b) + 1)
        for j, cb in enumerate(b, start=1):
            if ca == cb:
                cur[j] = prev[j - 1] + 1
            else:
                cur[j] = max(prev[j], cur[j - 1])
        prev = cur
    return prev[len(b)]


def position_sum(word):
    return sum(i + 1 for i, ch in enumerate(word) if ch == "1")


def count_distinct_partitions(m):
    count = [0]

    def rec(remaining, smallest):
        if remaining == 0:
            count[0] += 1
            return
        for part in range(smallest, remaining + 1):
            rec(remaining - part, part + 1)

    rec(m, 1)
    return count[0]


def count_top(n):
    m = n + 4
    count = [0]

    def rec(pos, remaining):
        if remaining == 0:
            count[0] += 1
            return
        if pos > n or remaining < 0:
            return
        rec(pos + 1, remaining)
        if pos <= remaining:
            rec(pos + 1, remaining - pos)

    rec(1, m)
    return count[0]


def top_words(n):
    words = []

    def rec(pos, remaining, chosen):
        if pos > n:
            if remaining == 0:
                words.append(tuple(chosen))
            return
        rec(pos + 1, remaining, chosen)
        if pos <= remaining:
            chosen.append(pos)
            rec(pos + 1, remaining - pos, chosen)
            chosen.pop()

    rec(1, n + 4, [])
    result = []
    for support in words:
        result.append(
            "".join("1" if i + 1 in support else "0" for i in range(n)))
    return result


def valid_word(word, n, m):
    return (
        isinstance(word, str)
        and len(word) == n
        and all(ch in "01" for ch in word)
        and position_sum(word) <= m
    )


def pair_ok(words, n):
    for i in range(len(words)):
        for j in range(i + 1, len(words)):
            if lcs_length(words[i], words[j]) > n - 2:
                return False
    return True


def check_entry(entry):
    errors = []
    n = entry["n"]
    m = n + 4
    if entry.get("m") != m:
        errors.append("m!=n+4")
    q = count_distinct_partitions(m)
    if entry.get("q") != q:
        errors.append("q mismatch: entry %r recomputed %r" % (entry.get("q"), q))
    predicted = q - 3
    if entry.get("predicted") != predicted:
        errors.append("predicted mismatch")
    n_top = count_top(n)
    if entry.get("n_top") != n_top:
        errors.append("n_top mismatch")
    if n_top != q - 5:
        errors.append("top layer size is not q-5")

    for label in ("construction", "best_words"):
        words = entry.get(label, [])
        if len(set(words)) != len(words):
            errors.append(label + " has duplicates")
        if not all(valid_word(w, n, m) for w in words):
            errors.append(label + " has an invalid word")
        elif not pair_ok(words, n):
            errors.append(label + " is not a deletion code (LCS check)")

    if entry.get("construction_size") != len(entry.get("construction", [])):
        errors.append("construction_size mismatch")
    if entry.get("status") == "proven":
        if entry.get("optimum") != len(entry.get("best_words", [])):
            errors.append("proven optimum != len(best_words)")
        if entry.get("optimum") != predicted:
            errors.append("HYPOTHESIS REFUTED AT n=%d: optimum %r != q-3 %d"
                          % (n, entry.get("optimum"), predicted))
    delta = entry.get("delta")
    if delta and delta.get("status") == "proven":
        b_words = delta.get("best_below_words", [])
        if not all(valid_word(w, n, m) and position_sum(w) < m for w in b_words):
            errors.append("delta best_below_words not all below the top layer")
        elif not pair_ok(b_words, n):
            errors.append("delta best_below_words is not a code (LCS check)")
        else:
            tops = top_words(n)
            blocked = sum(
                1 for t in tops
                if any(lcs_length(t, b) == n - 1 for b in b_words))
            if len(b_words) - blocked != delta.get("delta"):
                errors.append("delta value mismatch")
            if entry.get("status") == "proven" and delta.get("delta") is not None:
                if n_top + delta["delta"] != entry.get("optimum"):
                    errors.append("n_top+delta != optimum")
    return errors


def main(argv):
    path = argv[1] if len(argv) > 1 else "deletion/results.json"
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    entries = data["results"] if isinstance(data, dict) else data
    failed = False
    for entry in sorted(entries, key=lambda e: e["n"]):
        errors = check_entry(entry)
        verdict = "PASS" if not errors else "FAIL"
        if errors:
            failed = True
        print("n=%d %s optimum=%r predicted=%r %s"
              % (entry["n"], verdict, entry.get("optimum"),
                 entry.get("predicted"), "; ".join(errors)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
