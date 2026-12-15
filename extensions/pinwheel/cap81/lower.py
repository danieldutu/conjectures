#!/usr/bin/env python3
"""Clean-room finite rejection of the pinwheel instance (3,5,7,7,17,53,80).

This standalone certificate verifies the finite lower-bound step for the
seven-task prefix (3,5,7,7,17,53).  It is a clean-room implementation
based on the mathematical description of the age-vector antichain
argument; it makes no priority or external-validation claim.

Model
-----
For a pinwheel instance with positive integer deadlines d_0,...,d_6,
one task is served per time slot and a task of deadline d must be served
in every d consecutive slots.  The age of a task is the number of slots
since its most recent service.  If the ages just before a slot are
(a_0,...,a_6), then serving task i replaces a_i by 0 and increments
every other age by one.  The move is legal exactly when every resulting
age is strictly less than the corresponding deadline.  An idle slot
increments all seven ages and is legal under the same bounds.

Claim
-----
There is no infinite legal schedule for (3,5,7,7,17,53,80).  By
monotonicity the same holds for every coordinatewise smaller deadline
vector.

Proof
-----
Suppose an infinite legal schedule exists.  Task index 6 (deadline 80)
is served infinitely often because its deadline is finite.  Choose a
service of task 6 that occurs after every task has been served at least
once.  Immediately after that slot, task 6 has age 0 and every other
task has age at least one.  Relaxing those six ages downward to 1 can
only help: if a legal continuation exists from a state, it exists from
any componentwise younger state, because the age update (increment all
except the served age, reset that one to 0) is monotone in the age
vector and the legality inequalities are upward closed in ages.  Thus
it suffices to prove that the relaxed start state

    (1, 1, 1, 1, 1, 1, 0)

has no legal path of arbitrary length.

An idle move is never needed.  Its successor is componentwise older
than or equal to the successor of serving task 5 (deadline 53): both
increment the first five ages and the seventh age, while serving task 5
resets the sixth age to 0 instead of incrementing it.  If an idle move
is legal, serving task 5 is legal as well.  Therefore we keep only
service moves.

We compute the exact reachable frontier layer by layer.  A state is
written as a first-five age key k = (a_0,...,a_4) and a pair
(f,g) = (a_5,a_6) for task indices 5 and 6.  For each key k separately,
keep only the coordinatewise minimal pairs (f,g): the Pareto antichain.
If two states share k and (f',g') <= (f,g), every future service
sequence available from (k,f,g) is available from (k,f',g') and
produces coordinatewise no older ages (monotonicity).  Thus discarding
dominated pairs does not lose any reachable continuation.  Across
different keys we retain separate antichains; however, the invariant
below shows that every true reachable state is dominated in all seven
coordinates by some retained state, whose key may differ.

Induction on the number of elapsed slots:

* At time 0, the relaxed start is retained (and equals itself).
* Assume every reachable state after t slots is dominated by some
  retained state y in the layer-t frontier.  Consider a legal step
  serving task i from a reachable state x.  Since y <= x coordinatewise
  and the same service is legal at x, it is also legal at y; let y' be
  its successor.  Monotonicity gives y' <= x'.  Before pruning, y' is
  inserted under its exact first-five key.  After Pareto pruning of that
  key's pairs, a retained state z remains with z <= y' <= x'; this z is
  in layer t+1.  For an idle step, serving task 5 at y yields a state
  y' <= x' by the preceding observation, and the same argument applies.

Consequently, if the frontier becomes empty after some finite number
of slots, no path of that length exists from the relaxed start, so no
infinite schedule exists for (3,5,7,7,17,53,80).  This script performs
the calculation and asserts that the frontier empties.  It uses only
Python's standard library, reads no files, and needs no external data.

Run:
    python3 -B lower.py
"""

import sys

if not __debug__:
    sys.exit("error: lower.py refuses optimized mode (-O); assertions are required")
if sys.version_info < (3, 9):
    sys.exit("error: Python 3.9 or newer is required")

# Sorted deadline vector and the relaxed start after a service of task 6.
DEADLINES = (3, 5, 7, 7, 17, 53, 80)
START_KEY = (1, 1, 1, 1, 1)
START_PAIR = (1, 0)

D0, D1, D2, D3, D4, D5, D6 = DEADLINES


def pareto_prune(pairs):
    """Return the coordinatewise-minimal pairs (f, g) in increasing f order.

    The output has strictly decreasing second coordinates.  Every input
    pair is dominated by some output pair.
    """
    ordered = sorted(set(pairs))
    kept = []
    best_g = None
    for f, g in ordered:
        if best_g is None or g < best_g:
            kept.append((f, g))
            best_g = g
    assert kept
    for i in range(1, len(kept)):
        assert kept[i - 1][0] < kept[i][0]
        assert kept[i - 1][1] > kept[i][1]
    return tuple(kept)


def next_layer(frontier):
    """Compute the Pareto-pruned frontier one slot later."""
    buckets = {}

    def add(key, f, g):
        bucket = buckets.get(key)
        if bucket is None:
            buckets[key] = [(f, g)]
        else:
            bucket.append((f, g))

    for key, pairs in frontier.items():
        a0, a1, a2, a3, a4 = key
        assert 0 <= a0 < D0 and 0 <= a1 < D1 and 0 <= a2 < D2
        assert 0 <= a3 < D3 and 0 <= a4 < D4
        for f, g in pairs:
            assert 0 <= f < D5 and 0 <= g < D6

        # Serve task index 0 (deadline 3).
        if a1 + 1 < D1 and a2 + 1 < D2 and a3 + 1 < D3 and a4 + 1 < D4:
            nk = (0, a1 + 1, a2 + 1, a3 + 1, a4 + 1)
            for f, g in pairs:
                if f + 1 < D5 and g + 1 < D6:
                    add(nk, f + 1, g + 1)

        # Serve task index 1 (deadline 5).
        if a0 + 1 < D0 and a2 + 1 < D2 and a3 + 1 < D3 and a4 + 1 < D4:
            nk = (a0 + 1, 0, a2 + 1, a3 + 1, a4 + 1)
            for f, g in pairs:
                if f + 1 < D5 and g + 1 < D6:
                    add(nk, f + 1, g + 1)

        # Serve task index 2 (deadline 7).
        if a0 + 1 < D0 and a1 + 1 < D1 and a3 + 1 < D3 and a4 + 1 < D4:
            nk = (a0 + 1, a1 + 1, 0, a3 + 1, a4 + 1)
            for f, g in pairs:
                if f + 1 < D5 and g + 1 < D6:
                    add(nk, f + 1, g + 1)

        # Serve task index 3 (deadline 7).
        if a0 + 1 < D0 and a1 + 1 < D1 and a2 + 1 < D2 and a4 + 1 < D4:
            nk = (a0 + 1, a1 + 1, a2 + 1, 0, a4 + 1)
            for f, g in pairs:
                if f + 1 < D5 and g + 1 < D6:
                    add(nk, f + 1, g + 1)

        # Serve task index 4 (deadline 17).
        if (
            a0 + 1 < D0
            and a1 + 1 < D1
            and a2 + 1 < D2
            and a3 + 1 < D3
        ):
            nk = (a0 + 1, a1 + 1, a2 + 1, a3 + 1, 0)
            for f, g in pairs:
                if f + 1 < D5 and g + 1 < D6:
                    add(nk, f + 1, g + 1)

        if (
            a0 + 1 < D0
            and a1 + 1 < D1
            and a2 + 1 < D2
            and a3 + 1 < D3
            and a4 + 1 < D4
        ):
            nk = (a0 + 1, a1 + 1, a2 + 1, a3 + 1, a4 + 1)

            # Serve task index 5 (deadline 53): f resets, g increments.
            # Only the least seventh-task age g can matter.
            min_g = pairs[-1][1]
            assert all(g >= min_g for _, g in pairs)
            if min_g + 1 < D6:
                add(nk, 0, min_g + 1)

            # Serve task index 6 (deadline 80): g resets, f increments.
            # Only the least sixth-task age f can matter.
            min_f = pairs[0][0]
            assert all(f >= min_f for f, _ in pairs)
            if min_f + 1 < D5:
                add(nk, min_f + 1, 0)

    pruned = {}
    for key, pairs in buckets.items():
        pruned[key] = pareto_prune(pairs)
    return pruned


def main():
    assert tuple(sorted(DEADLINES)) == DEADLINES
    assert START_KEY == (1,) * 5
    assert 0 <= START_PAIR[0] < D5 and 0 <= START_PAIR[1] < D6

    frontier = {START_KEY: (START_PAIR,)}
    states = 1
    empty_step = None
    for step in range(1, 256):
        frontier = next_layer(frontier)
        states += sum(len(pairs) for pairs in frontier.values())
        if not frontier:
            empty_step = step
            break

    assert empty_step is not None, "frontier was still nonempty after 255 steps"
    assert empty_step == 255, f"expected empty frontier at step 255, got {empty_step}"
    print("Rejected pinwheel instance", DEADLINES)
    print("Relaxed start:", START_KEY + START_PAIR)
    print("Frontier empty after", empty_step, "steps")
    print("Total retained antichain states processed:", states)
    print("PASS: no infinite schedule exists for", DEADLINES)


if __name__ == "__main__":
    main()
