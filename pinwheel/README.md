# A sharp cap for the prefix (3, 4, 5)

**The search supports clipping at 36 for all sorted tails.** The [written argument](../notes/pinwheel-proof.md) gives a stronger classification, including instances whose longest deadline is shorter than 36. This directory addresses the original clipping question independently.

## How to cover unbounded deadlines

If the last period is at most 36 there is nothing to change. Otherwise the clipped instance has the form $(3,4,5,u,v,36)$, where $5\le u\le v\le36$. This leaves 528 pairs.

For each pair we compare two decisions. Can we schedule all six tasks with their clipped periods? If we erase the tasks with clipped period 36, can we schedule the rest and leave infinitely many free slots?

The second decision tells us whether **any** feasible original tuple clips to that pair. Erasing the omitted tasks from such a tuple leaves infinitely many free slots. Conversely, an infinite schedule with recurrent free slots gives a closed walk containing a free slot in the finite graph of task ages. Repeat the walk once for each omitted task, rotating the free slots among them, and repeat the resulting word forever. We may set every omitted period to the larger of 36 and that word's length.

## Search results

For each $u$ the two decisions have identical thresholds. Enlarging $v$ only relaxes a deadline. At 36 the second decision may also erase one more task, which preserves any existing free slots.

| $u$ | Least feasible $v$ | Largest infeasible $v$ in this row |
|---|---|---|
| 5–13 | None | 36 |
| 14–19 | 28 | 27 |
| 20–21 | 22 | 21 |
| 22–36 | $u$ | None |

The stored cycles cover 204 pairs. In the 17 rows with negative cases, the last infeasible pair admits no recurrent free slot after erasure. By monotonicity these cover the remaining 324 pairs. This also reproduces [the known threshold](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) for $(3,4,5,20,22,z)$. Period 35 fails in a graph of 56,284 reachable states. Period 36 works.

## What gets verified

A state records the slots since each task last ran. Start at zero, reset the selected task and increment all other ages. Reject a move if any age reaches its deadline. A free slot increments every age. An ordinary infinite schedule exists exactly when a cycle is reachable. Infinitely many free slots are possible exactly when a free transition lies inside a reachable strongly connected component.

[The evidence](evidence.json) stores cyclic words, graph sizes and SHA-256 digests. The quick checker verifies the words and coverage. The full checker rebuilds each negative graph from scratch, matches the digests and verifies ranks on every legal move. Ranks must strictly decrease on every ordinary move in a graph proving infeasibility. To rule out recurrent free slots, ranks may stay constant on ordinary moves but must decrease on free slots.

Run from the root with Python 3.9 or later.

```sh
python3 -B pinwheel/test_pinwheel.py
python3 -B pinwheel/verify.py --full
python3 -B checks/pinwheel.py
python3 -B checks/frontier.py
```

[The second implementation](../checks/pinwheel.py) searches for free slots first. It needs only two minimal positive pairs and three maximal negative pairs. [The segment checker](../checks/segments.py) separately verifies the two-state reduction behind the written argument. To regenerate the original evidence, run `python3 -B pinwheel/run_search.py --output PATH` with a fresh output path.
