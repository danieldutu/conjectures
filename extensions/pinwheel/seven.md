# Seven pinwheel tasks beginning with 3, 4, 5

Unrefereed computer-assisted argument. This uses the [three-task segment lemma](../../notes/pinwheel-proof.md) and extends the [six-task clipping method](cap36/). Priority is unchecked.

## Exact rule

Let the remaining four positive integer deadlines be sorted as 5 ≤ x ≤ y ≤ z ≤ w. A schedule uses one task per slot and each task must occur in every window of its specified length. Idle slots can always be filled. A schedule exists exactly when (x,y,z,w) is at least one of the following rows in **every** column.

| x | y | z | w |
|---:|---:|---:|---:|
|14|28|56|56|
|14|42|42|42|
|20|22|64|64|
|20|28|44|72|
|20|28|50|50|
|20|36|36|36|
|22|22|42|42|
|22|28|34|56|
|22|34|34|42|
|22|34|36|36|
|28|28|28|28|

Thus clipping all deadlines to 72 simultaneously preserves feasibility in this family. The fourth row fails if its last deadline is reduced to 71. It is the only minimal row requiring 72. This is a deadline cap. No upper bound on the length of a shortest repeating schedule is asserted. Other three-task prefixes remain outside this result.

## Proof by a small boundary certificate

The [certificate](seven-words.txt) contains one cyclic word per row, using A through G in deadline order. The [standalone checker](seven_verify.py) reads only those words and rows from the search. It checks every required window including wraparound. Increasing any deadline preserves a word.

For necessity, a feasible schedule can be made periodic by following the finite vector of times since last service until some state repeats. After any tail service the three prefix ages must be distinct positive integers below their deadlines. With the exception of X=(1,3,2) and Y=(2,1,3), too many tasks are due within one or two steps. The checker enumerates all prefix strings followed by one tail service of total length at most seven. Among returning transitions between these two states the only possible length below eight is six, exclusively from X to Y. Replace each inter-tail duration of eight or more by eight and leave sixes alone. This relaxation cannot lengthen any tail gap. Two sixes cannot be consecutive, including around the join. We need only this necessary condition for the exclusions.

Each reduced tail gap is even. Round each deadline down to an even integer and identify every value at least 72 with the symbol 72. The resulting sorted grid has 73,815 points, including 4 as the image of 5. All positive rows use even entries at most 72. The checker scans the grid for points outside their upward closure for which every legal one-coordinate increment by two enters that closure. These are precisely the maximal excluded points, since one can reach any larger sorted vector by increasing coordinates from right to left.

At a maximal excluded point erase all tasks marked 72 into a single wildcard. Any solution with arbitrarily large finite deadlines at these positions still requires infinitely many such marks. Track the remaining clocks in half-slots starting with full slack and allow a short transition initially. Subtract three or four, disallowing consecutive threes. A negative slack is fatal. Reset only the serviced task and reject any remaining zero. This includes all projected schedules, since the initial slack is as generous as possible. Without a wildcard give every transition weight one. Otherwise give weight one to a wildcard and zero to all other transitions.

Starting at score zero, propagate maximum accumulated weights, revisiting a state whenever its score improves. On termination the score of any successor is at least the score at its predecessor plus the transition weight. Induction therefore bounds the total weight of every path by the largest recorded score. A feasible infinite schedule would give unbounded weight. The verification gives finite maxima in all eleven cases. With fixed clocks alone the greatest bound is 20 tail steps. With wildcards the greatest is five marks. This handles simultaneous clipping and establishes necessity for unbounded input deadlines. At (20,28,44,71), rounding gives (20,28,44,70), covered by the exclusion (20,34,48,70).

## Verification

Run python3 -B extensions/pinwheel/seven_verify.py from the repository root. The program checks the witness words and derives the eleven maximal exclusions from the grid. These are internal checks.
