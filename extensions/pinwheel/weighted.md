# A three-task frontier from two transition costs

**Conditional lemma, unrefereed.** This isolates the assumptions behind the [argument for $(3,4,5)$](../../notes/pinwheel-proof.md). It does not assert that every pair of costs comes from an integer pinwheel prefix.

Assume that a prefix has exactly two recurrent age vectors $X,Y$ immediately after free slots. The minimum distances between successive free slots, including the closing slot, are
$$
\begin{pmatrix}L&S\\ L&L\end{pmatrix},\qquad 0<S<L.
$$
Rows and columns are ordered $X,Y$. Each entry must be attained by a legal prefix segment joining its indicated states. Because an age vector contains the information needed to check the next slot, such segments concatenate along any walk. A closed walk gives a cyclic word. Conversely a feasible combined schedule can be made cyclic by repeating a block between equal full age vectors. Replacing each segment by a shortest one with the same endpoints can only shorten the gaps of the appended tasks.

Set $P=S+L$. For three appended tasks with sorted positive integer periods $x\le y\le z$, feasibility is equivalent to being coordinatewise at least one of the tails in this table.

| Row | Tail | Labels | States | Outgoing costs |
| --- | --- | --- | --- | --- |
| 1 | $(P,2P,2P)$ | `DEDF` | `XYXY` | $S,L,S,L$ |
| 2 | $(\max(P+S,2L),P+L,2P+L)$ | `FDEDE` | `XYXXY` | $S,L,L,S,L$ |
| 3 | $(P+L,P+L,P+L)$ | `DEF` | `XYX` | $S,L,L$ |
| 4 | $(P+S,P+L,3P)$ | `FDEDDE` | `XYXYXY` | $S,L,S,L,S,L$ |

Label the free slots $D,E,F$ in period order. Each state in the table belongs to the corresponding labeled slot. Take the edge from the last state back to the first as well. Adding the edge lengths between consecutive copies of each label, including across the join, gives the indicated maximum gaps. In particular the two $D$ gaps in row 2 cost $2L$ and $P+S$.

If $L\le2S$, row 2 covers row 4, leaving three minimal tails. This includes $S=6,L=8$, the [original slice](../../notes/pinwheel-proof.md). If $L>2S$, all four rows are incomparable. For example $S=1,L=3$ gives rows 2 and 4 equal to $(6,7,11)$ and $(5,7,12)$ respectively. The transition at $L=2S$ arises from the **two-step** $D$ gap in row 2. For $S=L$ the problem instead divides every appended deadline by $L$ and rounds down, as in the [constant-spacing reduction](README.md#appending-any-number-of-tasks).

## Lower bounds from overlapping gaps

Call an $X\to Y$ transition short. Two shorts cannot touch. The minimum possible costs of 2 through 6 consecutive edges are
$$
P,\quad P+S,\quad 2P,\quad 2P+S,\quad 3P.
$$
A three-edge gap costing **less** than $P+L$ must use the pattern $SLS$. A five-edge gap costing less than $2P+L$ must use $SLSLS$. In each case any other pattern loses at least one short.

Since $D$ must sometimes have another label between copies, $x\ge P$. If $x<P+S$, then $D$ must occur in every two consecutive tail slots. Each $F$ has $D$ on either side, forcing an $E$ gap of at least four steps. Thus $y\ge2P$ and row 1 applies.

Row 3 covers $x\ge P+L$. Row 1 also covers $y\ge2P$. In the remaining case $P+S\le x<P+L$ and $y<2P$, every three consecutive tail slots must include $D$ and $E$. Hence a neighborhood centered at $F$ is either `DEFDE` (I) or `EDFED` (II). Indeed the three triples containing that $F$ all need both letters. The two three-step gaps of $D,E$ begin one step apart, so cannot both start short. This forces $y\ge P+L$.

Assume for contradiction that $z<2P+L$. Since $3P>2P+L$, successive copies of $F$ are separated by 3, 4 or 5 tail steps. Index the current copy by 0 and index each edge by its starting slot.

- In II the $D$ gap from $-1$ to 2 forces short edges at $-1$ and 1, hence long edges at 0 and 2. A five-step return of $F$ would require a short at 0. For a return at 3 the triple ending there is `EDF`, so the next $D$ after 2 is at 5. For a return at 4 the triple ending there is `DEF`, again putting the next $D$ at 5. Both returns require a short at 2.
- Consequently every $F$ is I. The $D$ gap from $-2$ to 1 forces a short at 0, hence a long at 1. A return at 3 would put the next $D$ at 4 and require a short at 1. A return at 4 needs a $D$ already at 2, occupied by $E$. A return at 5 forces short edges at 0, 2 and 4, while the $D$ gap from 3 to 6 needs a short at 3.

No return remains. Thus $z\ge2P+L$. If $x\ge2L$, row 2 applies.

## The fourth row

Suppose now that $x<2L$, which requires $L>2S$ since $x\ge P+S$. A two-step $D$ gap cannot use two long edges. We claim that $z\ge3P$. Otherwise successive copies of $F$ are again 3, 4 or 5 steps apart, though we no longer have a constraint on the pattern of a five-step return.

In I, edge 1 is long, with $D$ at 1 and $E$ at 2. The next $D$ can only be at 3 or 4. A gap to 4 would have to start short, so $D$ is at 3 and edge 2 must be short. There is no room for an $F$ at 3. If $F$ returns at 4 it is of type II, preceded by $E,D$. If it returns at 5 it is of type I, preceded by $D,E$. Either way the next $D$ is at 6, requiring a short edge at 3, adjacent to the short edge at 2. Thus I cannot occur.

Only II remains, with $E$ at 1, $D$ at 2 and edge 2 long. A return at 3 forces the next $D$ at 5 and a short at 2. A return at 4 would need $E$ at 2. A return at 5 puts $E$ at 3 and $D$ at 4 and 7. The gap from 2 to 4 needs a short at 3, while the gap from 4 to 7 needs a short at 4. These cannot coexist. Hence $z\ge3P$, giving row 4 and completing the proof.

## Bounded check

Run `python3 -B extensions/pinwheel/weighted.py` from the repository root with Python 3.9 or later. For the 28 pairs $1\le S<L\le8$ it reads the four walks above, measures every cyclic gap and covers all sorted triples $1\le x\le y\le z\le3P$ by monotonicity. There are 134,064 cases across these pairs. The checker searches the elapsed-time graph at the four positive examples and at each maximal rejected triple in the box, 124 rejections altogether. A transition charges its cost to each age, allowing equality only for the task now served. A cycle erases any initial underestimation of ages because every finite-deadline task must occur on it. The unbounded conclusion rests on the hand argument.
