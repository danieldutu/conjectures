# The complete six-task frontier above (3, 4, 5)

**Proposed theorem · unrefereed.** One task runs in each slot. A task of period $p$ must occur in every $p$ consecutive slots. For integers $5\le x\le y\le z$, the instance $(3,4,5,x,y,z)$ is feasible exactly when $(x,y,z)$ dominates at least one of the following triples coordinate by coordinate.

| First three periods | Minimal tail | Cycle length |
| --- | --- | --- |
| 3, 4, 5 | **14, 28, 28** | 28 |
| 3, 4, 5 | **20, 22, 36** | 36 |
| 3, 4, 5 | **22, 22, 22** | 42 |

In particular, clipping all periods to 36 is safe on this slice and 36 is sharp. The middle example and its sharp last period are due to [MathIsEvenEasier](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample). The proposed extension is the characterization with **all three tail periods varying**. The unrestricted six-task problem is outside this argument.

## Three schedules suffice

Write $A,B,C,D,E,F$ in order of the given periods. The following cyclic words, in table order, have exactly the stated maximum gaps, including the wraparound gap.

```text
BACABDACBABCAFBACABDACBABCAE
ACBABCAFBACABDACBABCAEBACABCADBACABE
BACABFACBABCADBACABEACBABCAFBACABDACBABCAE
```

Increasing a period preserves every valid schedule. This proves sufficiency.

## Only two states matter

Consider a **tail slot**, one hosting $D,E$ or $F$. We may work with a periodic schedule. Indeed, after every task has appeared, the six ages, or times since last execution, take finitely many values. Repeating the nonempty block between two identical age vectors gives a valid cycle. No task can be missing from the block since its age would increase.

Immediately after a tail slot, the ages of $A,B,C$ are distinct positive integers strictly below $3,4,5$ respectively. Of eight triples only two can continue indefinitely. Each task due within the next $h$ slots needs its own slot, so at most $h$ tasks may be due then.

- At $(1,2,3)$ all three tasks are due within two slots. At $(1,2,4)$ the same is true.
- At $(1,3,4),(2,1,4),(2,3,1),(2,3,4)$ at least two are due next.
- This leaves $X=(1,3,2)$ and $Y=(2,1,3)$.

Distances below include the next tail slot. The shortest transitions, with a dot standing for that slot, are

| From | To $X$ | To $Y$ |
| --- | --- | --- |
| $X$ | 8 · `BACABCA.` | 6 · `BACAB.` |
| $Y$ | 8 · `ACBABCA.` | 8 · `ACBACAB.` |

To check minimality, the deadlines from $X$ force `BAC` in slots 1 through 3. Now $A$ and $B$ are both due by 5, so slots 4 and 5 must be `AB` or `BA`. A tail at slot 6 can only end in $Y$. Slot 7 would need $C$ in slot 5 or 4 to end in $X$ or $Y$. From $Y$, $A,C,B$ are due by slots 1, 2 and 3 respectively. This forces `ACB` and makes $A$ due again at 4. A tail in slot 5 gives $(1,2,3)$. A tail at 6 would need $C$ at 4 or 3. At 7 it would need $B$ or $C$ at 4. The table gives paths attaining every minimum. [Recompute the transitions](../checks/segments.py).

Call an $X$ to $Y$ transition short, even if a particular schedule spends more than six slots on it. Two short transitions cannot be consecutive. All others cost at least eight slots. Hence two, three, four, five and six successive transitions cost at least **14, 20, 28, 34 and 42** slots, respectively. Three costing at most 21 must be short, long, short. Five costing at most 35 must alternate starting and ending short.

## Why nothing else fits

Index just the tail slots. A gap of two in this index means two transitions, with all the intervening prefix tasks still counted in real time.

1. If $x<14$, even one intervening tail task between two $D$ occurrences is impossible.
2. If $14\le x<20$, two consecutive tail slots must include $D$. Around any $F$, the preceding and following tail slots are then both $D$. The nearest $E$ on either side spans at least four transitions, so $y\ge28$.
3. For $x\ge22$, the third row already applies. It remains to consider $20\le x\le21$. If $y\ge28$ the first row applies. Otherwise $D$ and $E$ must each occur in every three consecutive tail slots, because four transitions cost at least 28.

In this last case, every $F$ sits in one of two five-letter blocks. Each of the three overlapping triples containing that $F$ has to contain both $D$ and $E$.

```text
type I     D E F D E
type II    E D F E D
```

The two three-transition gaps of $D$ and $E$ start one step apart. They cannot both cost at most 21, since both would have to start short. Thus $y\ge22$.

Suppose $z\le35$. Number the current $F$ as tail slot 0. The next $F$ is at slot 3, 4 or 5.

- **Type II is impossible.** The $D$ gap from $-1$ to 2 forces short, long, short. Thus the transitions starting at 0 and 2 are long. A next $F$ at 5 is impossible because five transitions would have to start short. If the next $F$ is at 3, it is preceded by $E,D$ at 1 and 2, forcing $E,D$ at 4 and 5. If it is at 4, it is preceded by $D,E$ at 2 and 3, forcing $D,E$ at 5 and 6. Either way the next $D$ after slot 2 is at 5. This would require a short transition at 2.
- **Type I cannot repeat.** Every $F$ is now type I, with $D$ exactly two slots before and one slot after it in the tail index. Its $D$ gap from $-2$ to 1 forces the transition starting at 1 to be long. If the next $F$ is at 3, the gap from $D$ at 1 to $D$ at 4 would have to start short. If it is at 4, a $D$ would be required at 2, already occupied by $E$. If it is at 5, five transitions force short, long, short, long, short. But the $D$ gap from 3 to 6 requires the transition at 3 to be short.

So $z\ge36$, giving the middle row and completing necessity. $\square$

## Finite cross-check

[The frontier checker](../checks/frontier.py) reads the three words above, verifies every cyclic gap, and covers all 5,984 sorted tails through 36 by monotonicity. The maximal rejected triples are $(13,36,36)$, $(19,27,36)$, $(21,21,36)$ and $(21,27,35)$. It searches those four small graphs using the shortest transitions. Replacing a segment by a shortest one with the same endpoints restores the prefix ages and can only shorten the other gaps. The argument above handles arbitrary finite deadlines.
