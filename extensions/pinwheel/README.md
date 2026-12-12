# Which three-task prefixes have two recurrent states?

**Proposed classification, unrefereed.** Of all sorted positive integer triples, precisely
$$
(2,4,10),\quad(2,6,6),\quad(3,3,6),\quad(3,4,5)
$$
have exactly two recurrent age vectors just after a free slot. Among these four triples, only at $(3,4,5)$ must a shortest gap between free slots be followed by a longer one. This distinction explains why the [original six-task proof](../../notes/pinwheel-proof.md) needs two different transition lengths.

The question comes from [RESEARCH.md](../../RESEARCH.md). Tasks $A,B,C$ have periods $a\le b\le c$. Every block of $p$ slots must include its task of period $p$. A dot uses none of the three tasks and can stand for a later task. The age directly after a slot is the distance back to the last occurrence, zero for a task run just now. Count the distinct triples of ages at dots in **all** legal cyclic words. Keep task labels even for equal periods. Swapping the two period-3 tasks in $(3,3,6)$ changes the state.

This definition also counts the vectors seen infinitely often at dots in any one-sided schedule, taking the union over schedules. Once all tasks have run, two visits to the same vector delimit a repeatable block. Each task occurs in it, since otherwise its age would increase. Across the join its gap is the age at the second visit plus the delay to its first occurrence after the first visit. The equal ages make this exactly the legal gap across the first visit. Conversely, every dot on a cycle recurs under repetition. No assumption of eventual periodicity of the given schedule is needed.

## All small counts

Write $R$ for the set of recurrent vectors. A zero count says that a recurring free slot is impossible. The prefix itself may still be schedulable.

| Size of $R$ | All triples with that size |
| --- | --- |
| 0 | $a=1$, or $a=2$ with $[b\le3\text{ or }(b\le5\text{ and }c<8)]$, or $a\ge3$ with $a+b+c<12$ |
| 1 | $(2,4,8),(2,4,9),(2,5,8)$ |
| 2 | $(2,4,10),(2,6,6),(3,3,6),(3,4,5)$ |
| At least 3 | Every other sorted positive triple |

### Two windows at a dot

Put a dot at time 0 and let $u_i,v_i$ be the distances to the previous and next occurrences of task $i$. Thus $u$ is the measured vector. The three coordinates on each side are distinct positive integers. Since $u_i+v_i\le p_i$,
$$
a+b+c\ge \sum_i (u_i+v_i)\ge 2(1+2+3)=12.
$$
At equality both sides are permutations of $(1,2,3)$, and each task uses its entire gap allowance. For $(3,3,6)$ this gives $u=(1,2,3)$ or $(2,1,3)$. For $(3,4,5)$ it gives $(1,3,2)$ or $(2,1,3)$. Indeed $u_A$ is 1 or 2, and $v=(3,4,5)-u$ must also be a permutation. For $(4,4,4)$ all six permutations occur by permuting the letters of `ABC.`.

### The period-2 constraint

A period of 1 leaves no free slot. For $a=2$, non-$A$ slots are at least two apart and $u_A=v_A=1$. The two distances for $B,C$ on each side are at least 2 and differ by at least 2. Hence $b\ge4$ and $b+c\ge 2(2+4)=12$. At $(2,6,6)$ this forces $u=(1,2,4)$ or $(1,4,2)$.

If $b\le5$, then $B$ is nearer than $C$ on **both** sides, since a farther $B$ needs at least $4+2$ slots. Thus $u_C,v_C\ge4$, forcing $c\ge8$. At $c=8$ this leaves only $(1,2,4)$.

For $b=4$, both distances to $B$ must be 2. The age $u_C=5$ is impossible. A $C$ at $-5$ forces $A$ at $-6$ and $-4$, and $B$ at $-2$ forces $A$ at $-3$. This puts the preceding $B$ at or before $-7$, a gap of at least five. Consequently
$$
4\le u_C\le c-4,\qquad u_C\ne5.
$$
This gives at most one vector when $c=9$ and at most two when $c=10$.

### Realizing the bounds and covering the infinite region

Each word below repeats cyclically. The vector is read at its final dot, including the wraparound when checking deadlines. A word valid at one triple stays valid with the same vector when any deadlines increase.

| Periods | Cyclic words | Corresponding vectors |
| --- | --- | --- |
| $(2,4,8)$ | `ABACABA.` | $(1,2,4)$ |
| $(2,4,10)$ | `ABACABABA.` | $(1,2,6)$ |
| $(2,6,6)$ | `ACABA.`, `ABACA.` | $(1,2,4)$, $(1,4,2)$ |
| $(3,3,6)$ | `BACBA.`, `ABCAB.` | $(1,2,3)$, $(2,1,3)$ |
| $(3,4,5)$ | `BACABCA.`, `ACBACAB.` | $(1,3,2)$, $(2,1,3)$ |

The first word works at all three one-state triples and supplies the other state of $(2,4,10)$. The next table gives **additional** vectors beyond those inherited from the preceding table. For $(4,4,4)$ the permutation argument already suffices.

| Periods | Additional words | New vectors |
| --- | --- | --- |
| $(2,4,11)$ | `ABACABAABA.` | $(1,2,7)$ |
| $(2,5,9)$ | `ABACAABA.`, `ABACABAA.` | $(1,2,5)$, $(1,3,5)$ |
| $(2,6,7)$ | `ACABACAABA.` | $(1,2,5)$ |
| $(3,3,7)$ | `BACBABCABA.` | $(1,2,4)$ |
| $(3,4,6)$ | `ACBAB.` | $(2,1,4)$ |
| $(3,5,5)$ | `ACBA.` | $(1,2,3)$ |

These witnesses cover every remaining triple.

- With $a=2$, the rows $b=4,5,6$ reach three states at $c=11,9,7$ respectively. For $b\ge7$ use the witnesses at $(2,6,7)$.
- With $a=3$, the rows $b=3,4$ reach at least three states at $c=7,6$. For $b\ge5$ use $(3,5,5)$, which inherits both vectors from $(3,4,5)$ and adds $(1,2,3)$.
- Every $a\ge4$ inherits all six labeled vectors from $(4,4,4)$.

Together with the upper bounds this proves the classification for unbounded deadlines.

## Three exact families

The same local argument gives complete sets of ages in three infinite families. Empty integer ranges contribute no vectors.

| Prefix | All recurrent vectors |
| --- | --- |
| $(2,4,c)$ | $(1,2,j)$ for $4\le j\le c-4$, excluding $j=5$ |
| $(2,5,c)$ | $(1,d,j)$ for $d\in\{2,3\}$ and $d+2\le j\le c-4$ |
| $(3,3,c)$ | $(1,2,j),(2,1,j)$ for $3\le j\le c-3$ |

For the first two families the restrictions already follow from the two windows. For the construction put $q=j+4$, a dot at 0 and $C$ at 4 in each block of length $q$. Put $B$ at 2 and $q-d$, using $d=2$ for the first family. The gap across the dot is $d+2\le b$. The other distance between the specified $B$'s is $m=j+2-d\ge4$. For $m=4$ or $m=5$ leave that gap intact. The second value is allowed only at $b=5$. For $m\ge6$ split it into a first step of four followed by steps of two or three, placing a $B$ at every subdivision. The first step from 2 to 6 skips the $C$ at 4. Every integer at least two is a sum of twos and threes, so the remaining distance can always be filled. Fill all remaining slots with $A$. All non-$A$ slots are separated by at least two, the $C$ gap is $q\le c$, and the prescribed vector appears at the dot.

At $(3,3,c)$ the two positions on each side of the dot must contain $A,B$, so $C$ has distances at least three. Conversely place a dot at 0 and $C$ at 3 modulo $j+3$. Alternate $A,B$ on all remaining slots, taking two copies of the block if needed to close the alternation. Every three consecutive slots contain at least two consecutive terms of that alternation, since the special slots are separated by at least three. Swapping the letters realizes the other orientation.

## The transition matrices

A transition begins just **after** one dot and includes the next dot. It contains no other dots. In each row, $U,V$ are the two age vectors in lexicographic order. The matrix lists shortest lengths with source indexing rows. Diagonal words appear in the first witness table, using `ABACABA.` also at $(2,4,10)$.

| Periods | $U,V$ | Matrix | $U\to V$ | $V\to U$ |
| --- | --- | --- | --- | --- |
| $(2,4,10)$ | $(1,2,4),(1,2,6)$ | $((8,10),(8,10))$ | `ABACABABA.` | `ABACABA.` |
| $(2,6,6)$ | $(1,2,4),(1,4,2)$ | $((6,8),(8,6))$ | `ACABACA.` | `ABACABA.` |
| $(3,3,6)$ | $(1,2,3),(2,1,3)$ | $((6,10),(10,6))$ | `BACBABCAB.` | `ABCABACBA.` |
| $(3,4,5)$ | $(1,3,2),(2,1,3)$ | $((8,6),(8,8))$ | `BACAB.` | `ACBABCA.` |

For an off-diagonal word, start at the indicated source ages, reset the chosen task to zero in each slot and increment all other ages. The final dot increments all three to the stated destination. The word in isolation need not be a valid cycle. The following lower bounds show minimality.

- At $(2,4,10)$, $C$ lies at distance at least four on either side of every dot. A pair of successive dots with no intervening $C$ would force a $C$ gap of at least $4+4+4=12$, since $B$ at offset 2 puts the next dot at offset 4 or later. With an intervening $C$, the first such $C$ is at least four slots from the start, and the last is four or six slots from the end. Adding these distances gives at least eight slots to $U$ and ten to $V$.
- At $(2,6,6)$, the slots at offsets 2 and 4 after a dot contain $B,C$ in the order forced by the state. Non-$A$ spacing then forces a length of at least six. From $U$, the previous $C$ was four slots ago, so it is due by slot 2. Thus the order is $C,B$. Ending at $V$ requires $B$ four slots before the end. At length six that would collide with $C$ and at seven it would be adjacent to $C$. Exchange labels for the reverse direction.
- At $(3,3,6)$, each dot has $C$ exactly three slots to either side, with $A,B$ occupying the intervening two slots in a forced order. This excludes distances 1 through 3. A later dot at distance four or five would require $C$ at offset 1 or 2. At distance six the two forced windows share their $C$ and preserve the order of $A,B$ by their deadlines. Distances seven and eight would put two $C$'s too close, since any three consecutive slots need both $A$ and $B$. At nine the two $C$'s are three slots apart, and the order is again preserved. At six and nine, partition the interval into aligned three-slot blocks ending at a $C$ or a dot. The $A,B$ order must agree across adjacent blocks, including the block ending at the starting dot, since a switch makes a gap of four.
- At $(3,4,5)$, the [original forced windows](../../notes/pinwheel-proof.md#only-two-states-matter) give the last row. The [shortest-cycle analysis](cycles.md) also checks uniqueness of each shortest segment.

The shortest cycles visiting **both** states therefore have lengths 18, 16, 20 and 14 in table order. Such a cycle must cross once in each direction, and concatenating the two off-diagonal words attains the sum of those costs.

### Appending any number of tasks

For the first three rows let $h$ be $8,6,6$ respectively. Given any nonempty finite list of additional positive integer periods $t_i$, the combined instance is feasible exactly when the list
$$
\bigl(\lfloor t_i/h\rfloor\bigr)_i
$$
is feasible on its own. A zero period here means impossible.

For necessity take a cyclic schedule of the combined tasks by the repeated-state argument. View the appended letters as dots. They lie on a cycle, so their states are recurrent. Now erase the prefix letters. Each step between the remaining letters costs at least $h$ real slots, so their gaps in the resulting cyclic word meet the divided deadlines. Conversely repeat a diagonal word of length $h$ and put successive letters of the smaller schedule in its dots. All gaps for these tasks are multiplied by $h$. The same argument applies to the three one-state triples with $h=8$ by the $(2,4,10)$ argument for $b=4$, or, for $(2,5,8)$, by the forced $C$ distances of four and the $C$ deadline of eight.

For three appended tasks with $x\le y\le z$, this yields exactly the minimal tails $(2h,4h,4h)$ and $(3h,3h,3h)$. A first divided deadline of at most 1 leaves no room for two other tasks. At 2, every $F$ is flanked by $D$ on both sides. The $E$ gap across those three slots is at least 4, so both later deadlines must be at least 4. The words `DEDF` and `DEF` realize these two alternatives. This uses the standard three-task Pareto surface in [Gąsieniec, Smith and Wild, Table 1](https://arxiv.org/pdf/2111.01784#page=3).

## Evidence and scope

[Shortest six-task cycles](cycles.md) gives minimum lengths and counts up to rotation for the original $(3,4,5)$ slice. The [two-cost lemma](weighted.md) shows exactly which part of that proof carries over to a matrix of the same form with different weights. Whether the fourth regime of that abstract lemma occurs for an actual pinwheel prefix remains open here.

The [state graph and gap-edge criterion of Gąsieniec, Smith and Wild, §2 and Proposition 2.1](https://arxiv.org/pdf/2111.01784#page=3) decide whether a periodic schedule can have a free slot. We count the distinct destinations of such edges within strongly connected components. Their Table 1 also gives, among other examples, schedules for $(2,4,8,8)$, $(2,6,6,6)$, $(3,3,6,6)$ and $(3,4,5,8)$. Replacing the fourth task by a dot gives immediate witnesses. Even the zero-count region can be deduced from their four-task surface by allowing an arbitrarily large fourth period. The [known six-task counterexample](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) fixes the first five periods. The present arguments concern distinct labeled states and the structure of shortest words. They make no claim to priority or to a universal six-task bound.

### Reproduce the checks

Use Python 3.9 or later from the repository root. No third-party packages are needed.

```sh
python3 -B extensions/pinwheel/ages.py 3 4 5
python3 -B extensions/pinwheel/verify.py
python3 -B extensions/pinwheel/weighted.py
```

[The enumerator](ages.py) builds the full graph of $abc$ age vectors. An edge resets the selected age and increments all others, or increments all three at a dot. A dot edge belongs to a cycle precisely when its endpoints are in the same strongly connected component. This also discards impossible starting vectors, since every age on a cycle is determined by an actual preceding occurrence. The segment search separately keeps every shortest history for each intermediate state, closing only at the destination dot.

[The finite checker](verify.py) reproduces the following counts among the 286 sorted triples $2\le a\le b\le c\le12$.

| Recurrent vectors | 0 | 1 | 2 | At least 3 |
| --- | ---: | ---: | ---: | ---: |
| Triples | 32 | 3 | 4 | 247 |

A separate search over segments between successive dots compares the complete sets on all 35 sorted triples with periods from 2 through 6. It includes a dot immediately following a dot, as in `..ACBA` for $(3,6,6)$. The checker also tests the three exact families through $c=32$, reads the 15 witness words and four matrices above, and checks the equality cases for shortest six-task cycles. These are bounded checks. The unbounded arguments require no program. No external review or formal verification of these extensions is claimed.
