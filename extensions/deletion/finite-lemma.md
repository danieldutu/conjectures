# A fixed set of states for the low-weight lemma

This is the computer-assisted part of the [two cutoff results](README.md).
The calculation is small because the groups have just two variable parts.
The induction below specifies exactly which finite equalities are needed.

## 1. Scan the groups

Let $m\ge9$, $t\in\{4,5\}$, $n=m-t$. Column $i$ consists of the
strictly increasing supports
$$
 g=(P,i,j),\qquad j=m-i-\sum P,\qquad
 P\in\{\varnothing,(1),(2),(1,2)\}.
$$
For $P=\varnothing$ require $i\ge t-1$ to exclude the already missing
pairs. Use columns $2$ through $\lfloor(m-1)/2\rfloor$. These bounds
cover every selected group since $j>i$. For a support $x$ let $D_L(x)$
mean the set of supports after one deletion at length $L$.

The choices for $g$ are a skip or one word
$$
 w\in D_m(g),\qquad |w|\ge2,\qquad \max w\le n.
$$
The last condition means the required padding consists entirely of zeros.
For a word choice take its output set $D_n(w)$. The skip has empty output
set. We keep at most one skip over the whole scan.

The state is $(e,b,U)$. The integer $e$ counts skips, $b$ records
whether the choice in any prescribed group has violated the following
table, and $U$ is a set of previously used outputs. The table applies
only for $t=4$. For $t=5$ the flag $b$ stays false.

| Group | Required choice at $t=4$ |
|---|---|
| $(3,m-3)$ | skip |
| $(i,m-i)$ for $i\ge4$ | $(i,m-i)$ |
| $(1,2,m-3)$ | $(1,2)$ |
| $(1,3,m-4)$ | $(1,3,m-4)$ |
| $(2,3,m-5)$ | $(2,3,m-5)$ |

Start with $(0,\mathrm{false},\varnothing)$. At a group, try every
choice. Reject it if it would make $e>1$ or if its output set meets $U$.
Otherwise update $e$, take the logical OR of $b$ with any new violation,
and adjoin the outputs to $U$. **Violations are recorded, never pruned.**
Keep each resulting state once.

After column $i$, retain in $U$ only outputs whose every part belongs to
$$
 \{1,2\}\ \cup\ [i-1,m-i-1].
$$
Indeed, a later column $r\ge i+1$ starts with its fixed prefix and two
parts in $[i+1,m-i-1]$. Two deletions can each lower any surviving part
by at most one and cannot increase it. Therefore an output discarded now
cannot meet any future choice. Merging equal states preserves all possible
future flags because the update uses only those states. This proves that
the final flags describe exactly the possible outcomes of the scan.

## 2. A common alphabet

Call a cut after column $i$ separated when $i\ge9$ and $m-2i\ge6$.
Every retained coordinate there is in one of the following three
disjoint sets. Use the indicated integer names in the calculation.

| Actual coordinate $x$ | Name |
|---|---|
| $1,2$ | $x$ |
| $i-1,i$ | $x-i+4$ |
| $m-i-5,\ldots,m-i-1$ | $x-(m-i)$ |

To see exhaustiveness, a variable part from an earlier column $r\le i$
was either $r$ or $m-r-\sum P$. The first is at most $i$. The second
is at least $m-i-3$ before any deletions and at least $m-i-5$ if
it survives. Now apply the retention rule. The names are injective
and are applied to each support in order, even though the names
themselves need not be increasing. Let $S_{m,t,i}$ be the entire set
of states after this renaming.

**Initial cut.** For fixed $t$, $S_{m,t,9}$ is independent of $m\ge24$.
For $r\le9$ the large part $m-r-\sum P$ starts at least at $m-12$
and, if present, stays at least at $m-14\ge10$. The other parts stay
at most 9. Increasing $m$ by one shifts every large part right by one
and keeps the rest fixed. The resulting larger gap does not introduce
a new kind of deletion. Initially the large part is at least three
places beyond $r$, so even after one deletion there is a zero in the
gap whenever both parts survive. Deleting any zero in a given gap has
the same effect. If the large part is deleted, there are trailing zeros
at either length. If it survives, its distance to the right end at each
stage is unchanged, as is the test against $n=m-t$. Thus candidate
sets, output equalities and the final retention and naming at 9
correspond bijectively. Earlier forgetting was proved safe in §1.

**One interior step.** The map taking $S_{m,t,i-1}$ to $S_{m,t,i}$
is a single fixed map for each $t$ whenever $i\ge10$ and $m-2i\ge6$.
In this column all four prefixes occur. The new small parts are at most
2, the middle part starts at $i$, and the large part starts at
$m-i-\sum P\ge i+3$. The large part is below $n$ since $i\ge10$.
Both gaps separating the three regions, when present, have zeros
available even after one deletion. Trailing zeros are available as well.
Hence the list of choices and outputs is given by the same offsets at
every such step. The only possible prescribed choice here is the
unchanged pair when $t=4$.

For clarity, the following are all the coordinates needed to compare
an old output with a new one, before the next retention.

| Region | Old coordinates | New coordinates |
|---|---|---|
| Small | $1,2$ | $1,2$ |
| Middle | $i-2,i-1$ | $i-2,i-1,i$ |
| Large | $m-i-4,\ldots,m-i$ | $m-i-5,\ldots,m-i$ |

The regions are disjoint. Within each one, equality is equality of
offsets. Retention simply removes outputs containing $i-2$ or $m-i$.
This proves that even the tests against earlier choices are independent
of $m$ and $i$ in the common alphabet.

**Terminal columns.** The last separated cut is
$k=\lfloor(m-6)/2\rfloor$. Put $d=m-2k$, equal to 6 or 7. Subsequent
columns have middle and large parts
$$
 k+a,\quad k+d-a-\sum P,\qquad
 1\le a\le\lfloor(d-1)/2\rfloor.
$$
Which groups exist, which gaps vanish and which deletions agree depend
only on $d$ and the offsets. Indeed, all surviving variable coordinates
are at least $k-1$ and hence separated from $1,2$. Every variable
coordinate at the cut also has the form $k+$ a fixed offset for this
$d$. Both trailing gaps (in the extension and the stripped word) are
nonempty whenever a variable part survives, since the largest initial
part is at most $k+d-1<n=2k+d-t$. When none survives only small
parts remain. Thus the final flags depend only on $t$, $d$ and the
incoming renamed state set. This argument allows the two variable
parts to become adjacent near the centre.

## 3. Finite equalities and conclusion

[columns.py](columns.py) checks all terminal flags directly at
$m=9,\ldots,26$. It also compares the **sets themselves** at the four
separated cuts $(m,i)=(24,9),(25,9),(26,9),(26,10)$.

| $t$ | Common set size | Terminal states at $m=24,25$ | Possible terminal flags for every tested $m$ |
|---|---:|---|---|
| 4 | 228 | 1 and 3 | only $(1,\mathrm{false})$ |
| 5 | 33 | 0 and 0 | none |

For $m\ge24$ the initial cut has that common set. The equality between
columns 9 and 10 at $m=26$ proves that the interior map fixes it.
Induction carries the same set to the last separated cut, even if
there are no interior steps. The cases $m=24$ and $25$ supply the
two terminal computations. This proves the claimed flags for all $m$,
and hence the lemma. The counts in the middle columns count states,
not codes.

[crosscheck.py](crosscheck.py) separately generates groups by combinations,
deletes bits from literal strings and branches on the group with fewest
remaining options. It maintains the entire output history. It checks all
terminal flags for $9\le m\le26$ and reconstructs both renamed frontiers
at $m=26$ from full partial choices. It imports the first implementation
only to compare results. This second calculation checks the finite
enumeration. The translation and induction in §2 still require human review.
