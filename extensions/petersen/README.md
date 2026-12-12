# When the Petersen subdivision stops winning

**Unrefereed result.** For connected simple graphs with $m=n+5$ edges,
there is no uniformly most reliable graph at the following sizes.

| Vertices $n$ | Edges $m$ | Range |
|---:|---:|:---|
| $15b+1$ | $15b+6$ | Every integer $b\ge1$ |
| $15b+4$ | $15b+9$ | Every integer $b\ge1$, previously proved by [Romero](https://doi.org/10.1002/net.70022) |
| 15 | 20 | Single size |
| 17 | 22 | Single size |

Each edge fails independently with probability $p$. Uniform optimality
means maximizing the probability of remaining connected for **every**
$p$. At $(17,22)$ the unique graph best for small positive $p$ has
18,095 spanning trees. A competitor has 18,096. That one extra tree
suffices to change the winner near $p=1$.

Two comparisons give different levels of information.

* **All connected simple graphs.** For every $m=n+5\ge15$, the
  [cut argument](near-zero.md) identifies the unique optimum up to
  isomorphism for sufficiently small positive $p$. The tree counts
  below rule out uniform optimality at the listed sizes. We leave
  uniform optimality at the other sizes outside this conclusion.
* **Balanced subdivisions of all connected simple cubic cores of order
  ten.** The [exact enumeration](verify.py) identifies every maximizing
  isomorphism class for every $0<p<1$. In each row above the optimum
  switches exactly once. At the other sizes one class wins throughout.
  This settles the [question about intermediate placements](../../RESEARCH.md)
  in this larger family. An arbitrary graph could still intervene away
  from zero.

## Which graphs are compared?

Write $m=15b+r$, $b\ge1$, $0\le r<15$. A balanced subdivision replaces
each of $r$ marked core edges by a path of length $b+1$ and the remaining
edges by paths of length $b$. Both the small-failure winner $A_r$ and
its challenger $B_r$ use the Petersen graph. A mask marks the edges
at its set bits in the [original edge order](../../petersen/README.md),
starting at bit zero. Blanks mean no challenger is needed.

| $r$ | $A_r$ | $B_r$ | When $B_r$ wins near one |
|---:|---:|---:|:---|
| 0 | 0 | | |
| 1 | 1 | | |
| 2 | 9 | | |
| 3 | 73 | | |
| 4 | 649 | | |
| 5 | 5393 | 651 | $b=1$ |
| 6 | 683 | 603 | All $b$ |
| 7 | 747 | 731 | $b=1$ |
| 8 | 1771 | | |
| 9 | 6043 | 1759 | All $b$ |
| 10 | 15261 | | |
| 11 | 7647 | | |
| 12 | 4095 | | |
| 13 | 8191 | | |
| 14 | 16383 | | |

## Why the four obstructions apply to all graphs

Let $C_k$ count connected spanning outcomes with exactly $k$ failed
edges. At least $n-1$ surviving edges are needed, so $C_k=0$ for $k>6$
and $C_6$ counts spanning trees. In failure odds $x=p/(1-p)$,
$$
 R(p)=(1-p)^m\sum_{k=0}^6 C_k x^k.
$$
The first unequal count decides near zero and the last near one. In
fact $x<1/S$ or $x>S$, respectively, suffices with
$S=\sum_{k=0}^6\binom mk$. After dividing by the decisive power of $x$,
the other terms have absolute sum at most $Sx$ or $S/x$, smaller than
the nonzero integer margin.

The [proof through four failures](near-zero.md) forces every possible
uniform winner to be $A_r$. Now put $T=C_6(B_r)-C_6(A_r)$ and $t=b-1$.
The [tree checker](trees.py) verifies the following positive differences.

| $r$ | $T$ | Scope |
|---:|:---|:---|
| 5 | $43$ | $b=1$ |
| 6 | $66+212t+241t^2+116t^3+20t^4$ | $b\ge1$ |
| 7 | $1$ | $b=1$ |
| 9 | $87+262t+277t^2+124t^3+20t^4$ | $b\ge1$ |

For a short independent verification, every core spanning tree uses
nine edges and the other six paths each lose one link. Thus the tree
count equals $\prod_e\ell_e$ times the weighted spanning-tree sum on
the core with weights $1/\ell_e$. The matrix-tree theorem evaluates
that sum by a $9\times9$ cofactor. This expression is a polynomial of
degree at most six by the six omitted factors. Seven exact evaluations
at $b=1,\ldots,7$ therefore certify each identity for all $b$. No search
over cubic cores is needed for the nonexistence conclusion.

## The exact switch within the balanced cubic family

The enumeration below gives a stronger comparison in this family.
For each $r$, $A_r$ matches or exceeds every rival in every $C_k$,
with the only possible exception being the orbit of $B_r$ at $k=6$. The
[cut argument](near-zero.md) supplies strictness in at least one of
$C_1,\ldots,C_4$ against every graph not isomorphic to $A_r$.
For $r=5,7$ and $b\ge2$ the potential $C_6$ exception disappears, as
verified by expanding $C_6(A_r)-C_6(B_r)$ in $b-2$.

In the switching cases set $D_k=C_k(A_r)-C_k(B_r)$ and use $T$ above.
The first three counts $C_0,C_1,C_2$ agree. The sign of $R_A-R_B$ for
$0<p<1$ is the sign of
$$
 F_r(x)=D_3+D_4 x+D_5 x^2-Tx^3.
$$

| $r$ | $D_3$ | $D_4$ | $D_5$ | Range | Switch in $p$ at $b=1$ |
|---:|---:|---:|---:|:---|:---|
| 5 | $1$ | $11$ | $33$ | $b=1$ | $(0.508847,0.508848)$ |
| 6 | $b$ | $6b^2+2b$ | $11b^3+6b^2$ | $b\ge1$ | $(0.349077,0.349078)$ |
| 7 | $1$ | $11$ | $39$ | $b=1$ | $(0.975174,0.975175)$ |
| 9 | $b+1$ | $6b^2+10b+4$ | $11b^3+27b^2+21b+5$ | $b\ge1$ | $(0.497742,0.497743)$ |

Since $F_r(x)/x^3$ decreases strictly from infinity to $-T$, there is
one positive root $x_r$. Put $p_r=x_r/(1+x_r)$. Only $A_r$ wins below
$p_r$, only $B_r$ above it, and exactly those two tie at $p_r$, all
up to isomorphism. At $p=0,1$ all graphs in this family tie.

### How the thresholds move

For $r=6,9$, both thresholds decrease strictly with $b$ and
$$
 0<p_6(b)<p_9(b)<\frac1{b+1},\qquad
 b p_r(b)\longrightarrow y,\qquad
 20y^3-11y^2-6y-1=0,\quad y>0.
$$
To see monotonicity divide $F_r$ by $b^3$. All positive coefficients
are nonincreasing, and $T/b^3$ increases strictly. Its derivative is
$20-13/b^2+4/b^3+3/b^4$ for $r=6$ and $20-25/b^2+6/b^4$ for $r=9$.
Both are positive for $b\ge1$ (the latter is at least one).
For the ordering, $F_9(1/b)=-2b-6+5/b^2+2/b^3<0$. On $0<x\le1/b$,
$$
 F_9(x)-F_6(x)=1+(8b+4)x+
 x^2\big[21b^2+21b+5-(8b^3+12b^2+2b-1)x\big]>0.
$$
Hence $x_6<x_9<1/b$. Finally $F_r(y/b)/b$ tends coefficientwise to
$1+6y+11y^2-20y^3$. Every limit point of the bounded sequence $b x_r$
must be its unique nonnegative root, and $p_r/x_r\to1$.

## Reproduction and limits

From the repository root with Python 3.9 or later, run

```sh
python3 -B extensions/petersen/trees.py
python3 -B extensions/petersen/verify.py
```

Both scripts use only the standard library and read no stored graph
tables. The second generates a core by processing vertices in order
of discovery. At each step choose all possible subsets of discovered,
unprocessed neighbors and give the remaining new neighbors consecutive
labels. Every connected simple cubic graph admits this labelling by
exploring from a root. Branches that stop short of ten vertices fail.
A backtracking bijection tests edge preservation to remove isomorphic
copies. The 639 generated labellings give 19 classes, with edge
connectivities one, two and three occurring 1, 4 and 14 times.
Exactly five classes have minimum cut three with only star cuts of
that size. They contain $0,2,3,5,5$ squares respectively.

For each core and $k=3,\dots,6$, the checker tests connectivity directly
for every $k$-edge failure set. It computes $E_k(S)$, the number of
connected deletion sets of size $k$ containing $S$, by superset sums.
Expanding the product of the lengths then gives
$$
 C_k(L,b)=\sum_{\substack{S\subseteq L\\ |S|\le k}} E_k(S)b^{k-|S|}.
$$
Subset sums evaluate this for all $2^{15}$ choices of $L$. This adapts
the [earlier labelled checker](../../checks/petersen.py). Taking
$b=1+2^{32}$ stores the coefficients in $t=b-1$ as base-$2^{32}$
digits. Each coefficient is nonnegative and at most the value at
$t=1$, bounded by $\binom{15}{k}3^k<2^{32}$. Thus digit comparisons
prove the inequalities for every $t\ge0$. The 622,592 placements
include the redundant $r=15$. Counts $C_1,C_2$ are bounded separately
in the proof. Only this finite family is covered by the enumeration.

## Prior results and scope

[Landgren and Steif](https://arxiv.org/abs/2407.20217), Theorems 6.1(a)
and 6.3, give the two- and three-disconnection criteria in greater
generality. Their Conjecture 2 in §10.2 asks about **pointwise**
optimality among multigraphs and uses edge survival probability.
A switch between two balanced Petersen subdivisions is compatible
with that conjecture. [Romero](https://doi.org/10.1002/net.70022)
already establishes the entire $15b+4$ vertex family.
[Romero and Safe](https://doi.org/10.1016/j.dam.2025.10.028) use the
endpoint strategy at corank five. The unsubdivided
[Petersen case](https://pmu.uy/pmu17/pmu17-0231.pdf) also has a
separate uniform optimality proof.

The $A_r$ placements for $1\le r\le14$ are credited to the database of
[Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256),
§5.5, as mapped in the [prior comparison](../../notes/petersen-prior.md).
The [fixed-core results](../../petersen/README.md) already give the
exceptional pairs and endpoint inequalities. The extension here consists
of the explicit four-failure comparison across cores, the consequences
for the whole simple-graph class, and the complete switching rule in the
balanced cubic family. This literature check cannot establish priority.
