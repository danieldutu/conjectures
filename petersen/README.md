# When a single extra spanning tree changes the answer

For a fixed base length $b$ and remainder $r$, put $b+1$ links on $r$ edges of the Petersen graph and $b$ links on each other edge. We ask for a placement maximizing the number $C_k$ of connected spanning outcomes after exactly $k$ failures, **simultaneously for all $k$**.

**Computational result.** At $b=1$ there is no such placement for $r=5,6,7,9$. For every integer $b\ge2$ only $r=6,9$ fail. In the other cases a single placement per remainder works over the entire indicated range. This refutes [the original conjecture](../RESEARCH.md) and gives an exact replacement within this family.

![Two placements of seven longer paths, with exact counts after four and six failures](../figures/placements.svg)

*Figure 3.* At $b=1,r=7$, move the extra vertex from one path to another. The right-hand placement gains one spanning tree but loses eleven connected four-failure outcomes. The drawings use a common labelling. The open circles mark the extra vertices.

## Why these conflicts rule out uniform reliability

For independent failures of equal probability $p$, the all-terminal reliability of a placement is

$$
R(p)=\sum_{k=0}^6 C_k p^k(1-p)^{15b+r-k}.
$$

Counts through $k=2$ agree. In each exceptional row below, orbit $A$ maximizes $C_3$ and strictly beats every other orbit in $C_4$ for every $b\ge1$. Thus it is uniquely best up to symmetry for sufficiently small positive $p$. As $p$ approaches one, $C_6$ decides any strict comparison. These counts are spanning-tree counts.

| $r$ | Mask $A$ | Rival $B$ | $C_6(A,1)$ | $C_6(B,1)$ | When $B$ wins this comparison |
|---:|---:|---:|---:|---:|---|
| 5 | 5393 | 651 | 10,125 | 10,168 | $b=1$ only |
| 6 | 683 | 603 | 13,623 | 13,689 | Every $b\ge1$ |
| 7 | 747 | 731 | 18,095 | 18,096 | $b=1$ only |
| 9 | 6043 | 1759 | 31,125 | 31,212 | Every $b\ge1$ |

For example, when $r=6$ the difference $C_6(B,b)-C_6(A,b)$ in $t=b-1$ is $66+212t+241t^2+116t^3+20t^4$, strictly positive. For $r=5,7$ the corresponding $A$ wins every failure count from $b=2$ onward. [The fixed-base checker](../checks/fixed_base.py) verifies the comparisons by expanding all differences in $b-1$ or $b-2$.

Thus in each losing case no placement maximizes reliability for every probability either. This uses the two endpoint comparisons. A mere failure of simultaneous coefficient dominance would be insufficient. The negative conclusion extends to **all subdivisions of this core** with the same total length. If the 15 positive path lengths are $\ell_i$ with sum $M$, then
$$
C_2=\binom{M}{2}-\sum_{i=1}^{15}\binom{\ell_i}{2}.
$$
Indeed, removing two links disconnects the network exactly when both lie on the same path. Moving one link from a longest path to a shortest path increases $C_2$ whenever their lengths differ by at least two. The counts at zero and one failure agree, so an unbalanced allocation already loses near zero. It cannot repair any of the four conflicts. The positive classification remains restricted to balanced subdivisions. Other graph cores are outside this comparison.

## How to reproduce the enumeration

Use two-element subsets of five symbols as vertices, with disjointness defining adjacency. Two failures on one path isolate at least one internal vertex. With at most one failure per path, connectivity reduces to connectivity of the core after deleting the corresponding edge set $F$. For a placement $L$, tabulate the number $n_{k,j}$ of such connected outcomes with $|F|=k$ and $|F\cap L|=j$. Each hit path contributes its length in choices, so

$$
 C_k(L,b)=\sum_{j=0}^k n_{k,j} b^{k-j}(b+1)^j.
$$

The 15-edge core needs at least nine surviving edges. The counts of legal $F$ for $k=0,\ldots,6$ are $1,15,105,445,1230,2172,2000$. The 120 permutations of the five symbols preserve every table. Grouping placements by those permutations gives the orbits below. For each positive row, subtract every rival polynomial from the winning one and expand in $b-1$. All coefficients are nonnegative. For each negative row, [the recorded tables](results.json) include an explicit loss at $b=1$ for every orbit.

A mask selects edges by setting bits starting at bit zero in the following order.

```text
01-23 01-24 01-34 02-13 02-14 02-34 03-12 03-14
03-24 04-12 04-13 04-23 12-34 13-24 14-23
```

## One placement for all base lengths

| r | orbits | universal? | winner mask (orbit size) |
|---|--------|-----------|--------------------------|
| 0 | 1 | yes | 0 (1) |
| 1 | 1 | yes | 1 (15) |
| 2 | 3 | yes | 9 (15) |
| 3 | 9 | yes | 73 (5) |
| 4 | 19 | yes | 649 (60) |
| 5 | 37 | no | — |
| 6 | 58 | no | — |
| 7 | 70 | no | — |
| 8 | 70 | yes | 1771 (120) |
| 9 | 58 | no | — |
| 10 | 37 | yes | 15261 (6) |
| 11 | 19 | yes | 7647 (60) |
| 12 | 9 | yes | 4095 (5) |
| 13 | 3 | yes | 8191 (15) |
| 14 | 1 | yes | 16383 (15) |


The redundant case $r=15$ in the data equals the next base length with $r=0$. The [comparison with Brand et al.](../notes/petersen-prior.md) identifies which placements were already listed in their cubic graph database.

Run from the root with Python 3.9 or later.

```sh
python3 -B petersen/search.py
python3 -B petersen/test_petersen.py
python3 -B checks/fixed_base.py
python3 -B checks/petersen.py
```

The last program constructs the graph from two rings and spokes and uses edge cuts and subset sums. It compares all 32,768 labelled tables, with multiplicity, against the symmetry calculation. Its mask numbers follow its own edge ordering. To export a fresh orbit enumeration, add `--output PATH` to the first command.
