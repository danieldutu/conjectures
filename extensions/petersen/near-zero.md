# Four failures determine the unique optimum near zero

**Claim.** Among all connected simple graphs with $m=n+5=15b+r$,
$b\ge1$ and $0\le r<15$, the first four deletion counts, maximized
lexicographically starting at $C_1$, specify one isomorphism class.
It is the balanced Petersen subdivision $A_r$ in the [table](README.md).
Here $C_k$ counts sets of $k$ edges whose deletion leaves a connected
spanning graph. The claim is unrefereed. This proof uses no enumeration
of graph cores.

The two- and three-failure criteria below are special cases of
[Landgren and Steif](https://arxiv.org/abs/2407.20217), Theorems 6.1(a)
and 6.3. See also [Romero and Safe](https://doi.org/10.1016/j.dam.2025.10.028),
[Romero](https://doi.org/10.1002/net.70022) and
[Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256).
We give the argument here to make the range $b\ge1$ explicit. The key
step is to minimize two counts of edges between vertices having the larger
long-edge degree.

## One and two failures

The Petersen graph $P$ has the ten two-element subsets of five symbols
as vertices, with adjacency by disjointness. It is cubic and connected.
Three disjoint pairs would need six symbols, and any two vertices have
at most one common neighbor. Thus $P$ has no triangle or square.
In a cubic graph the cut of a set of $s$ vertices with $a$ internal
edges has size $3s-2a$. For the smaller side of a cut in $P$, we have
$a\le s-1$ if $s\le4$ and $a\le5$ if $s=5$. In particular the minimum
cut size is three, attained only at single vertices.

Any subdivision of $P$ is bridgeless, so $C_1=m$ is attainable.
In fact $C_2$ alone forces the next reduction. Repeatedly remove leaves
and their incident edges, preserving connectivity and the edge excess
five. A nonempty graph of minimum degree at least two remains. A leaf
edge is required for connectivity, and deleting any other edges preserves
connectivity exactly when it does so after pruning. Thus the connected
deletion counts are unchanged by pruning.

Suppress the remaining degree-two vertices. Since the edge excess is
positive there are higher-degree vertices. The degree-two vertices
induce disjoint paths, including
possible singletons. A cycle component there would be a whole connected
component. Each path with its two end edges gives a chain, possibly
returning to one vertex. Direct edges between higher-degree vertices
also count as chains. This works even with articulation vertices.

Let $H$ be the resulting connected multigraph on $v$ vertices with $c$
edges. Then $c-v=5$ and $2c\ge3v$, so $v\le10$ and $c\le15$.
Write $\ell_e$ for the chain lengths. Two deletions on one chain detach
a nonempty internal segment, including on a returning chain. With at most
one deletion per chain, each remaining segment reaches an endpoint.
Connectivity is then exactly connectivity of $H$ after deleting the hit
edges. This gives
$$
 C_k=\sum_{\substack{F\subseteq E(H),\ |F|=k\\ H-F\ \mathrm{connected}}}
             \prod_{e\in F}\ell_e,\qquad
 C_2\le\sum_{e<f}\ell_e\ell_f .
$$

Pad the length vector with zeros to 15 entries. If its sum is below
$m$, adding the missing units to a shortest entry strictly increases
the pair sum. Now the pair sum equals
$\binom m2-\sum_e\binom{\ell_e}2$. Moving a unit from $u$ to $w$
when $u\ge w+2$ decreases the subtracted sum by $u-w-1$.
Thus its minimum requires $r$ entries $b+1$ and $15-r$ entries $b$,
all positive even at $m=15$. The balanced Petersen subdivision attains
the bound. Equality therefore forces no pruning, $c=15$, $v=10$ and
cubic $H$.
It also forces 3-edge-connectivity, since any pair of distinct chains
disconnecting the core costs at least one further outcome. A loop leaves
only one edge out of its vertex, and a parallel pair leaves at most two
edges out of its two vertices. Both are impossible. Hence $H$ is simple.

## Three failures

Call a chain of length $b+1$ long. Write $d_v$ for the number of long
edges incident to vertex $v$ of $H$, and set $a(d)=b^{3-d}(b+1)^d$.
The sum of products over all triples of distinct chains depends only on
$b,r$. Every vertex star subtracts $a(d_v)$ from it to give $C_3$,
and every additional three-edge cut subtracts a positive product.
The sequence $a(0),\ldots,a(3)$ has strictly increasing first differences.
Since $\sum_v d_v=2r$, the star sum is minimized exactly when
$$
 q=\lfloor r/5\rfloor,\qquad d_v\in\{q,q+1\},\qquad
 h=\#\{v:d_v=q+1\}=2r-10q .
$$
This is a numerical lower bound on the loss. Attainment of this and the
next bound on $P$ is shown below. Thus a tie requires precisely these
degrees and only star cuts of size three. In particular a triangle is
impossible since its three outgoing edges would form another cut.

## Four failures

Again start with the sum of all products on four distinct edges.
Four-sets containing a star have total weight
$$
 \sum_v a(d_v)(m-3b-d_v),
$$
constant after the three-failure test. Two stars together need at least
five edges. Every other disconnecting four-set is a minimal cut. To see
which cuts occur, take the smaller side, of size $s\le5$. From
$3s-2a=4$ we have $s=2$ or $4$. These sides are an adjacent pair or a
square, respectively, since there are no triangles. Conversely each
such side gives a minimal four-edge cut. Indeed a four-edge cut cannot
contain a three-edge cut, since their symmetric difference would be a
one-edge cut. Distinct listed sides give distinct cuts because the graph
is connected and these sides all have size less than five.

Each square costs a strictly positive product. For an adjacent pair
$u,v$ joined by an edge of type $j$ ($1$ long, $0$ short), its cut
weight is
$$
 \frac{a(d_u)a(d_v)}{(b+j)^2}.
$$
Call vertices with $d_v=q+1$ high. Define
$$
 (m_1,m_0)=(r,15-r),\qquad (I_1,I_0)=((q+1)h,(2-q)h).
$$
Here $m_j$ counts edges of type $j$ and $I_j$ counts their high ends.
Let $E_j$ count those with **two** high ends. Expanding with
$A=a(q)$ and $D=a(q+1)-a(q)>0$ gives the total adjacent-pair loss
$$
 \sum_{j=0}^1\frac{m_j A^2+I_j AD+E_jD^2}{(b+j)^2},
 \qquad E_j\ge\max(0,I_j-m_j).
$$
Indeed $E_j-(I_j-m_j)$ counts edges of that type with two low ends.
In each type, equality means that one of the two same-degree pair
counts vanishes. This description is invariant under exchanging long
and short edges, even when all degrees are equal.

It remains to show that both lower bounds can be met together with
zero square loss. Then every other core loses strictly. A cubic graph
of order ten with no triangles or squares must be $P$. The three
neighbors of any root have six distinct further neighbors, exhausting
the vertices. These six induce a 2-regular graph, hence a six-cycle.
The two children of each neighbor must be opposite on the cycle to
avoid triangles and squares. This specifies the graph up to isomorphism.

## Attainment and uniqueness on the Petersen graph

Write $01$ for the pair $\{0,1\}$, and use permutations of the symbols.
Exchanging long and short edges handles $r>7$ from $15-r$.
The following cases exhibit and exhaust the possibilities up to symmetry.

* For $r=0,1$ there is one choice up to symmetry.
* For $r=2,3$ the long edges form an induced matching. After $01$–$23$
  the only vertices adjacent to neither end, excluding the ends, are
  $02,03,12,13$. Their two edges $02$–$13$ and $03$–$12$ are
  interchangeable. Take one or both.
* For $r=4$ the two unmatched vertices must be nonadjacent. Take $01,02$.
  The matching must include $34$–$12$. What remains is the cycle
  $03,14,23,04,13,24$ with two alternating matchings exchanged by
  swapping $1,2$.
* For $r=5$ take a perfect matching containing $01$–$23$. The four
  remaining vertices containing $4$ are independent and must be matched
  to the other four. The available edges between these two groups form
  the cycle $04,12,34,02,14,03,24,13$. Its two alternating matchings
  are exchanged by swapping $0,1$.
* For $r=6$ the two high vertices are nonadjacent, say $01,02$.
  Their common neighbor $34$ must have a long edge to one of them.
  Otherwise both high vertices use both their other neighbors, leaving
  $03,04,12,34$ to be matched, which is impossible. By symmetry let
  $01$ use $34,23$. Then $02$ uses $13,14$, and the remaining long
  edges must be $03$–$24$ and $04$–$12$.
* For $r=7$ the four high vertices induce one edge, which is long.
  Take $01$–$23$. The other two high vertices are a nonadjacent pair
  among $02,03,12,13$, say $02,03$ by symmetry. The six remaining
  long edges each join a high to a low vertex. Swapping $2,3$ lets
  $01$ use $24$. Then $03$ must use $12,14$, so $02$ must use
  $13,34$, leaving $23$ to use $04$.

These conditions depend only on $r$. Every other graph loses at its
first different count by $C_4$. This proves the claim. The
[checker](verify.py) also compares the masks in the table to these
conditions using all labelled placements.
