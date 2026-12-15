# Reduction to weighted cubic cores at excess five

**Unrefereed note.** Let $G$ be a connected simple graph with $n$ vertices
and $m=n+5$ edges. This note reduces every such $G$, with no divisibility
assumption on $m$, to a weighted cubic core: a simple three-edge-connected
cubic graph on $10$ vertices and $15$ edges, equipped with nonnegative
integer weights of total $m$. The reduction is coefficientwise, so it serves
both the spanning-tree count and the reliability polynomial.
The final classification of the weighted cores is not proved here. It is
isolated in §9 as explicit downstream bounds, so that the reduction can be
used wherever those bounds have been established.

## 0. Main statement

For a connected multigraph $H$, possibly with loops and parallel edges, and
weights $w_e\ge 0$, define the weighted deletion polynomial

$$
F_k(H,w)=\sum_{\substack{D\subseteq E(H),\ |D|=k\\ H-D\ \mathrm{connected}}}
\prod_{e\in D} w_e\qquad(k\ge 0),
$$

with the empty product equal to $1$. A loop contributes $2$ to the degree of
its vertex. For a simple graph $G$, $F_k(G,\mathbf 1)=C_k(G)$, the number of
$k$-edge subsets whose deletion leaves $G$ connected. In particular
$C_6(G)$ is the number of spanning trees of $G$: deleting six edges from a
connected graph with $m=n+5$ leaves a connected spanning graph on $n-1$
edges exactly when those edges form a spanning tree. Since a connected
spanning subgraph needs at least $n-1$ surviving edges, $C_k(G)=0$ for
$k>6$, and the reliability at independent edge-failure probability $p$ is

$$
R_G(p)=\sum_{k=0}^{6} C_k(G)\,p^k(1-p)^{m-k}.
$$

Write $m=15b+r$ with $b\ge 0$ and $0\le r<15$ only as notation; no step
below uses divisibility by $15$.

**Reduction Theorem.** *For every connected simple $G$ with $m=n+5$ there
are a simple three-edge-connected cubic graph $H^*$ on $10$ vertices and
$15$ edges, and nonnegative integers $w^*_e$ with sum $s\le m$, obtained by
the operations of §§2–6, such that for every $k\ge 0$*

$$
C_k(G)\le F_k(H^*,w^*),
$$

*with equality in every step except possibly a bridge-weight transfer in
§5, which is a weak increase. Moreover $s=m$ if and only if no leaf pruning
occurred. Padding $w^*$ to a vector $\hat w$ of total $m$ on the same core
by the rule in §7 gives $\hat w\ge w^*$ and*

$$
C_k(G)\le F_k(H^*,\hat w)\qquad\text{for all }k,
$$

*and if $s<m$ then the inequality is strict for every $1\le k\le 6$. If
$\hat w=w^*$ is entrywise positive and equality holds for some $k\ge 1$,
then no pruning, splitting, bridge transfer, or pair concentration
occurred: $G$ is the subdivision of $H^*$ obtained by replacing each core
edge $e$ by a path of length $\hat w_e$. Conversely every such subdivision
satisfies $C_k(G)=F_k(H^*,\hat w)$ for all $k$.*

The finite census invoked in §6 identifies the possible cores $H^*$ with
the $14$ isomorphism classes of simple cubic graphs on $10$ vertices with
edge-connectivity three. Everything else above is proved here.

## 1. Weighted counts, zeroes, loops, bridges

Each $F_k$ is multilinear and homogeneous of degree $k$ with nonnegative
coefficients, hence coordinatewise nondecreasing on the nonnegative
orthant. A bridge lies in no $D$ with $H-D$ connected, so $F_k$ is
independent of a bridge's weight. A loop, by contrast, may lie in $D$:
deleting a loop never disconnects what remains.

**Zero-contraction lemma.** *Let $Z=\{e:w_e=0\}$. Contracting every edge
of $Z$ (deleting a loop of $Z$) gives a multigraph $H/Z$ with
$F_k(H,w)=F_k(H/Z,w|_{E\setminus Z})$ for all $k$.*

Indeed, only sets $D$ disjoint from $Z$ contribute. For such a $D$,
$H-D$ is connected if and only if $(H-D)/Z$ is connected: a quotient of a
connected graph is connected, and conversely each fibre of the contraction
is connected in $H-D$ because all of $Z$ survives, so a connected quotient
with connected fibres has connected preimage. No forest or simplicity
hypothesis on $Z$ is needed; in particular a cyclic zero set is allowed.

Throughout, $c(H)=|E(H)|-|V(H)|$ denotes the edge count minus the vertex count. Pruning,
suppressing a degree-two vertex, splitting a vertex, and re-splitting in
§4 all preserve $c(H)$. Starting from $c(G)=5$, a final cubic graph with
$c=5$ and $3|V|=2|E|$ has $|V|=10$ and $|E|=15$.

## 2. Pruning leaves and suppressing degree-two vertices

Prune a leaf edge: an edge incident with a vertex of degree one. Such an
edge lies in every connected spanning subgraph, so no valid deletion set
$D$ contains it, and valid deletion sets of the graph before and after
pruning correspond bijectively with the same sizes and the same
connectivity. Hence every $C_k$ is unchanged. Each pruning lowers both
$|E|$ and $|V|$ by one, so the excess stays $5$. Repeated pruning ends at
a nonempty connected remnant of minimum degree at least two — an
edgeless one-vertex remnant would have excess $-1$ — and it cannot be
a tree, since the excess is $5$, and it is not a cycle, since a cycle has
excess $0$.

Now suppress the degree-two vertices of the remnant: each maximal chain
of degree-two vertices, together with its two end edges, becomes a single
edge of a multigraph $H_0$. Chains of length $\ell_e=1$ are direct edges
between vertices of degree at least three. A chain may return to the same
core vertex; it then becomes a loop of $H_0$. If there is only one core
vertex, excess five gives exactly six returning chains, hence six loops.
Parallel edges of $H_0$ arise from distinct chains with the same ends.
The lengths satisfy $\ell_e\ge 1$ and

$$
s=\sum_e \ell_e = |E(\text{remnant})|\le m,
$$

with equality if and only if no pruning occurred.

For a deletion set in the remnant, two deletions on one chain detach the
nonempty interval between them, which has no edge to the rest; this holds
on a returning chain as well, where the middle arc meets the rest only
through its two bounding failed edges. With at most one deletion per
chain, every surviving segment still reaches an endpoint of its chain,
for a returning chain both segments reach the base vertex. Thus the
remnant stays connected after deletions if and only if $H_0$ stays
connected after deleting the hit chains, and the failed link on a hit
chain can be chosen in $\ell_e$ ways. Therefore

$$
C_k(G)=C_k(\text{remnant})=F_k(H_0,\ell)\qquad\text{for all }k.
$$

This is an exact identity, also for chains of length $1$ and returning
chains.

## 3. Splitting to a cubic multigraph

While some vertex $v$ has degree $d>3$, choose two of its half-edges for
one side, split $v$ into two vertices joined by a new edge $j$ of weight
$0$, with degrees $3$ and $d-1$. Half-edges are split, not edges: a loop
at $v$ whose two ends go to opposite sides becomes an ordinary edge
between the sides, and a loop staying on one side stays a loop. The sum
of the positive parts of $\deg-3$ drops by exactly one at each split, so
the process ends at a cubic multigraph $H_1$ on $10$ vertices and $15$
edges. Splits preserve $c=5$ and connectedness, and the weights are the
lengths $\ell_e\ge 1$ on inherited edges and $0$ on joins, still summing
to $s$.

Every $F_k$ is unchanged: by the zero-contraction lemma applied to the
set of joins, terms meeting a join vanish and contracting the surviving
joins recovers the previous graph exactly, loops included. Hence
$F_k(H_1,w)=F_k(H_0,\ell)$ for all $k$, with zero weights now present.
From here $H$ is always a connected cubic multigraph on $10$ vertices
and $15$ edges with nonnegative integer weights summing to $s$. Loops and
parallel edges may still occur; §§5–6 remove bridges and disconnecting
pairs, after which the graph is simple.

## 4. The re-split move

The repairs in §§5–6 use one move. Let $e=uv$ be a non-loop edge of
weight $0$ in a cubic $H$. Contract $e$; the merged vertex carries the
four remaining half-edges, two formerly at $u$ and two formerly at $v$.
Regroup them crosswise — one $u$-half-edge and one $v$-half-edge at each
new endpoint — and join the endpoints by a new edge $e'$, again labelled
$e$ and of weight $0$. Every other edge keeps its identity and weight; an
edge whose ends fall on opposite new endpoints becomes an ordinary edge
between them, and an edge whose ends fall on the same side keeps both
ends there.

**Re-split lemma.** *Every $F_k$ is unchanged by a re-split. More
precisely, for every deletion test $D$ not containing the distinguished
edge, $H-D$ is connected if and only if $H_{\mathrm{new}}-D$ is
connected.*

Both graphs contract the distinguished zero edge to the same labelled
quotient on the remaining edge identities: an old loop at $u$ or $v$
becomes an ordinary edge between the new endpoints and contracts back to
a loop at the merged vertex, and every ordinary edge has the same merged
ends on both sides. The claim is the zero-contraction lemma applied to
both sides. In particular, bridge status and disconnecting-pair status of
every test avoiding the distinguished edge are the same before and after
the move. Only tests containing that edge can change, and that is exactly
what the repairs exploit. Cubicity, connectedness, the weight sum $s$,
and all weights by edge identity are preserved.

## 5. Removing bridges: the only weak step

Call the components of $H$ after deleting all bridge **edges** the
bridgeless components. Contracting each component gives the bridge tree,
a tree because $H$ is connected and every cycle lies inside a component.
A non-bridge edge has both ends in one component, since it lies on a
cycle whose edges are all non-bridges.

Suppose a bridge $e=uv$ exists and choose a leaf component $C$ of the
bridge tree, containing $u$ say, with $e$ its unique incident bridge.
First transfer the weight: move $w_e$ onto any other edge $f$ and set
$w_e=0$. Zeroing a bridge changes no $F_k$, because a bridge occurs in no
valid deletion set, and raising $w_f$ weakly increases every $F_k$ by
nonnegativity of the coefficients. This transfer is the only step in the
whole reduction that can strictly increase an $F_k$; it is an equality
when $w_e=0$ already or when $f$ is itself a bridge.

Now re-split at the zero bridge $e$. Let $g_1=ua_1$ and $g_2=ua_2$ be the
two arms at $u$ inside $C$: either two ordinary edges (possibly parallel,
$a_1=a_2$) or the two ends of one loop at $u$, since $\deg u=3$ and one
stub is $e$. The far ends are joined in $C-u$. Indeed, if $a_1\ne a_2$
lay in different components of $C-u$, take the component of $a_1$. Its
only edge to the rest of $H$ would be $g_1$: edges inside $C$ from that
component go only to $u$, via $g_1$ alone since $a_2$ is outside; and the
only edge from $C$ to its complement is $e$, at $u$. Then $g_1$ would be
a bridge inside a bridgeless component, impossible. If $a_1=a_2$ the
join is trivial.

Crosswise regrouping puts $g_1$ and $g_2$ at opposite new endpoints, so
in $H_{\mathrm{new}}$ a walk joins the endpoints of the re-split edge
$e$ without using $e$: along one arm, through the path in $C-u$, and
along the other arm. In the loop case the separated loop itself is such
an edge between the new endpoints. Hence $e$ is no longer a bridge; the
walk, not necessarily a simple cycle, is all that is needed. By the
re-split lemma every other edge keeps its bridge status, so the bridge
count drops by exactly one. No loop is created here: a parallel $u$–$v$
edge would put $e$ on a cycle, contrary to $e$ being a bridge. Repeat
until $H$ is bridgeless.

A bridgeless cubic graph is loopless. A loop at $u$ uses two stubs and
leaves only the third edge $e=uv$ to connect $u$ to the rest, so $e$
would be a bridge. Loops therefore survive only into the bridge phase,
where the arm argument above handles them, and are absent from §6 on.

## 6. Removing disconnecting pairs, and simplicity

Now $H$ is bridgeless and loopless. Let $\{e,h\}$ be a disconnecting pair:
$H-\{e,h\}$ is disconnected but neither deletion alone disconnects.
Deleting two edges and leaving at least three components would make one
of them a bridge, by looking at an end component of the component tree,
so $H-\{e,h\}$ has exactly two shores $X$ and $Y$. Both $e$ and $h$ cross
between the shores, every other edge is internal to a shore, and there is
no other crossing edge.

**Exact concentration.** Write $O$ for the other edges and $S=D\cap O$.
If $D$ contains both $e$ and $h$, then $H-D$ is disconnected. If $D$
contains exactly one of them, $H-D$ is connected if and only if both
$X-S$ and $Y-S$ are connected, the surviving crossing edge being the only
link between shores. If $D$ contains neither, connectedness depends only
on $S$. Hence, for $k\ge 1$,

$$
F_k(H,w)=B_k+(w_e+w_h)A_{k-1},
$$

where $A_{k-1}$ is the total weight of the sets $S$ with $|S|=k-1$ and
$X-S$, $Y-S$ connected, and $B_k$ is the contribution of sets avoiding
$e$ and $h$. So $F_k$ depends on $w_e,w_h$ only through their sum, zeros
included. Concentrating the sum on $h$ and setting $w_e=0$ preserves
every $F_k$ exactly. Then re-split at $e$; by §4 all $F_k$ stay unchanged.

**Distinct ends and shore-minus-endpoint connectedness.** Write
$e=uv$ and $h=u_2v_2$ with $u,u_2\in X$ and $v,v_2\in Y$. Neither shore
is a singleton: a singleton shore would have three boundary stubs, since
the graph is loopless and cubic, but only two edges cross. Also
$u\ne u_2$: otherwise the third edge at $u$, internal to $X$ because the
only crossing edges are $e$ and $h$ at $u$, would be the only edge from
the component of its other end in $X-u$ to the rest of $H$, hence a
bridge. Symmetrically $v\ne v_2$.

Let $g_1=ua_1$, $g_2=ua_2$ be the arms at $u$; they are ordinary edges
inside $X$, possibly parallel, and possibly ending at $u_2$. Claim:
$X-u$ is connected and contains $a_1$, $a_2$, and $u_2$. First, a
component of $X-u$ containing neither $a_1$ nor $a_2$ nor $u_2$ would be
isolated in $H$: its edges to $u$ would be arms ending in it, and the
crossing edges meet $X$ only at $u$ and $u_2$. Next, the component
containing $u_2$ also contains an arm end: otherwise its only edge to
the rest of $H$ is $h$, since its edges to $u$ would be arms ending in
it and there are no other crossing edges at $u_2$ — making $h$ a bridge.
Finally $a_1$ and $a_2$ lie in the same component: if not, the one of
their components missing $u_2$ has only its own arm to $u$ as an edge to
the rest of $H$, making that arm a bridge. Hence $a_1$ and $a_2$ lie in
one component, the $u_2$ component contains an arm end and is therefore
that same component, and by the first step there is no other component.
The
two-vertex shore $X=\{u,u_2\}$ with two parallel internal edges is
included: then $X-u=\{u_2\}$. Symmetrically $Y-v$ is connected and
contains the arms at $v$ and $v_2$.

**The re-split edge is in no bridge or pair.** Re-split crosswise so that
the new endpoints $p$ and $q$ each receive one arm from $u$ and one arm
from $v$; call the new edge $e$ again, of weight $0$. No loop is created:
the arms keep their far ends in $X\setminus\{u\}$ and
$Y\setminus\{v\}$, $h$ is unchanged, and only $e$ joined $u$ to $v$. Write $X'=X-u$ and $Y'=Y-v$. In $H_{\mathrm{new}}-e$, the
connected graph $X'$ attaches to both $p$ and $q$ through the arms, $Y'$
does likewise, and $h$ joins $u_2\in X'$ to $v_2\in Y'$; so
$H_{\mathrm{new}}-e$ is connected. For any further edge $g$, we check
$H_{\mathrm{new}}-e-g$:

- $g=h$: $X'$ and $Y'$ are intact and each attaches to both $p$ and $q$.
- $g$ inside $X'$: each component of $X'-g$ contains an arm end or $u_2$.
  Otherwise that component would meet the rest of $H$ only through $g$,
  making $g$ a bridge of the bridgeless $H$. Such a component attaches
  to $p$ or $q$ through its arm, or to the intact $Y'$ through $h$ at
  $u_2$; and $Y'$ intact attaches $p$ to $q$.
- $g$ an arm at $u$: $X'$ is intact, attaches through the other arm and
  through $h$ to $Y'$, and $p$ reaches everything through its $Y$-arm.
- $g$ inside $Y'$ or a $v$-arm: symmetric, with $X'$ intact.

Every edge is in one of these categories, so $e$ lies on no disconnecting
pair in $H_{\mathrm{new}}$ and is not a bridge. Tests avoiding $e$ are
unchanged by the re-split lemma, so bridges stay absent and disconnecting
pairs not containing $e$ persist with the same edge identities, while
$\{e,h\}$ and every pair through $e$ disappear. The pair count therefore
strictly drops. Iterate until no disconnecting pair remains.

The final graph $H^*$ is bridgeless with no disconnecting pair, hence
three-edge-connected. It is simple: it is loopless, and a parallel pair
between $u$ and $v$ would leave exactly two boundary stubs from
$\{u,v\}$ to the other eight vertices, whose deletion disconnects $H^*$;
a triple of parallel edges would already disconnect $H^*$. By the finite
census of simple cubic graphs on $10$ vertices, $H^*$ is isomorphic to
one of the $14$ classes with edge-connectivity three. This completes the
chain $C_k(G)\le F_k(H^*,w^*)$ of the Reduction Theorem, with equality
throughout except possibly at bridge transfers.

## 7. Padding to total weight $m$

Pruning may have made $s<m$. Since $G$ has a spanning tree, $C_6(G)>0$,
and the chain gives $F_6(H^*,w^*)\ge C_6(G)>0$. Some deletion monomial of
$F_6(H^*,w^*)$ therefore has all six weights positive. Fix such a set
$D$ and a coordinate $e_0\in D$, and add $\Delta=m-s$ to $w^*_{e_0}$,
giving $\hat w$ of total $m$.

For each $1\le k\le 6$, $F_k(H^*,\hat w)>F_k(H^*,w^*)$ when
$\Delta>0$. Indeed, $F_k$ is affine in the coordinate $e_0$, and its
coefficient is positive: any $k$-subset $S$ of $D$ containing $e_0$ is a
valid deletion set because $H^*-S$ contains the connected graph $H^*-D$,
and the remaining factors of $S$ have positive weight, since they lie in
$D$. Increasing that coordinate by $\Delta$ thus adds a positive amount
to every $F_k$ with $1\le k\le 6$ at once; $F_0=1$ is unchanged. When
$s=m$ there is nothing to pad and $\hat w=w^*$. In all cases
$C_k(G)\le F_k(H^*,\hat w)$ for all $k$, strict for $1\le k\le 6$ if
pruning occurred.

## 8. Equality and zero weights

Edge identities are never deleted after suppression: splits add joins,
re-splits rename the distinguished edge, and transfers or concentrations
change only weights. Weights change only at a bridge transfer, where the
source bridge is set to $0$ and a recipient is increased, and at a pair
concentration, where the source $e$ is set to $0$ and $h$ receives the
sum. Splits create joins of weight $0$ and never change old weights;
re-splits change no weights.

**Last-zero lemma.** *If $\hat w=w^*$ is entrywise positive, then no
pruning, splitting, bridge transfer, or pair concentration occurred.*

Pruning is excluded by $s=m$. If a bridge or pair operation occurred,
consider the last one. Its source edge was set to $0$, survived its
re-split as an edge of the graph, and no later weight change touched it,
so the final $w^*$ has a zero coordinate — contradicting positivity.
Earlier zeroes can be cured by later transfers; the last one cannot.
If no bridge or pair operation occurred but a split did, the split graph
is already the final core and a join of weight $0$ remains an edge of it,
again a contradiction.

Hence, when $\hat w=w^*>0$ and $C_k(G)=F_k(H^*,\hat w)$ for some
$k\ge 1$, every step was vacuous: $H_0$ was already a simple
three-edge-connected cubic graph, $\ell=\hat w$, and $G$ is its
subdivision with path lengths $\hat w_e$. Positivity is essential and is
exactly what excludes zero lengths manufactured by splits, transfers,
and concentrations. Conversely, a subdivision of $H^*$ with lengths
$\hat w>0$ needs no split (its core is already cubic) and no repair (the
core has no bridge or disconnecting pair), so §2 alone gives
$C_k(G)=F_k(H^*,\hat w)$ for all $k$.

## 9. Interfaces: spanning trees and reliability

The reduction feeds the two classifications through the padded weighted
core. The bounds on weighted cores used below — root concavity of
$F_k^{1/k}$ on the positive orthant from the log-concavity theory of
matroid basis polynomials, continuity to zeroes, anchor tangent planes,
and finite orbit comparisons — are downstream inputs, not part of the
reduction. At any fixed $m$, *if* such a bound has been established it
transfers to all connected simple $G$ with $m=n+5$ as follows.

**Spanning trees.** Suppose that for every core $H$ among the $14$ and
every nonnegative integer $\hat w$ of total $m$,
$F_6(H,\hat w)\le \tau_m$, with equality only for a positive winning
vector $\hat w$ on a winning core. Then $C_6(G)\le\tau_m$ for all $G$, and
equality in the chain forces $s=m$ by the strict padding in §7, so
$\hat w=w^*$ is positive as in §8 and the unique maximizer
up to isomorphism is the winning subdivision.

**Reliability.** For $0<p<1$ put
$\hat R_{H,\hat w}(p)=\sum_{k=0}^{6}F_k(H,\hat w)p^k(1-p)^{m-k}$.
§§2–7 give $R_G(p)\le\hat R_{H^*,\hat w}(p)$ term by term, since every
multiplier $p^k(1-p)^{m-k}$ is positive. Suppose that for each
$0<p<1$, $\hat R_{H,\hat w}(p)\le\rho_m(p)$ for all cores and total-$m$
weights, with equality only for positive winning vectors at that $p$.
Then $R_G(p)\le\rho_m(p)$, and equality at any such $p$ forces equality
for the weighted competitor $(H^*,\hat w)$ and $s=m$ by the strict
padding in §7, hence positivity and, by §8, $G$ is the winning
subdivision. This transfer needs no
coefficientwise dominance of the winner over rivals: the reduction
compares $G$ with its own weighted core in every coefficient, and the
downstream bound then compares that one weighted competitor at the same
$p$, which is what allows a single crossing between two weighted winners
in a residue row while excluding every other original graph at every
$p$.

## Prior work and scope

The suppression identity of §2 is the near-zero mechanism behind the
criteria of [Landgren and Steif](https://arxiv.org/abs/2407.20217),
Theorems 6.1(a) and 6.3, in greater generality; see also
[Romero and Safe](https://doi.org/10.1016/j.dam.2025.10.028) on the
endpoint strategy at corank five. The candidate balanced Petersen
placements at $1\le r\le 14$ are credited to the database of
[Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256),
§5.5. [Romero](https://doi.org/10.1002/net.70022) already establishes
the entire $m=15b+9$ family, including the prior nonexistence of a
uniform winner in that residue. The root concavity used downstream is
the graph case of the matroid basis-polynomial log-concavity method
associated with Adiprasito, Huh and Katz, with Anari, Oveis Gharan and
Vinzant, and with Brändén and Huh. The $19$ simple cubic classes on $10$
vertices, $14$ of them three-edge-connected, are the finite labelling
enumeration described in the [companion Petersen notes](../README.md);
the switch polynomials and candidate masks are tabulated there as well,
and the suppression argument is written out in the
[near-zero note](../near-zero.md). No
priority claim is made.

Scope: §§1–8 are proved for every connected simple $G$ with $m=n+5$,
leaves, bridges, loops and parallel edges in intermediate multigraphs,
returning chains, and zero weights included. The census is a finite
enumeration. The bounds in §9 hold only at sizes where the downstream
concavity, anchor, and orbit arguments have been verified; the
reduction itself adds no further restriction. No computation is used in
§§1–8.
