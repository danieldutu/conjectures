# Spanning-tree uniqueness from fifteen links

**Unrefereed manuscript. No priority claim and no external validation
is asserted.** The analytic arguments are proved here. The finite
inputs are listed exactly in Section 8: each entry states what is
assumed, what a certificate for it consists of, and which script in
this folder checks it. Inputs not recomputed by these scripts are
hypotheses of the theorems, not conclusions.

Prior work is credited in Section 10. In particular, [Romero](https://doi.org/10.1002/net.70022)
already proved that no graph is uniformly most reliable in residue
$9$ modulo $15$, and the balanced placements $A_r$ below are credited
to [Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256).

## 1. Scope and definitions

All graphs are connected and simple, with $n$ vertices and $m=n+5$
edges, and $m\ge 15$. Write $m=15b+r$ with $b\ge1$ and $0\le r<15$,
and $t=m/15$.

The Petersen graph $P$ has the ten two-element subsets of
$\{0,1,2,3,4\}$ as vertices, adjacent when disjoint. Its edges, in
the order used throughout, are
$01\!-\!23, 01\!-\!24, 01\!-\!34, 02\!-\!13, 02\!-\!14, 02\!-\!34,
03\!-\!12, 03\!-\!14, 03\!-\!24, 04\!-\!12, 04\!-\!13, 04\!-\!23,
12\!-\!34, 13\!-\!24, 14\!-\!23$,
where $01\!-\!23$ joins the vertices $\{0,1\}$ and $\{2,3\}$.
A *balanced Petersen subdivision* replaces each of $r$ marked core
edges by a path of length $b+1$ and the other $15-r$ edges by paths
of length $b$. A mask marks the long edges at its set bits in the
order above. The placements $A_r$ and, where needed, $B_r$ are:

| $r$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $A_r$ | 0 | 1 | 9 | 73 | 649 | 5393 | 683 | 747 | 1771 |
| $B_r$ | | | | | | 651 | 603 | 731 | |

| $r$ | 9 | 10 | 11 | 12 | 13 | 14 |
|---:|---:|---:|---:|---:|---:|---:|
| $A_r$ | 6043 | 15261 | 7647 | 4095 | 8191 | 16383 |
| $B_r$ | 1759 | | | | | |

For a graph $H$ and nonnegative weights $y$ on its edges, let
$F_k(H,y)$ be the sum of $\prod_{e\in F}y_e$ over $k$-edge sets $F$
whose deletion leaves $H$ connected, for $0\le k\le 6$. If $y$ is
the length vector of a subdivision of $H$, then $F_k(H,y)=C_k$ of
the subdivision, where $C_k$ counts connected outcomes with exactly
$k$ deletions: two deletions on one subdivided path detach an
internal segment, so surviving deletion sets meet each path at most
once. At $k=6$ the count $C_6$ is the number of spanning trees.
A length vector is *balanced* if it is a permutation of
$(b+1)^r b^{15-r}$, and *unbalanced* otherwise.

With independent edge failures of common probability $p$ and odds
$x=p/(1-p)$, reliability is
$R(p)=(1-p)^m\sum_{k=0}^{6}C_kx^k$.
Section 2 proves the spanning-tree classification for every
$m\ge15$. Section 7 states the all-probability classification from
$m\ge30$ as a conditional theorem with named finite inputs.

## 2. The spanning-tree theorem

**Theorem 1.** Assume the reduction and census below and the finite ceilings, balanced, variance, ball and branch comparisons of Section 8. Among connected simple graphs with $m=n+5\ge15$, the
unique maximizer of the spanning-tree count $C_6$, up to isomorphism,
is the balanced Petersen subdivision $B_r$ when $(b,r)$ is
$(1,5)$, $(1,7)$, or $r\in\{6,9\}$ with $b\ge1$; otherwise it is
$A_r$. In terms of $m$ alone: $B$ at $m=20$ and $m=22$ and at every
$m\ge15$ with $m\equiv6$ or $9\pmod{15}$, and $A$ at every other
$m\ge15$.

The proof imports the reduction from the companion note
[reduction.md](reduction.md) in this folder, in exactly the
following form.

* **(R1)** From every connected simple $G$ with $m=n+5$ one obtains
  an eligible core $H^*$, meaning one of the fourteen labelled
  simple cubic cores on ten vertices with no disconnecting pair,
  and nonnegative integers $w^*$ summing to $s\le m$ with
  $C_k(G)\le F_k(H^*,w^*)$ for all $k\le6$. Equality holds through
  pruning, suppression, splitting and re-splitting, weakly at
  bridge transfers, and with equality at pair concentrations.
* **(R2)** If $s<m$ and $F_6(H^*,w^*)>0$, adding $m-s$ to one
  coordinate of a positive tree monomial strictly increases $F_6$
  (the polynomial is affine in that coordinate with positive
  coefficient), and similarly increases every $F_k$, $k\ge1$,
  because every $k$-subset of that monomial containing the
  coordinate still leaves the core connected.
* **(R3)** If any bridge, pair or split operation occurred, $w^*$
  has a zero coordinate. At an optimum (R2) first forces $s=m$, ruling out pruning. If $w^*$ is also positive, $G$ must itself be the subdivision of $H^*$ with lengths $w^*$.
* **Census.** The fourteen eligible cores are complete: their
  labelled mass is $9{,}238{,}320$ and their tree counts
  $\tau_H=F_6(H,\mathbf 1)$ are distinct, with maximum $2000$ at
  the Petersen graph.

The analytic lemmas in Sections 3 to 6 are proved here. Section 6
assembles them with (R1)–(R3) and the finite inputs of Section 8.

## 3. The determinant identity

**Lemma 1.** Let $H$ be any connected graph with $15$ edges and
$10$ vertices, $V$ a $6\times15$ matrix whose orthonormal rows span
the cycle space of $H$, and $\tau_H$ the number of spanning trees
of $H$. For all real $y$,
$$
F_6(H,y)=\tau_H\det\bigl(V\operatorname{diag}(y)V^{\mathsf T}\bigr).
$$

*Proof.* By Cauchy–Binet the determinant is
$\sum_{F}\det(V_F)^2\prod_{e\in F}y_e$ over $6$-subsets $F$.
Extend $V$ by an orthonormal basis $N$ of the cut space to an
orthogonal $15\times15$ matrix $Q$. Jacobi's complementary-minor
identity gives $|\det V_F|=|\det N_{F^c}|$. Write $N=SB$ with $B$ a
reduced incidence matrix; $S$ is invertible since both have the
cut space as row space, and network-matrix total unimodularity by
leaf induction gives $\det B_T=\pm1$ if the $9$-set $T$ is a
spanning tree and $0$ otherwise. Hence $\det(V_F)^2$ is a constant
$c_H^2$ on cotrees and $0$ elsewhere. Summing over $F$ gives
$\det(VV^{\mathsf T})=1=\tau_Hc_H^2$. A bridge column of $V$ is
zero and a bridge lies in no cotree, consistently on both sides.
For Petersen $\tau=2000$. ∎

## 4. Whitening, the shell bound, and the lattice step

Fix a core $H$ and a positive rational anchor $y_0$ with $\sum y_0=15$. Put
$S_0=V\operatorname{diag}(y_0)V^{\mathsf T}>0$,
$V_0=S_0^{-1/2}V\operatorname{diag}(y_0)^{1/2}$, so
$V_0V_0^{\mathsf T}=I_6$. Let $F_0=F_6(H,y_0)$,
$g=\nabla F_6(H,y_0)$, $\eta_H=15\max(g)/(6F_0)$, and
$U_H=F_0\eta_H^6=(15\max g)^6/(6^6F_0^5)$.
For a rival $y\ge0$ let $\mu_1,\dots,\mu_6\ge0$ be the eigenvalues
of $V_0\operatorname{diag}(y/y_0)V_0^{\mathsf T}$, so by Lemma 1
$F_6(H,y)/F_0=\prod\mu_i$. Their mean is
$\bar\mu(y)=(g\cdot y)/(6F_0)$: indeed
$g_e/F_0=(V^{\mathsf T}S_0^{-1}V)_{ee}$ by Jacobi's formula for the
log-derivative of the determinant. The centred variance
$S_c(y)=\sum_i(\mu_i-\bar\mu)^2$ equals $z^{\mathsf T}G_cz$ with
$z=y/y_0$, $G_{ef}=(v_e\cdot v_f)^2$ for columns $v_e$ of $V_0$,
$w_e=\|v_e\|^2$, $G_c=G-ww^{\mathsf T}/6$; writing
$M_H=D_0^{-1}G_cD_0^{-1}$ with $D_0=\operatorname{diag}(y_0)$ gives
$S_c(y)=y^{\mathsf T}M_Hy$, and $S_c$ vanishes on the anchor ray:
$S_c(y)=(y-ty_0)^{\mathsf T}M_H(y-ty_0)$ for $t=m/15$. All entries
of $M_H$ are rational, since with $\Pi=V_0^{\mathsf T}V_0$ the
$y_0$-weighted cycle projection, $G_{ef}=\Pi_{ef}^2$,
$w_e=\Pi_{ee}$, and for a rational cycle basis $C$ we have $\Pi_{ef}=\sqrt{y_{0,e}y_{0,f}}[C^{\mathsf T}(CD_0C^{\mathsf T})^{-1}C]_{ef}$. The diagonal and squared entries are therefore rational.

**Lemma 2 (shell bound).** With $s=\sqrt{S_c(y)/30}/\bar\mu(y)$
when $F_6(H,y)>0$,
$$
F_6(H,y)\le F_0\bar\mu(y)^6(1+5s)(1-s)^5.
$$
In particular $F_6(H,y)\le F_0\bar\mu(y)^6\le U_Ht^6$ for
$\sum y=m$ (the *tangent bound*), and if
$S_c(y)\ge\alpha_H\|y-ty_0\|^2$ on the sum-zero subspace then
$F_6(H,y)\le U_Ht^6\operatorname{disc}(s_{\min})$ with
$s_{\min}^2=\alpha_H\|y-ty_0\|^2/(30(t\eta_H)^2)$, where
$\operatorname{disc}(s)=(1+5s)(1-s)^5$ is decreasing on $[0,1)$.

*Proof.* Shrink $\mu_i(u)=\bar\mu+u(\mu_i-\bar\mu)$. The function
$\sum\log\mu_i(u)$ has derivative $0$ at $u=0$ and nonpositive
second derivative, so shrinking weakly increases the product; the
shell $\sum(\mu_i(u)-\bar\mu)^2=30a^2$, $0<a\le a_0$ with
$a_0=\sqrt{S_c/30}$, has every $|\mu_i(u)-\bar\mu|\le5a$ by
Cauchy–Schwarz on the other five deviations. The quadratic
matching $\log$ and its derivative at $\bar\mu-a$ and its value at
$\bar\mu+5a$ has Hermite error
$\log x-Q(x)=\frac{2}{6\xi^3}(x-\bar\mu+a)^2(x-\bar\mu-5a)\le0$
for $0<x\le\bar\mu+5a$, since the third derivative of $\log$ is
$2/x^3>0$. Summing over the spectrum,
which shares its first two moments with
$(\bar\mu+5a,\bar\mu-a,\dots,\bar\mu-a)$, gives the bound at the
shell; $S_c=0$ is AM–GM. The bound is increasing in $\bar\mu$ and
decreasing in $a$, and $F_0(t\eta_H)^6=U_Ht^6$ by definition. ∎

**Lemma 3 (lattice shell).** Let $y$ be an unbalanced nonnegative
integer vector with sum $m=15b+r$. Then
$\|y-t\mathbf 1\|^2\ge v+2$ where $v=r(15-r)/15$.

*Proof.* With $z=y-b\mathbf1$, $\|y-t\mathbf1\|^2=v+\sum z_i(z_i-1)$.
Each summand is a nonnegative even integer, zero only at
$z_i\in\{0,1\}$; unbalanced means some $z_i\notin\{0,1\}$, giving
at least $2$. ∎

For Petersen itself the anchor $y_0=\mathbf1$ suffices:
edge-transitivity makes $g$ constant, so $\eta=1$, $U=2000$, and
$S_c(y)=\delta^{\mathsf T}(K\circ K)\delta$ for
$\delta=y-t\mathbf1$, where $K=V^{\mathsf T}V$ is the cycle
projection. The next lemma bounds this form.

**Lemma 4 (Petersen variance).** On zero-sum vectors,
$\frac1{10}\|\delta\|^2\le\delta^{\mathsf T}(K\circ K)\delta
\le\frac{11}{50}\|\delta\|^2$.

*Proof.* Let $A$ be the Petersen adjacency matrix and $L$ the
line-graph adjacency. In the two-subset model adjacent vertices
have no common neighbour and nonadjacent distinct vertices
exactly one, so $A^2=2I-A+J$ and $(3I-A)(4I+A)/10=I-J/10$; hence
$(4I+A)/10$ inverts the Laplacian $3I-A$ on $\mathbf1^\perp$ and
$K=I-B^{\mathsf T}(4I+A)B/10$ for signed incidence $B$. Entrywise,
$K_{ee}=2/5$; incident edges have $|K_{ef}|=1/5$; disjoint edges
with exactly one joining edge have $|K_{ef}|=1/10$ (there is no
$C_3$ or $C_4$); disjoint edges with no joining edge have $0$.
Squaring by entry type gives
$K\circ K=(J+15I+3L-D)/100$ where $D$ counts disjoint pairs with
no joining edge. Entrywise $D=J+3I-L^2$, so on zero-sum vectors
the form is $\delta^{\mathsf T}(12I+3L+L^2)\delta/100$. With $N$
the unsigned incidence matrix, $N^{\mathsf T}N=L+2I$ and
$NN^{\mathsf T}=A+3I$; nonzero eigenvalues pass between the two,
and $A$ has spectrum $3,1,-2$ from $A^2=2I-A+J$. Thus $L$ on
$\mathbf1^\perp$ takes values in $\{2,-1,-2\}$, and
$(12+3a+a^2)/100$ is $11/50,1/10,1/10$ there. ∎

## 5. Root concavity and the Petersen sphere estimate

**Lemma 5 (root concavity).** Let $\Gamma$ be connected and simple
with cyclomatic number $R\ge2$. For any $2\le d\le R$ let $f$ be its degree-$d$ deletion
polynomial. Then $f^{1/d}$ is concave on the positive orthant.

*Proof.* The Hessian $H$ of $f$ at $x>0$ has zero bridge rows. Omit these coordinates from all sums and divisions. We induct on the degree for all ranks at least that degree. For
distinct nonbridges $e,h$, some valid $d$-set contains both iff
$\Gamma-e-h$ is connected. Indeed, retain a spanning tree after deleting the pair and delete another $d-2$ of the remaining $R-2$ edges outside this tree. Conversely, restoring edges preserves connectivity. Thus $\Gamma-e-h$ disconnects iff $e$ is a
bridge of $\Gamma-h$, iff every cycle through $e$ uses $h$, and
the symmetric condition is equivalent. Forbidden pairs are thus
exactly pairs with the same cycle set, partitioning nonbridges
into classes with complete multipartite Hessian support. There are at least two classes since two edges outside any spanning tree form a valid pair. For
$d=2$ the quadratic form is $(\sum z)^2-\sum_B(\sum_Bz)^2$ over
classes $B$: nonpositive on the zero-sum hyperplane and positive
at $\mathbf1$, so exactly one positive eigenvalue. For $d\ge3$,
$f_i=\partial_if$ is the degree-$(d-1)$ deletion polynomial of
$\Gamma-i$ of rank $R-1\ge d-1$. New bridges give zero rows. Euler homogeneity gives $H_i x=(d-2)H e_i$ for the coordinate vector $e_i$. Induction gives its Hessian $H_i$ one positive
eigenvalue, with $(Hx)_i=(d-1)f_i(x)>0$ and
$x^{\mathsf T}H_ix=(d-2)(Hx)_i>0$. The one-positive-eigenvalue
inequality $z^{\mathsf T}Qz\le(z^{\mathsf T}Qx)^2/(x^{\mathsf T}Qx)$,
applied to each $H_i$, weighted by $x_i$ and summed using
$\sum_ix_iH_i=(d-2)H$, gives $z^{\mathsf T}Hz\le\sum_i
x_i((Hz)_i)^2/(Hx)_i$. With $D=\operatorname{diag}(x_i/(Hx)_i)$
on nonbridges and $M=D^{1/2}HD^{1/2}$ this is $M^2-M\succeq0$, so
eigenvalues of $M$ are $\le0$ or $\ge1$. But $M$ fixes the
positive vector $D^{-1/2}x$, and conjugating by its diagonal
gives a row-stochastic matrix with connected support, so all
eigenvalues have modulus $\le1$; the unique positive eigenvalue
is $1$, simple by maximum propagation. Congruence transfers
inertia to $H$. Finally $x^{\mathsf T}Hx=d(d-1)f$ and
$Hx=(d-1)\nabla f$ convert this into
$f\,z^{\mathsf T}Hz\le\frac{d-1}{d}(z^{\mathsf T}\nabla f)^2$,
negative semidefiniteness of the Hessian of $f^{1/d}$. ∎

Consequently, at any anchor $q>0$,
$F_k(H,y)\le(\nabla F_k(q)\cdot y)^k/(k^kF_k(q)^{k-1})$ for
$y>0$, extended by continuity to $y\ge0$; and along a ray from
the constant vector $t\mathbf1$ on Petersen, where the gradient
is constant by edge-transitivity, $F_k^{1/k}$ is nonincreasing in
the zero-sum direction.

**Lemma 6 (sphere estimate).** Let $b\ge2$ and $y$ an unbalanced nonnegative integer vector with sum $m=15b+r$. Then
$(C_6(A_r)-F_6(P,y))/t^4>17$.

*Proof.* Put $w=v+2$ and $\delta=y-t\mathbf1$, so
$\|\delta\|^2\ge w$ by Lemma 3, and $t^2>w$ since
$t^2-w\ge2-11r/15+16r^2/225>0$. Contract to
$y_c=t\mathbf1+\lambda\delta$ with $\lambda=\sqrt{w/\|\delta\|^2}$;
Lemma 5 gives $F_6(P,y)\le F_6(P,y_c)$. Write
$I+H=V\operatorname{diag}(y_c/t)V^{\mathsf T}$. The eigenvalues of $H$
$s_i$ exceed $-1$, sum to $0$ (using $K_{ee}=2/5$), and
$Q=\sum s_i^2$ lies in $[q/t^2,11w/(50t^2)]$ with $q=w/10$ by
Lemma 4, the top end $<1$. For $s>-1$,
$\log(1+s)\le s-s^2/2+|s|^3/3$, so
$\log\det(I+H)\le-Q/2+Q^{3/2}/3$, decreasing in $Q$ on $[0,1]$;
with $\exp(-u)\le1-u+u^2/2$ this yields
$(2000t^6-F_6(P,y))/t^4\ge100w[1-2\sqrt q/(3t)-q/(4t^2)]$.
From $t^2>w=10q$ the bracket exceeds $19/25$
(since $2/(3\sqrt{10})+1/40<6/25$), so the left side exceeds
$76w$. The witness expansion
$C_6(A_r)=2000t^6-J_rt^4+c_3t^3+c_2t^2+c_1t+c_0$ has
$J=(0,\frac{400}3,\frac{640}3,240,\frac{940}3,\frac{1000}3,380,
\frac{1180}3,\frac{1180}3,380,\frac{1000}3,\frac{940}3,240,
\frac{640}3,\frac{400}3)$ and
$(2000t^6-C_6(A_r))/t^4\le J_r+25$ for $t\ge2$ (tail $393/16$ at
$t=2$); [large.py](large.py) recomputes these coefficients.
Since $\min_r(76w-J_r)=212/5$, the gap over $A_r$ exceeds
$(212/5-25)t^4>17t^4$. ∎

## 6. Assembly: spanning trees at every $m\ge15$

*Sizes $m\ge30$ ($b\ge2$).* Let $G$ reduce to $(H^*,\hat w)$ of
total $m$ as in (R1)–(R2). If $H^*$ is not Petersen, $F_6$ loses
to $C_6(A_r)$ by the tangent ceilings $U_H$ of Table 2 in
Section 8: from $39$ links by the common ceiling
$1937.078886$ against $2000-(J_r+25)/t^2$, at $30$ to $34$ and
$38$ links directly, and at $35$ to $37$ links for cores other
than core $5$ by their own ceilings; [large.py](large.py)
verifies each comparison. For core $5$ at $35$, $36$ and $37$ links, the same checker verifies all $24$ unbalanced branches in **F-branch** and evaluates all $14{,}443$ balanced masks directly. The largest balanced counts are $305{,}760$, $361{,}053$ and $426{,}345$, respectively. The winning Petersen counts exceed them by $6{,}740$, $9{,}247$ and $9{,}546$. These direct comparisons suffice for the three sizes independently of the all-probability argument.
If $H^*$ is Petersen and $\hat w$ unbalanced, Lemma 6 gives a
deficit from $2000t^6$ exceeding that of $A_r$ (and that of $B_r$ at
$r=6,9$, where $B_r>A_r$). If balanced but not the winning
orbit, [the orbit calculation](identities/balanced.py) decides every Petersen orbit:
shifted at $b=2$ the difference $C_6(A_r)-C_6(\text{rival})$ has
positive constant term and nonnegative coefficients, except on
the $B_r$ orbit at $r=6,9$ where the reverse shift at $b=1$ is
positive. Equality in (R1)–(R2) then forces, by (R3), a positive
balanced subdivision, proving uniqueness up to isomorphism for
$m\ge30$.

*Sizes $15\le m\le29$ ($b=1$).* On Petersen, an unbalanced $y$ has
eigenvalues $\mu_i$ summing to $6t$ with
$\sum(\mu_i-t)^2=\delta^{\mathsf T}(K\circ K)\delta\ge U/10$ by
Lemma 4, where $U=v+2$ as in Lemma 3. Contracting deviations to
$\sum(\mu_i-t)^2=30a^2$ with $300a^2\le U$ only increases the
product, every contracted eigenvalue is at most $t+5a$, and the
Hermite majorization in Lemma 2 gives
$F_6(P,y)\le2000(t+5a)(t-a)^5$ (singular cases give $0$).
[The interpolation check](identities/small.py) takes $a$ rounded down to four decimals and
verifies a margin of at least $149$ below $C_6(A_r)$ at every
$15\le m\le29$, minimum at $m=16$; this compares against $A_r$
itself, so it applies even in rows where a balanced rival beats
$A_r$. On the thirteen rival cores the tangent bound
$F_6\le U_Ht^6$ is compared with $C_6(A_r)/t^6$, whose minimum on
$15\le m\le28$ is $7381125/4096\approx1802.03$ at $m=20$.
Seven cores (labels $2,3,7,8,9,11,15$ in Table 2) have
$U_H\le1766.063555$ and are excluded at every size and every $y$
by the tangent alone. The tangent fails only for core $5$ at
$m=16$–$28$, core $6$ at $16$–$26$, core $16$ at $18$–$23$,
cores $12$ and $17$ at $19$–$22$, and core $4$ at $20,21$;
[small.py](small.py) verifies these sets exactly. For those
pairs, except core $5$ at $21$ and $22$ links, the variance
certificate **F-var** of Section 8 supplies a positive anchor
$y_0$, its exact $\eta_H$, and a rational
$\alpha_H>0$ with $PM_HP-\alpha_HP\succeq0$ on the sum-zero
subspace. Combine this with the exact greedy distance from $ty_0$
to the nearest unbalanced integer vector: minimize over the
thirty branches naming a coordinate equal to $0$ or at least
$3$, where successive unit costs $2k+1-2c_i$ increase, so the
cheapest increments form prefixes. The resulting bound satisfies
$\operatorname{disc}(s_{\min})<C_6(A_m)/(U_Ht^6)$; Lemma 2 then
excludes every unbalanced $y$. At $m=29$ the tangent bound
excludes every rival core from every $y$, since even the
largest ceiling satisfies
$1938\cdot29^6<102400\cdot15^6$. The two remaining pairs,
core $5$ at $21$ and $22$ links, are covered by the closed-ball
input **F-ball** of Section 8: outside balls of $2{,}984$ and
$2{,}882$ integer profiles including balanced ones, the variance bound is strict
against $A$, and inside the balls the largest tree counts are
$13{,}419$ and $17{,}826$, below $A$ at $13{,}623$ and $18{,}095$
(a fortiori below $B$). Balanced vectors at $15\le m\le29$ on
all cores are input **F-bal** of Section 8; the full balanced table
is recomputed by [balanced.py](balanced.py), giving $B$ over
$A$ by $43,66,1,87$ trees at $m=20,21,22,24$ and $A$ elsewhere.
Equality transfer through (R1)–(R3) is identical to the
$m\ge30$ case: (R2) first rules out pruning. Positivity then rules out splitting
and any bridge or pair operation, leaving a balanced subdivision.
This proves Theorem 1, conditional on (R1)–(R3), the census,
and **F-var**, **F-ball**, **F-bal** and **F-branch**.

## 7. A conditional all-probability classification from 30 links

**Theorem 2 (conditional).** Assume (R1)–(R3) and the census of
Section 2, Theorem 1 at $m\ge30$, and inputs **I3**, **I4**,
**I6**, **I7** of Section 8. Let $G$ be connected simple with
$m=n+5\ge30$, and let each edge fail independently with common
probability $0<p<1$. Then the unique maximizer of $R_G(p)$ up to
isomorphism is $A_r$, except in rows $r=6$ and $r=9$, where $A_r$
wins for $p<p_r(b)$, $B_r$ wins for $p>p_r(b)$, and exactly
$A_r$ and $B_r$ tie at $p=p_r(b)$. No claim is made for
$15\le m\le29$, for unequal failure probabilities, or for any
individual coefficient $C_k$ beyond what the proof states.

*Proof.* Reduce $G$ by (R1) to $(H^*,w^*)$ with
$C_k(G)\le F_k(H^*,w^*)$ for all $k$. If length was lost, (R2)
applied to a positive tree monomial strictly increases every
positive-degree coefficient, so a maximizer has total $m$; only
then does (R3) exclude nontrivial reductions at equality.
Divide reliability differences by $(1-p)^m$ and work in odds
$x>0$ with weights $x^k$.

Balanced rivals are inputs **I3**: $C_0=1$, $C_1=m$, and a common
$C_2$ on eligible cores; strictness through degree four against
every nonisomorphic balanced rival is proved in
[near-zero.md](../near-zero.md), and coefficientwise dominance
of $A_r$ in degrees $3$ to $6$ over every balanced placement on
every eligible core, except the $B_r$ tree advantage, is the
released finite checker input. In rows $5$ and $7$ even $B_r$
loses in degrees $3$ to $6$ for $b\ge2$ ([switch identities](identities/odds.py) and [balanced comparison](../verify.py)).
In rows $6$ and $9$, $(R_A-R_B)$ has the sign of
$F_r(x)=D_3+D_4x+D_5x^2-Tx^3$; $F_r(x)/x^3$ is a sum of positive
multiples of $x^{-3},x^{-2},x^{-1}$ minus the positive constant
$T$, strictly decreasing through zero, hence one crossing
[switch calculation](identities/odds.py).

Unbalanced Petersen rivals: the degree-two deficit is at least
$1$, since $F_2=(m^2-\sum y_i^2)/2$ and Lemma 3 gives $\sum y_i^2$ excess at least
$2$. By Lemma 5 the $k$th root is nonincreasing along the ray
from $t\mathbf1$, contracting $y$ to the sphere
$\|z-t\mathbf1\|^2=w$ without decreasing $F_k$, $k=3,4,5$.
For the cubic estimate put $h=y-t\mathbf1$, $V=\|h\|^2$. Subtract the ten distinct vertex stars from the elementary symmetric polynomial $e_3(y)$. Any further cuts can only lower the result. With $L$ the line graph adjacency matrix, $L+2I$ is a Gram matrix of unsigned incidence columns. Thus the stars contribute at least $-tV$ in degree two in $h$. Each cubic star product is bounded in absolute value by the mean of the three absolute cubes. Each edge occurs twice. Using $e_3(h)=\sum h_i^3/3$ gives

$$
F_3\le445t^3-11tV/2+\sum_i |h_i|^3.
$$

At $V=w$ the integer excess forces exactly one entry $b-1$ or $b+2$ and all others $b,b+1$. For the contracted real sphere use $\sum|h_i|^3\le V^{3/2}$. The resulting envelope decreases up to $10t^2$. For $V>10t^2$, omitting the star subtraction gives $F_3\le e_3(y)\le455t^3-13tV/2+14tV/3\le(1310/3)t^3$, since $h_i\le14t$.

For Petersen on the contracted sphere write $F_k(t\mathbf1+h)=\sum_j t^{k-j}S_j(h)$. The linear term vanishes by symmetry. For $k=4,5$ put $p_a=\|P_a h\|^2/w$ for the three line graph mode projections. These weights sum to one and $S_2=-w\sum_a p_a\mu_{k,a}/2$. Flatten the ordered derivative tensor of order $j$ at $\mathbf1$ into a matrix $M$ with one index against the others. Repeated indices give zero. Then $S_j=h^{\mathsf T}M h^{\otimes(j-1)}/j!$. Project the last factors onto the zero-sum subspace. By Cauchy–Schwarz and the resulting Gram eigenvalues divided by $(j!)^2$,

$$
|S_j|\le\sqrt{w^j\sum_a p_a L_{k,j}^{(a)}}.
$$

At degree four use the smallest curvature and largest Gram bounds separately. At degree five apply $\sqrt X\le(X/z+z)/2$ with the same positive $z$ across modes for each order. The upper bound is affine in the weights, so it suffices to check its three vertices. The 75 shifted comparisons in [derivatives.py](derivatives.py) now give strict losses in degrees three to five. Lemma 6 supplies degree six. Hence $A_r$ strictly beats every unbalanced Petersen vector at positive odds.

For other cores at $30\le m\le69$, [odds.py](odds.py) uses the integer floor of the cubic bound, maximizing over both admissible nearest profiles and the regions $w+2\le V\le10t^2$ and $V>10t^2$. The tangent ceilings for degrees four to six use core 5 as the largest, then 6 among the others, then 16 for the remaining cores except 17, which is tested separately where required. For each unresolved comparison some edge lies in $[0,b-1]$ or $[b+2,m]$. Automorphisms reduce the choice to one representative per orbit. On each branch the bound from the tangent is maximized over the indicated interval. After division by $x^2$ the constant lower bound is one from the degree-two deficit. Exact Sturm tests give positivity at all positive odds on all final branches.

For $m\ge70$ average the balanced Petersen masks. With $h$ any balanced deviation and $N_k=F_k(P,\mathbf1)$, permutation averaging gives

$$
M_k=N_k\sum_{j=0}^k\binom{k}{j}e_j(h)t^{k-j}/\binom{15}{j}.
$$

In particular $M_3\ge445t^3-(89/14)vt-1/2$. For $w\le V\le10t^2$, the decreasing envelope and $w^{3/2}<55/4$ give $(M_3-F_3)/t\ge11-6v/7-171/56>23/5$. In the exterior the same ratio is at least $(25/3)t^2-89v/14-1/(2t)>23/5$. The mean losses in degrees four to six computed from the displayed formula and the separate rival anchors give $(M_k-F_k)/t^{k-2}$ greater than $-91,73,825$, respectively, by **I7**. Divide by $x^2$ and put $z=tx$. The resulting lower bound is

$$
1+23z/5-91z^2+73z^3+825z^4>0.
$$

Indeed the constant and quartic terms together exceed $57z^2$, and the linear and cubic terms exceed $36z^2$ by AM–GM. The balanced maximum dominates the mean at each probability. Equality at some $p$ forces total
mass $m$, the winning balanced orbit, and by (R3) the balanced
subdivision itself. ∎

## 8. Finite inputs and assumptions

In the finite checks $A_m$ denotes the choice $A_r$ at total length $m$.

Entry **Table 2** lists the rival-core tangent ceilings
$U_H$, in millionths rounded up. A certificate for a ceiling is
a positive rational anchor $q_H$ on that core with
$F_6(q_H)$ and $g=\nabla F_6(q_H)$ recomputed by survivor sums
over the $5005$ six-subsets, the Euler identity
$\sum q_ig_i=6F_6(q_H)$ checked, and
$U_H=(15\max g)^6/(6^6F_6(q_H)^5)$ rounded up to millionths.
[small.py](small.py) and [large.py](large.py) verify every
comparison from the supplied anchor data by recomputing the gradients.

| core label | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| $\tau_H$ | 1600 | 1445 | 1717 | 1920 | 1881 | 1682 | 1488 |
| $10^6U_H$ | 1736111112 | 1647954175 | 1809474582 | 1937078886 | 1902987678 | 1766063555 | 1647974799 |

| core label | 9 | 11 | 12 | 15 | 16 | 17 |
|---:|---:|---:|---:|---:|---:|---:|
| $\tau_H$ | 1599 | 1573 | 1728 | 1463 | 1815 | 1805 |
| $10^6U_H$ | 1736122771 | 1736121950 | 1828989484 | 1647990020 | 1849546806 | 1828402926 |

* **F-var** (Section 6, sizes 15–28): for each tangent-failing
  pair except core $5$ at $21,22$ links, a positive anchor
  $y_0$ rescaled to sum $15$, the exact $\eta_H$, and a
  rational $\alpha_H>0$ with $PM_HP-\alpha_HP\succeq0$ on the
  sum-zero subspace ($P=I-J/15$) certified by exact rational
  elimination on a $14$-dimensional basis, together with the exact greedy
  nearest-unbalanced distance from $ty_0$; the asserted
  inequality is $\operatorname{disc}(s_{\min})<C_6(A_m)/(U_Ht^6)$
  in exact rational arithmetic. No enumeration over $y$.
* **F-ball** (core $5$, $21$ and $22$ links): the anchor and a
  rational eigenvalue lower bound for $M_H$ on the sum-zero
  subspace, checked by rational elimination; the closed ball
  of all integer profiles $y$ at squared distance at most the
  (rounded-up) threshold, containing $2{,}984$ vectors at $21$
  links and $2{,}882$ at $22$, with largest tree counts
  $13{,}419$ and $17{,}826$ against $C_6(A)=13{,}623,18{,}095$.
* **F-bal** (balanced sizes 15–29, all cores): exact $C_6$ for
  all $14\cdot2^{15}=458{,}752$ balanced placements
  ($458{,}738$ labelled cases in the stated range, the all-long mask at
  $r=15$ being redundant), with a single Petersen orbit winning
  each row: $B$ at $r=5,6,7,9$, else $A$.
* **F-branch** (core $5$ unbalanced, $35$–$37$ links): core $5$
  edge orbits $\{0\},\{1,2,3,4\},\{5,\dots,12\},\{13,14\}$ give
  four representatives; for each size and representative, low
  and high branches on the distinguished coordinate bound
  $g\cdot y\le Mm+(g_i-M)y_i$ at an endpoint, $24$ strict
  bounds in all, minimum margin $2632$ below the witness.
* **I3** (balanced all-probability step): strictness through
  degree four is proved in [near-zero.md](../near-zero.md)
  without enumeration. Coefficientwise dominance is finite:
  for every balanced placement on every simple cubic core
  except the Petersen $B$ masks, the coefficients of
  $C_k(A_r)-C_k(\text{rival})$ in powers of $b-1$ are
  nonnegative ($k=3,\dots,6$), with the four $B$ shift
  decisions of Section 7; the released checker is
  [verify.py](../verify.py).
* **I4** (other-core low degrees): for every unbalanced
  reduced vector on a non-Petersen eligible core, a degree-two
  deficit of at least $1$ against $A_r$ and the cubic ceiling
  from star sums, including the exterior region off the
  sphere, as explicit bounds in $(b,r)$ per core.
* **I6** (Petersen degrees 3–5): with line-graph modes
  $a=2,-1,-2$, Hessian weights $\mu_4=(94,61,54)$ and
  $\mu_5=(302,164,146)$, and projected Gram bounds
  $L_{k,j}^{(a)}$:

  | $(k,j)$ | $a=2$ | $a=-1$ | $a=-2$ |
  |---:|---:|---:|---:|
  | $(4,3)$ | $3973/135$ | $2458/135$ | $731/45$ |
  | $(4,4)$ | $3391/10800$ | $3167/21600$ | $397/3600$ |
  | $(5,3)$ | $10048/15$ | $4627/15$ | $4312/15$ |
  | $(5,4)$ | $7351/300$ | $5273/600$ | $2209/300$ |
  | $(5,5)$ | $17699/84375$ | $25079/337500$ | $5201/84375$ |

  the $75$ shifted polynomials ($15$ at $k=3$, $15$ at $k=4$,
  $45$ at $k=5$) have positive constant term and nonnegative
  higher coefficients after shifting $t$ at $b=2$.
  [derivatives.py](derivatives.py) verifies $N_k$, the constant
  gradients, pair-kind constancy, Euler and grouping identities
  and the projected tensors. It checks all 75 shifts.

* **I7** (other-core interval certificates): $39$ refined and
  $168$ auxiliary positive anchors in degrees $4$ to $6$ with
  a common core labelling; at $30$ to $69$ links, $47$ direct
  certificates and $204$ interval polynomials ($251$ signs in
  all, tested by Sturm sequences) covering every rival core,
  every $r$, and every odds interval, including the finite
  core-$16$ comparison at $33$ to $39$ links. From $70$ links
  the separate rival tangents are compared with the mean over balanced Petersen masks as in Section 7. Changing any anchor requires rechecking its
  ordering and branch bounds.

## 9. Reproduction and limits

Run these commands from this directory with Python 3.9 or later and assertions enabled. Keep the JSON files beside the scripts.

```sh
python3 -B small.py
python3 -B tree15.py
python3 -B balanced.py
python3 -B large.py
python3 -B odds.py
python3 -B derivatives.py
python3 -B ../verify.py
```

The first three programs test the rival-core bounds, Petersen shell and balanced orbits at 15 through 29 links. The large-size checker verifies the SHA-256 digests of the two supplied data files, regenerates the core census and evaluates the spanning-tree certificates from 30 links. It independently checks degree-six balanced dominance on the eligible cores, including the exceptional Petersen masks. The odds checker reconstructs the anchor comparisons and tests the final polynomials. The derivative checker recomputes the projected tensors and the shifted inequalities. The parent directory supplies the balanced comparison across degrees three through six.

The five short scripts in [identities](identities/) separately check auxiliary arithmetic, including the 395 Petersen orbits, switch polynomials and the sphere bound. Run each with the same Python flags. The scripts do not prove the graph reduction, the analytic estimates or the coverage implications linking these finite checks to all graphs. The all-probability statement is conditional on the precise bounds in Section 8. We make no general all-probability claim for 15 through 29 links.

## 10. Prior work and references

[Romero](https://doi.org/10.1002/net.70022) proved that no
connected simple graph with $15b+9$ edges and excess five is
uniformly most reliable, for every $b\ge1$; the residue-$9$
nonexistence here is his result, and no credit is taken for it.
[Romero and Safe](https://doi.org/10.1016/j.dam.2025.10.028)
treat the endpoint strategy at corank five.
[Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256),
Section 5.5, supplied the $A_r$ placements through their marked
configuration database; no credit is taken for identifying them.
[Landgren and Steif](https://arxiv.org/abs/2407.20217), Theorems
6.1(a) and 6.3, give the two- and three-disconnection criteria
in greater generality; see [near-zero.md](../near-zero.md) for
the range made explicit here. The Petersen graph itself has a
separate reliability literature
([Petersen reliability study](https://pmu.uy/pmu17/pmu17-0231.pdf)),
and the fixed-core placements and endpoint inequalities are in
[petersen/README.md](../../../petersen/README.md). The balanced
classification, including the $A/B$ switch polynomials inside
the balanced family, is the
[balanced classification](../README.md); the
present note extends the comparison to all connected simple
graphs from $15$ links for spanning trees, and conditionally
from $30$ links at every failure probability. This literature
check does not establish priority.

Named standard results used: Kirchhoff's matrix-tree theorem
(the determinant evaluations in the scripts), Cauchy–Binet and
Jacobi's complementary-minor identity (Lemma 1), network-matrix
total unimodularity by leaf induction (Lemma 1), Descartes' rule
of signs (the limit cubic in [the switch calculation](identities/odds.py)), and the
Hermite interpolation error formula (Lemma 2). Everything else
called a lemma above is proved in the text; everything called
an input is listed in Section 8.

## Research process and availability

Daniel Dutu ([ORCID 0009-0009-1348-3383](https://orcid.org/0009-0009-1348-3383)), independent researcher, Bucharest, Romania. Correspondence at danieldutu3.14@gmail.com.

Daniel Dutu selected the literature and questions, developed ideas and arguments, checked proofs and interpreted results. This research received no external funding.

Generative AI tools including GPT-6.3 Astra, Muse Ember, DeepSeek Flash and Gemini proposed arguments, drafted proofs and text, wrote verification programs, and assisted in running checks and reviewing results. These internal checks do not constitute external peer review or formal verification. The scripts and certificates accompany this draft.
