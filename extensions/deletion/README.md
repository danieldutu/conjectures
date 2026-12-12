# Equality at the fourth cutoff and the size at the fifth

**Proposed computer-assisted results, unrefereed.** Write $A(n,m)$ for
the largest binary single-deletion-correcting code of length $n$ whose
words have position sum at most $m$. Let $q(m)$ count partitions of $m$
into distinct positive parts. Positions are labelled from the left,
starting at 1. We denote words by their supports, use $[h]=\{1,\ldots,h\}$
and write $T_m$ for the layer of words of sum exactly $m$ at length $n$.

* **Fourth cutoff.** For $n\ge5$ all maximum codes are obtained from
  $T_{n+4}\cup\{\varnothing,(1,2)\}$ by two optional changes. One can
  replace $\varnothing$ by $(3)$. If $n+3=h(h+1)/2$, one can also replace
  $[h-1]\cup\{h+1\}$ by $[h]$. Thus there are four codes at those
  triangular offsets and two otherwise. Their size is $q(n+4)-3$.
  At $n=4$ the size is 3 and there are 16 codes.
* **Fifth cutoff.** For every $n\ge4$,
  $$A(n,n+5)=q(n+5)-5.$$
  One maximum code is $T_{n+5}\cup\{\varnothing,(1,2)\}$.
  Classifying all maximum codes here remains open in this note.

The fourth-cutoff size also has a [short written argument](../../notes/cutoff-proof.md).
The calculation below works independently of that upper bound. It answers
the [follow-up about missing groups](../../RESEARCH.md) and uses the
same four families of groups for both cutoffs.

## Prior work and scope

[Albert No, Theorem 2 and Lemmas 5–6](https://doi.org/10.3390/e21121202)
provides the first-cutoff bound and the insertion partition.
[Jongseo Park, Theorem 1 at the third cutoff](https://doi.org/10.5281/zenodo.24507371)
uses padding and a low-weight obstruction. We follow that approach.
The triangular switch, the second injection and the minimum-last-coordinate
argument are from [Park's first-cutoff classification, Lemma 2 and §3](https://doi.org/10.5281/zenodo.24506684).
That paper also discusses earlier examples by Sloane and by Wu, Wang and Zuo.
Here the finite lemma has to force the correct low-weight representatives
before the two injections can be compared on the remaining words.

Both Park references are version 1.0.0 preprints. A search of Zenodo and
web results for position-sum cutoffs and deletion codes found no matching
fourth-cutoff classification or fifth-cutoff formula in the sources checked.
Priority is uncertain. These are restricted codes. No claim follows here
about unrestricted VT optimality.

## The construction and the groups

Set $m=n+t$ for $t=4,5$. For a word of length $L$ and weight $w$,
inserting a zero raises the position sum by the number of ones on its
right. Inserting a one raises it by $w+1$ plus the number of zeros on its
left. Equal increments within either type move the insertion only through
a run of equal bits. Thus the distinct extensions realize the increments
$0,\ldots,L+1$ exactly once.

Consequently $T_m$ is a code, and its deletion outputs all have sum at
least $t$. The extra words $\varnothing,(1,2)$ have disjoint output
sets with sums $\{0\},\{1,3\}$. A partition of $m$ with a part above $n$
contains just one such part. Its remainder has sum $0$ through $t-1$,
and conversely every such remainder works since $t-1\le n$. Taking
$q(0)=1$ gives $5$ excluded partitions for $t=4$ and $7$ for $t=5$.
This proves both lower bounds.

In a maximum code exactly one word has weight at most one. Two would
share the all-zero output, and in their absence zero could be added.
Replace a singleton by zero to **normalize** the code. Every remaining
word has weight at least two, so this preserves disjointness and size.

Append $t-1$ zeros to reach length $m-1$. Padding preserves disjointness.
Indeed, when a common output of $x0,y0$ uses neither final zero as its
deleted bit, cancel the last zero. If just the appended zero of $x0$
was deleted, then $x=u0$ for an output $u$ of $y$, and $x$ also gives
$u$. If both were deleted, $x=y$. Iterate this argument.

For each padded word its unique length-$m$ extension of sum $m$ defines
a group $f(x)$, labelled by a partition of $m$. At most one word of a code
can use a group, since any two distinct deletions of one extension share
the output obtained by deleting both positions. Zero uses $(m)$.
The groups $(i,m-i)$ for $1\le i\le t-2$ can only give singletons
after stripping padding, since the large part is at least $n+2$.
Thus **two** groups are already missing at the fourth cutoff and
**three** at the fifth.

## The low-weight lemma

Consider precisely the increasing tuples
$$
 (P,i,m-\textstyle\sum P-i),
 \qquad P\in\{\varnothing,(1),(2),(1,2)\},
$$
where $P$ denotes an initial sequence of parts. Omit the compulsory
missing groups above. In each remaining group one may choose a deletion
of its length-$m$ word, provided its support lies in $[n]$ and its
weight is at least two. Require disjoint deletion outputs at length $n$
for all chosen representatives.

**Lemma for $m\ge9$.** Suppose at most one of these groups is skipped.

* At $t=5$ there is no such choice.
* At $t=4$ the skipped group is $(3,m-3)$. All other pair groups use
  their own labels as words. The group $(1,2,m-3)$ uses $(1,2)$, and
  $(1,3,m-4)$ and $(2,3,m-5)$ each use their own labels.

The [finite calculation and induction](finite-lemma.md) prove this
lemma by processing groups in order of their penultimate part.
The omission allowance applies to the whole selected set.

At $t=5$, a code of size at least $q(m)-4$ could miss at most one
additional group. The lemma rules this out, proving the fifth-cutoff
formula. At $t=4$ the lower bound ensures that a normalized maximum
misses at most one additional group. The lemma identifies it, proving
the fourth-cutoff size and locating all three missing groups.
In particular **every other group is occupied**, including those outside
the calculation.

## Why this fixes the entire code at the fourth cutoff

Assume $n\ge5$ and $m=n+4$. The top pairs $(i,m-i)$ for
$4\le i\le\lfloor(m-1)/2\rfloor$ give all singleton output positions
$4,\ldots,n-1$ by taking $i$ and $m-i-1$. The pair $(1,2)$ gives
singleton 1. Another pair $(a,b)$ would need $a,b-1\in\{2,3\}$.
The only options $(2,3),(2,4),(3,4)$ produce respectively $(1,2)$,
$(1,3),(2,3)$ by deleting the leading zero. These outputs are already
used by $(1,2),(1,3,n),(2,3,n-1)$ respectively. This proves that the
pair words have been completely determined.

Remove zero and all those pairs. On the remaining words, $f$ is a
bijection onto the set $V$ of partitions of $m$ into at least three
parts all at most $n$. Indeed the unique triple label with an oversized
part was $(1,2,n+1)$, used by the removed pair $(1,2)$.

Use Park's second map $b$. For $x=(p_1,\ldots,p_k)$ with $k\ge3$,
replace $p_k$ by $m-\sum_{i<k}p_i$. This new last part is at least
$p_k$ and at most $n$. The only way the prefix could sum to less than
4 is the prefix $(1,2)$, which would give a shared output with the
removed pair. Hence $b(x)\in V$. A shared image would give a shared
output on deleting the last one, so $b$ is also a bijection onto $V$.

The weight of $f(x)$ is at least that of $b(x)$, which is the weight
of $x$. Equality of the sums of weights over the two bijections forces
pointwise equality. Thus $f$ inserts a zero. If $d=m-\sum x$, this
shifts the last $d$ parts of $x$ right by one. For the sum of all
parts except the last, $f(x)$ exceeds $b(x)$ by $\max(0,d-1)$.
Sum again over the two bijections. We get $d\le1$ and $f(x)=b(x)$.
Each label in $V$ is therefore unchanged or moves its last one left
by one into a vacant position. In particular a label ending in two
consecutive parts cannot move.

Fix a weight $k$ at which a move occurs and choose a moved label
with smallest last part. Its representative $x$ has sum $m-1$.
If there is any gap in $x$, increase by one the part immediately
before that gap. The resulting label in $V$ conflicts with $x$ by
deleting the changed one from each, so it too must move. Its last
part is smaller than that of the chosen label, a contradiction.
Thus $x$ is consecutive. If it starts after 1, the label
$\{1\}\cup x$ belongs to $V$ and cannot move. Deleting the first
bit from it and from $x$ gives a collision. Hence $x=[k]$ and
$n+3=k(k+1)/2$. This is the least possible sum at that weight,
attained only by $[k]$, and no other weight has the same triangular
sum. At most one move occurs.

Conversely, for such $k\ge4$ the two outputs $[k-1],[k]$ of $[k]$
are both outputs of $[k-1]\cup\{k+1\}$. The move is safe. For instance
at $n=7$ it changes $(1,2,3,5)$ to $(1,2,3,4)$ inside the same group.
The missing group stays $(3,8)$.

Finally a singleton $(a)$ gives singleton outputs in
$\{a-1,a\}\cap[1,n-1]$ in addition to the zero output. Only pairs
can block these positions after zero is removed. Their occupied set
is $\{1\}\cup[4,n-1]$, so precisely $(3)$ can replace zero.
This also explains why the two optional changes are independent.

At $n=4$ the fourth-cutoff lemma does not apply. The direct subset
check in [crosscheck.py](crosscheck.py) lists the nine normalized
maxima and counts all sixteen. The same singleton test applied to each
normalized code recovers the other seven.

## A follow-up at the fifth cutoff

For general $1\le t<n$, an individual word of sum below $m=n+t$
can be added to the full layer $T_m$ exactly when its sum is below
$t$. Indeed, an output of sum at least $t$ has a unique sum-$m$
parent by the insertion property. A word ending in zero can delete
that zero with no loss of sum. A word ending in one can delete its
first bit, leaving a one at $n-1\ge t$. The converse follows because
deletion never increases the sum.

At $t=5$ and $n\ge6$ the only possible supplements are therefore
zero, the first four singletons and the pairs $(1,2),(1,3)$.
The pairs clash and at most one word of weight below two is possible.
The five ways to add two words are

| Pair | Choice for the other word |
|---|---|
| $(1,2)$ | $\varnothing$, $(3)$ or $(4)$ |
| $(1,3)$ | $\varnothing$ or $(4)$ |

These are exactly the maxima retaining the entire layer.
**Conjecture for $n\ge7$.** These five codes exhaust the maxima except
when $n+4=h(h+1)/2$, when the same triangular switch doubles their
number. The switch is always valid in this range by output containment.
Only the exhaustiveness at the fifth cutoff is conjectural.

[small.py](small.py) exhausts the compatibility graph on admissible
binary strings with no normalization or extension groups. Edges join
words whose longest common subsequence has length at most $n-2$.
A greedy colouring bounds the size of a clique on each candidate prefix.
The search keeps branches that can tie the best size. It checks every
returned family by literal deletion, and compares the sets of families
with both predictions in their indicated ranges. Here are the counts
of labelled maximum codes, including those without zero.

| $n$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Fourth cutoff | 16 | 2 | 2 | 4 | 2 | 2 | 2 | 2 | 4 |
| Fifth cutoff | 22 | 27 | 15 | 5 | 5 | 5 | 5 | 10 | 5 |

This table is a bounded check. In particular the 15 codes at $n=6$
explain why the fifth-cutoff conjecture starts at 7.

## Replay and review

Run from the repository root with Python 3.9 or newer, standard library only.

~~~sh
python3 -B extensions/deletion/columns.py
python3 -B extensions/deletion/crosscheck.py
python3 -B extensions/deletion/small.py
~~~

The first program supplies the finite equalities in the lemma. The
second checks the terminal flags and the two fixed-set computations at
$m=26$ by exhaustive backtracking with literal strings. Both rely on the
same mathematical reduction. The third is the separate finite enumeration
above. The unbounded conclusion
requires the induction in [finite-lemma.md](finite-lemma.md).
These checks are neither a proof-assistant formalization nor external
peer review. GPT-6.3 Astra and Muse Ember 1.1 assisted with exploration,
proof analysis and implementation. See the [research plan](../../plans/deletion.md).
