# The eighth cutoff for binary single-deletion codes

[Lean 4 proof and replay instructions](lean/README.md) cover the construction and the matching upper bound for every n ≥ 7. The finite checks use Lean’s native compiler.

**Proposed computer-assisted result, unrefereed.** Let $n\ge 7$ and
$m=n+8$. We propose that the largest number of binary words of length
$n$, with sum of occupied one-based positions at most $m$, whose
single-deletion output sets are pairwise disjoint is

$$
A(n,n+8)=q(n+8)-14\qquad(n\ge 7),
$$

where $q(s)$ counts partitions of $s$ into distinct positive parts,
with $q(0)=1$. This is a statement about the maximum size inside this
position-sum restriction only. It claims no classification of maximum
codes, no unrestricted optimum, and no priority. The gap between
budgets $7$ and $8$ below is the whole content: a code larger than the
bound would force a selection with at most $7$ skips, and the finite
protocol in [check.py](check.py) excludes it.

Words are written by their supports: strictly increasing tuples of
positions of ones. $D_L(x)$ denotes the set of supports obtained by
deleting one bit from the length-$L$ word with support $x$.
A code corrects one deletion exactly when the sets $D_n(x)$ for its
words $x$ are pairwise disjoint.

## Prior work and scope

[No](https://doi.org/10.3390/e21121202) provides the insertion
partition used for the construction. [Park](https://doi.org/10.5281/zenodo.24507371)
uses padding by common zeros and a low-weight normalization at the
third cutoff; we prove the padding step here rather than importing a
sign or formula. The underlying single-deletion construction is the
Varshamov–Tenengolts construction, with Levenshtein's
deletion-correction result. The [background note](../README.md)
treats the fourth and fifth cutoffs, [sixth.md](../sixth.md) the sixth,
and [seventh.md](../seventh.md) the seventh, where the same method gives
$q(n+7)-10$. This note extends that argument by one cutoff.
Priority is unchecked.

## The construction

Fix a word $x$ of length $L-1$ and weight $w$. Inserting a zero raises
the position sum by the number of ones to its right. Inserting a one
raises it by $w+1$ plus the number of zeros to its left. Within either
type, equal increments slide the insertion point through a run of
equal bits and give the same word. Hence the $L+1$ distinct children
of $x$ at length $L$ realize the increments $0,1,\ldots,L$ exactly
once each.

Two consequences follow. Distinct children of one output have
distinct sums, so words of the same position sum have disjoint
deletion outputs. Children of one output have sums within an interval
of length $n$, so words whose sums differ by more than $n$ also have
disjoint outputs.

Let $T_m$ be the layer of words of length $n$ and sum exactly $m$.
A partition of $m$ with a part above $n$ has only one such part,
since $2(n+1)>n+8=m$ for $n\ge 7$. Removing it leaves a distinct-part
partition of some sum $s$ with $0\le s\le 7$, and every such remainder
recombines, because the large part $m-s\ge n+1$ exceeds every remainder
part. Since $q(0)+\cdots+q(7)=1+1+1+2+2+3+4+5=19$, we get
$|T_m|=q(m)-19$. The sum-$7$ layer has $q(7)=5$ words, all inside
length $n\ge 7$. The two layers are internally disjoint by the same-sum
rule and mutually disjoint because $m-7=n+1$. Explicitly the code is

$$
\{\varnothing\}\ \cup\ T_m\ \cup\ \{(1,6),(2,5),(3,4),(1,2,4)\},
$$

of size $q(m)-14$. Note $\varnothing$ replaces the singleton $(7)$
of the sum-$7$ layer; this normalization is the one used below. The
lower bound $A(n,n+8)\ge q(m)-14$ holds for every $n\ge 7$, including
$n=7$, where $|T_m|=8$ and the total is $13$.

## Reduction to a seven-skip scan

Suppose, for contradiction, that a code $C$ has $|C|\ge q(m)-13$.

**Normalization.** At most one word of $C$ has weight at most one:
two would share the all-zero output, while every word of weight at
least two has all outputs of weight at least one. If no such word
exists, $\varnothing$ can be added; if a singleton exists, replace
it by $\varnothing$, whose only output was already used uniquely by
the singleton. The result $C'$ has $|C'|\ge |C|$, contains
$\varnothing$, every other word has weight at least two, and all sums
are still at most $m$ at length $n$.

**Padding.** Appending one common zero preserves disjointness. In a
common output of $x0$ and $y0$: if neither final zero was deleted,
cancel it; if both were deleted then $x=y$; if exactly one was
deleted, say from $x0$, then $x$ equals a deletion output of $y$ followed by zero. Removing this final zero from $x$ gives a common deletion output of $x$ and $y$. Apply
this seven times. Sums are unchanged and the length becomes $m-1$.

**Injection.** Extend each padded word uniquely by insertion to
length $m$ and sum $m$; call the extension $f(x)$, a partition of $m$.
The map $f$ is injective: two distinct padded words extending to one
parent by deletions at different sites share the output obtained by
deleting both sites. The zero word uses the label $(m)$. The six
labels $(i,m-i)$, $1\le i\le 6$, are impossible: deleting a one from
such a word leaves a singleton, and deleting any zero leaves a part
at least $n+1$, both ineligible after stripping the padding since
representatives must have weight at least two and largest part at
most $n$.

Hence at most $13-6=7$ labels of the scan below are skipped; $(m)$
is used and the six pairs are already accounted for.

**Scan.** Take the ten prefixes $P$ of distinct parts with sum
$s\le 5$:

$$
\varnothing,(1),(2),(1,2),(3),(1,3),(4),(1,4),(2,3),(5).
$$

A label is $g=(P,r,j)$ with $j=m-r-s$, $r>\max P$ (and $r\ge 7$ for
$P=\varnothing$), and $r<j$. At each label, choose a skip, or choose
one support $w$ obtained by deleting one bit of the length-$m$ word
$g$, with $|w|\ge 2$ and $\max w\le n$, and reserve the full ball
$D_n(w)$ at length $n$. Balls must be pairwise disjoint. The
injection sends $C'$ to such a selection whose skips are exactly the
unused scan labels, so a code with $|C|\ge q(m)-13$ gives a selection
with at most $7$ skips. Labels outside the ten prefixes only increase
the unused count, so excluding them makes the test weaker, never
stronger: emptiness of the scan at budget $7$ implies the upper bound.

## Filter, projection and dominance

**Filter.** After column $r$, forget every reserved output containing
a part outside $[1,5]\cup[r-1,m-r-1]$. This forgets nothing that can
collide later: a later column $r'>r$ starts its variable parts at
$r'$ or at most $m-r'-s$ and two deletions move any part left by at
most $2$, so every later part is at most $5$ or already in the kept
interval. Within-column tests always use full balls before filtering.

**Projection.** At a cut $i\ge 8$ with $m-2i\ge 8$ the three ranges
$[1,5]$, $[i-1,i]$ and $[m-i-7,m-i-1]$ are disjoint, so retained
tuples can be renamed without collision. Keep only these $65$ tuple
names, letting $Q$ range over the ten prefixes above and writing $L_b$ for the value $m-i-b$:

* $Q$ alone, $Q$ nonempty: $9$ names;
* $Q$ followed by $i$: $10$ names;
* $Q$ followed by $L_b$, $p+2\le b\le 7$ where $p=\sum Q$: $28$ names;
* $Q$ followed by $i-1$ and $L_b$, $p+3\le b\le 7$: $18$ names.

A state is a pair $(e,\mu)$ of skip count and $65$-bit mask of kept
names present in the history. Order states by
$(e,\mu)\le(e',\mu')$ when $e\le e'$ and $\mu\subseteq\mu'$.
Any continuation feasible from the harder state $(e',\mu')$ is
feasible from the easier state, with identical choices and skips
evolving in lockstep below the cap $7$, because a ball disjoint from
the larger history is disjoint from the smaller, and union, filtering
and renaming preserve inclusion. Only this inclusion is used: a
literal continuation projects to a tagged continuation, so if no
tagged continuation exists from a dominating state, no literal
continuation exists either. Exactness of the projection is never
needed.

**Certificate shape.** A finite list $\mathcal L$ of $606$ states
certifies all large $m$ if three facts hold, each checked literally
by [check.py](check.py) at representative lengths: every projected
entry mask at cut $8$ is dominated by a member of $\mathcal L$;
every one-column successor of every member, replayed literally at
$(m,i)=(26,9)$, is again dominated by a member; and no member has a
terminal continuation in either parity exit. Transport, proved next,
shows the representatives cover every $m\ge 24$. Induction on cuts
$8,9,\ldots,I$ then carries a dominating member alongside any
hypothetical literal path, and the exit fact contradicts its end.

## Corrected transport

Everything rests on how two deletions act on gaps of zeros. Fix a
label word $g=(P,r,j)$. Deleting a one **merges** its two neighbouring
zero gaps by addition: the merged gap has size $\text{left}+\text{right}$,
because the vacated site is removed and later parts shift down by
one. In particular a merged gap can be empty, and a second deletion
inside it exists only when the sum is positive. Deleting a zero
requires a positive gap and reduces that gap by one. Consequently a
gap of size at least two is interchangeable with any larger gap for
the purpose of which two-deletion categories exist: it is present,
and still present after one deletion inside it. A gap of size $0$ or
$1$ must be tracked exactly. Testing positivity, not assuming a
spare zero, is essential at the boundaries below.

The trailing margin needs the same care. Write $K=r+s$, so
$j=m-K$. If $j$ survives the first deletion with shift $d_1\in\{0,1\}$
then $\max w=m-K-d_1$, so eligibility $\max w\le n=m-8$ holds exactly
when $K+d_1\ge 8$, and the trailing gap at length $n$ is
$n-\max w=K+d_1-8$. At equality the word is legal but there is **no**
trailing zero to delete. Weight excludes exactly the part deletions
from the empty-prefix labels, where $|w|=1$.

**Entry, $m\ge 24$ to $m=24$.** Columns $r\le 8$ contain the same $47$
groups at every $m\ge 24$ ($1,3,6,8,9,10,10$ groups at
$r=2,\ldots,8$): the binding condition $s<m-2r$ already holds at
$r=8,s=5$ when $m=24$. In any entry output, non-large parts are at
most $8$ while a surviving large part is at least $m-15\ge 9$, so the
threshold $8$ separates the ranges, with adjacency $8\mid 9$ at
$m=24$. Translate only the surviving large part by $24-m$; below $8$
nothing changes. The middle-to-large gap $G=m-2r-s-1$ is at least $2$
on all $47$ groups at $m=24$, tight only at $(1,4)@8$, $(2,3)@8$ and
$(5)@8$, and grows with $m$, so it is saturated: two deletions inside
it exist at every $m\ge 24$, and no category appears or disappears.
If the first deletion removes $j$, the remaining maximum is $r\le n$ throughout entry, interior and exit. Eligibility is $K+d_1\ge 8$ as above, $m$-independent; retention after
column $r$ for a large part, with $d$ the total shift of that surviving part, is $K+d\ge r+1$, also $m$-independent. At
cut $8$ the ranges $[1,5]$, $[7,8]$, $[m-15,m-9]$ are disjoint, so the
projected entry frontier is one fixed $65$-bit set $S_8$ for all
$m\ge 24$.

**Interior step, into $i\ge 9$ with $m-2i\ge 8$.** All ten groups
occur. Gaps of $g=(P,i,j)$ are either determined by $P$ alone
(leading and internal gaps for nonempty $P$) or saturated:
fixed-to-middle at least $3$ for nonempty $P$, middle-to-large
$G_i=m-2i-s-1\ge 2$, stage-one trailing $i+s\ge 9$, and leading
$i-1\ge 8$ for $P=\varnothing$. Eligibility never binds:
$n-j=i+s-8\ge 1$, tight at $\varnothing@9$, and stage-two trailing is
positive in every branch. Hence the distinct balls, expressed with
small parts literal, middle offsets from $i$ in $[-2,0]$ and large
offsets from $m-i$ in $[-7,0]$, are the same at every admitted
$(m,i)$ as at the representative $(26,9)$, where $m-2i=8$ is also
tight. The combined ranges $[1,5]$, $[i-2,i]$, $[m-i-7,m-i]$ are
disjoint, with the last two adjacent at equality, so token equality is literal
equality. Filtering after column $i$ drops exactly the tuples
containing $i-2$ or $m-i$; old $(Q,L_b)$ carries to $(Q,L_{b-1})$,
kept exactly when $b-1\ge p+2$, old $(Q,i-1)$ retags outside the $65$
names and is dropped from the mask. A literal-valid column therefore
replays from its projection, and by dominance from any easier
member, ending in a mask contained in the literal projection.

**Exits, both parities.** Let $I=\lfloor(m-8)/2\rfloor\ge 8$ and
$\delta=m-2I\in\{8,9\}$, with $\delta=8$ for even $m$ and $\delta=9$
for odd $m$. Terminal columns are $r=I+u$, $u\ge 1$, and a group
$(P,I+u,J)$ exists exactly when $2u+s<\delta$. Thus $\delta=8$ has
$10,5,2$ groups at $u=1,2,3$ and $\delta=9$ has $10,7,3,1$ groups at
$u=1,2,3,4$; the scan ends at column $\lfloor(m-1)/2\rfloor$ in both
parities. The middle-to-last gap is
$G=\delta-2u-s-1$, an exact function of $(\delta,u,P)$ that may be
$0$: presence of a second deletion in it is tested by $G\ge 1$ (and
$G\ge 2$ after one in-gap deletion), never assumed. All other gaps
are $P$-constants or saturated, and eligibility never binds because
the largest terminal part is $I+\delta-1$ with margin
$n-(I+\delta-1)=I-7\ge 1$, tight at $I=8$ in both parities.

At and after cut $I$, write **both** variable parts by one offset
from $I$. Surviving variable values have offsets in $[-1,\delta-1]$
at entry and in $[u-2,\delta-u]$ inside column $I+u$; retention after
that column keeps offsets in $[u-1,\delta-u-1]$. Subtracting $I-8$
from every variable coordinate embeds any $I$ injectively into the
representative $I=8$ ($m=24$ for $\delta=8$, $m=25$ for $\delta=9$),
even when the two variable origins could produce the same value —
the strict inequality $2u+s<\delta$ is exactly what excludes tied
parts. Filters compare offsets with $u-1$ and $\delta-u-1$, unchanged
by the translation, and stale tuples dropped by an earlier exit
filter have an offset outside every later column's range, so they
can never falsely block a later ball. A literal terminal continuation
therefore gives a terminal continuation from its projection, hence
from any dominating certificate member. The two exit checks are
genuinely different: $\delta=8$ and $\delta=9$ have different group
counts and different middle-to-last gaps, and both are verified.

**Assembly for $m\ge 24$.** Suppose a literal selection with at most
$7$ skips existed. Its entry projection lies in $S_8$, hence is
dominated by some member of $\mathcal L$. Replay its column choices
from that member by dominance; transport identifies the replay with
the literal representative step, so the successor is dominated by a
new member. Iterate to cut $I$ (no interior step is needed when
$I=8$). At $I$, the literal exit choices replay from the dominating
member in the parity of $m$, contradicting exit emptiness. Hence no
selection with at most $7$ skips exists at any $m\ge 24$.

Each threshold is tight: at $m=23$ the entry gap drops to $1$ and the
large range meets the middle range; a step into $i=8$ loses the
trailing margin $i-8\ge 1$; $m-2i=7$ overlaps the step ranges; $I=7$
loses the exit margin $I-7\ge 1$. The lengths below $24$ are therefore
checked directly, with no transport.

## Finite proof protocol

[check.py](check.py) is a single self-contained verifier (Python
$3.9$ or newer, standard library only) performing two literal parts.
It reads [invariant.json](invariant.json) from its own directory by
relative path, checks its SHA-256 digest, writes nothing, and uses no machine-specific limits.
Run it from the repository root with assertions enabled:

~~~sh
python3 -B extensions/deletion/eighth/check.py
~~~

**Part 1: sums $15$ through $23$.** For each $m$ with $n=m-8$, options
are generated by two independent routes that must agree exactly:
forward insertion of all weight-$2$, $3$ and $4$ words to their unique
sum-$m$ extension, and direct one-deletion of each label word filtered
by $|w|\ge 2$ and $\max w\le n$. The construction
$\{\varnothing\}\cup T_m\cup\{(1,6),(2,5),(3,4),(1,2,4)\}$ is verified
to have size $q(m)-14$ with pairwise disjoint literal balls, and its
normalization gives an explicit selection with exactly $8$ skips on
the ten-prefix labels. An exact search — branching on the label with
fewest compatible options, propagating forced skips, discarding
within-label options whose ball is a proper superset of another's,
and memoizing failures only at smaller or equal remaining budget —
then proves no selection with at most $7$ skips exists:

| $m$ | $n$ | $q(m)$ | labels | raw options | verdict |
|---:|---:|---:|---:|---:|---|
| 15 | 7 | 27 | 19 | 66 | rejected, minimum $8$ |
| 16 | 8 | 32 | 24 | 95 | rejected, minimum $8$ |
| 17 | 9 | 38 | 28 | 123 | rejected, minimum $8$ |
| 18 | 10 | 46 | 34 | 157 | rejected, minimum $8$ |
| 19 | 11 | 54 | 38 | 187 | rejected, minimum $8$ |
| 20 | 12 | 64 | 44 | 223 | rejected, minimum $8$ |
| 21 | 13 | 76 | 48 | 253 | rejected, minimum $8$ |
| 22 | 14 | 89 | 54 | 289 | rejected, minimum $8$ |
| 23 | 15 | 104 | 58 | 319 | rejected, minimum $8$ |

**Part 2: the $606$-state invariant for $m\ge 24$.**
[invariant.json](invariant.json) lists the $65$ output names of the
projection and $606$ states $(e,\mu)$; the verifier trusts none of
it: it first checks the output
list equals the specification name by name, then checks every state
is a distinct pair with $0\le e\le 7$ and $\mu<2^{65}$. It then
recomputes, with literal bitstring deletions and no tagged formulas:

1. the entry scan at $m=24$, columns $2$ through $8$ ($47$ groups),
   projected to cut $8$ with minimum skips per mask: $5{,}756$
   distinct masks, every one dominated by a listed state;
2. the interior column at $(m,i)=(26,9)$ from every listed state:
   $5{,}390$ successors counting multiplicity across sources, every
   one dominated by a listed state, where domination tests full
   within-column balls before filtering;
3. both exits from cut $8$, namely $(m,\delta)=(24,8)$ with columns
   $10,5,2$ and $(m,\delta)=(25,9)$ with columns $10,7,3,1$, replayed
   with full unfiltered balls within each column from every listed
   state: $0$ survivors in each parity.

Passing Part 1 and Part 2, together with the hand proof above, gives
$A(n,n+8)=q(n+8)-14$ for all $n\ge 7$. The argument would be refuted
by a literal selection with at most $7$ skips at any $m\ge 15$, an
entry mask or successor left undominated, or an exit survivor from a
listed state. These checks are neither a proof-assistant
formalization nor external peer review.

## Research process and availability

Daniel Dutu ([ORCID 0009-0009-1348-3383](https://orcid.org/0009-0009-1348-3383)), independent researcher, Bucharest, Romania. Correspondence at danieldutu3.14@gmail.com.

Daniel Dutu selected the literature and questions, developed ideas and arguments, checked proofs and interpreted results. This research received no external funding.

Generative AI tools including GPT-6.3 Astra, Muse Ember, DeepSeek Flash and Gemini proposed arguments, drafted proofs and text, wrote verification programs, and assisted in running checks and reviewing results. These internal checks do not constitute external peer review or formal verification. The scripts and certificates accompany this draft.
