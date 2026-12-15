# The sharp deadline cap for seven pinwheel tasks

**Abstract.** A pinwheel schedule assigns one task to each time slot so that every task occurs in every window of a prescribed length. For seven tasks with arbitrary positive integer deadlines we propose a sharp uniform clipping theorem. Replacing every deadline greater than 81 by 81 preserves feasibility, even if several deadlines change at once. The result is sharp in a stronger sense. For each integer cap between 72 and 80, all feasible instances that lose feasibility belong to a single family up to permutation. Their first six deadlines are 3, 5, 7, 7, 17 and 53, and the seventh is at least 81. A cyclic schedule of length 162 witnesses feasibility at the boundary. A separate computation with vectors of elapsed times rules out a seventh deadline of 80. For the upper bound we partition the sorted six-dimensional domain using explicit schedules and finite certificates bounding the number of spare slots. The certificates can be checked without repeating the search that produced them.

**Keywords.** Pinwheel scheduling, periodic schedules, finite certificates, deadline bounds, antichains.

Unrefereed computer-assisted proof. The data in [direct81.json](direct81.json), [extra78.json](extra78.json) and [words72.json](words72.json) are checked by [check.py](check.py). A separate [implementation](lower.py) verifies the rejection at 80.

The [Lean 4 formalization](lean/README.md) proves the sharp cap and the full exception family for arbitrary job labels. Its finite checks use Lean’s `native_decide` and trust the compiler. See [the theorem statements](lean/Theorem.lean) and [reproduction instructions](lean/README.md#reproduce).

The question comes from the pinwheel scheduling problem studied by
[Gąsieniec, Smith and Wild](https://arxiv.org/pdf/2111.01784#page=3).
The sharp six-task example credited to
[MathIsEvenEasier](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample)
is prior work. It is background here: the argument below needs no
smaller-cap theorem as an input. Two earlier notes in this series are
also background, namely the [sharp six-task cap 36](../cap36/README.md)
and the [seven-task result for the prefix $(3,4,5)$](../seven.md).

## Statement

Each slot serves exactly one task. A task with deadline $d$ must occur
in every block of $d$ consecutive slots. Idle slots, if allowed, can
always be filled arbitrarily without harming any deadline, so we may
assume every slot carries a task label. Deadlines are positive
integers. Write them in nondecreasing order
$d_1\le\cdots\le d_7$ and define clipping at $K$ by
$\operatorname{clip}_K(d)_i=\min(d_i,K)$.
Enlarging a deadline preserves every schedule, so a schedule for
smaller deadlines also serves larger ones. The converse is the
question: when does the tighter clipped instance remain feasible
whenever the original is?

**Theorem.** Let $p_0=(3,5,7,7,17,53)$.

1. **Cap 81 works.** If a seven-task instance is feasible, so is its
   clip at $81$. The cap $81$ is the least uniform cap with this
   property.
2. **Unique exception at every cap from 72 to 80.** For each integer
   $K$ with $72\le K\le 80$, a feasible instance fails to remain
   feasible after clipping at $K$ if and only if, up to permutation,
   it is $(p_0,g)$ for some integer $g\ge 81$.

Part 2 includes caps below $81$: the same single family is the only
obstruction throughout the range. Clipping can change an instance
only when its largest deadline exceeds $K$, and then the clipped
instance still has largest deadline $K$.

The proof has three finite ingredients. Positive cyclic words cover
$432{,}357{,}967$ of the $470{,}155{,}077$ possible clipped
six-prefixes at cap $81$. Layered spare certificates exclude the
remaining $37{,}797{,}110$. A separate frontier computation rejects
the prefix $p_0$ at last deadline $80$, while a 162-slot word attains
$81$. Literal words with maximum gap at most $72$ then transfer the
classification to every cap from $72$ to $80$.

## Words, gaps, and ages

Label the tasks $A$ through $G$ in deadline order. In a cyclic word,
the *gap* of a letter is the maximum difference in service times of two
consecutive occurrences, counting cyclically; equivalently it is one
plus the longest run of slots missing that letter. Sort the seven
gaps increasingly as $s_1\le\cdots\le s_7$.

**Lemma 1 (sorted gaps).** A cyclic word can be labelled to meet
sorted deadlines $d_1\le\cdots\le d_7$ if and only if
$s_i\le d_i$ for every $i$.

Indeed, a letter with gap $g$ lies in every block of $g$ consecutive
slots and is absent from some block of $g-1$ slots, so it can only
serve a deadline at least $g$. Labelling letters in increasing gap
order against increasing deadlines therefore works whenever any
labelling works. For necessity, if $s_i>d_i$ for some $i$, then at
least $8-i$ letters have gap at least $s_i>d_i$, while at most $7-i$
deadlines are at least $s_i$, because $d_i<s_i$ and deadlines are
sorted. Some such letter would miss its deadline.

A schedule need not be periodic for the negative arguments below.
They rule out arbitrary schedules directly. The *age* of a task is
the number of slots since it last ran, with age $0$ just after a
service. One slot increments every age by $1$ and resets the served
task to $0$. A move is legal when every new age is strictly below
its deadline. Leaving all ages at $0$ before the first slot enforces
the first window for every task, which is the correct initial
condition for schedules that must meet deadlines from the start.

## Reduction at cap 81

Sort the deadlines. If $d_7\le 81$, clipping at $81$ changes nothing.
Otherwise write $p_i=\min(d_i,81)$ for $i\le 6$. The clipped instance
is exactly $(p,81)$, where $p$ is a nondecreasing six-tuple with
entries in $\{1,\dots,81\}$. There are
$\binom{81+6-1}{6}=\binom{86}{6}=470{,}155{,}077$ such prefixes,
counted with repetition. It suffices to classify every prefix $p$:
either a word certifies $(p,81)$, or no feasible original can clip
to $p$. The first six deadlines of an original with $p_i<81$ satisfy
$d_i=p_i$; a larger original deadline can only hide inside the
clipped value $81$.

**Positive certificates.** Each word in the certificate has all
seven letters and maximum gap at most $81$. By Lemma 1 it certifies
every clipped instance $(p,81)$ whose coordinates dominate its first
six sorted gaps. Such a word also serves any original dominating
$(p,81)$, in particular any original with clip prefix $p$ and last
deadline at least $81$, however many of its deadlines exceed $81$.

**Negative certificates and the spare bound.** A negative
certificate starts from $k\le 6$ sorted deadlines
$q_1\le\cdots\le q_k$, each strictly below $81$. Keep only those
$k$ clocks. Services of every other task are *spares*: they
increment all $k$ ages and reset nothing. The certificate is a list
of layers $L_0,\dots,L_m$ of age vectors, with ages sorted inside
each block of equal deadlines. Layer $L_0$ contains the zero vector.
For every listed state, each legal service successor has a componentwise younger or equal representative in its own layer, each legal spare successor has such a representative in the next layer, and no
legal spare successor exists from the last layer. The checker
verifies these properties directly for all $379$ certificates, with
$184{,}843$ states in $2{,}566$ layers.

**Lemma 2 (spare bound).** Any schedule of the $k$ retained tasks
with deadlines $q$ contains at most $m$ spares. The same bound
applies to any smaller deadlines, since ages legal for the smaller
deadlines are legal for $q$.

Starting from zero ages, match each real clock to a representative
clock of the same deadline, equally ranked inside each
equal-deadline block. Inductively some listed state in layer
$\ell$, where $\ell$ is the number of spares so far, is componentwise
at most the real sorted ages. A real service is simulated by serving
the matched representative clock: increment and reset preserve the
inequalities, and re-sorting inside blocks preserves them by
monotonicity of order statistics, so legality is preserved. A real
spare increments all clocks and moves to a younger or equal representative in layer
$\ell+1$. The last layer admits no legal spare, and neither does any
real state with componentwise greater or equal ages. Hence at most $m$ spares can occur.

Apply Lemma 2 with spares equal to services of the dropped tasks.
Pad $q$ on the right with $81$s to length six, *after* dropping the
clocks; padding is used only to compare prefixes. If $p$ is
componentwise at most the padded vector, then for each retained
index $i\le k$ we have $p_i\le q_i<81$, so $d_i=p_i\le q_i$. A
feasible original would give a schedule of the retained tasks with
infinitely many spares, because the dropped task with largest
deadline still has a finite deadline and recurs forever. Lemma 2
forbids this. Several original deadlines may exceed $81$; all but
the retained $k$ are dropped together, and one finite dropped
deadline already forces infinitely many spares.

## Coverage of all prefixes

The checker scans prefixes by branching on the next entry. At a node
with $k$ entries chosen and last entry $a$, it keeps bitsets of the
words fitting the chosen coordinates and of the negatives dominating
them. A subtree has $\binom{81-a+6-k}{6-k}$ completions, the number
of multisets of the remaining length over $\{a,\dots,81\}$. If some
fitting word has sixth sorted gap at most $a$, it fits every
completion by sortedness, and the whole subtree is positive. If no
word fits and a surviving negative has value $81$ at position $k+1$
(or $k=6$ with any surviving negative), every completion is at most
the padded negative, every completion is impossible, and the whole
subtree is negative. Otherwise the scan branches on the next entry
from $a$ through $81$. No padded negative dominates a word’s first six sorted gaps, so positive and negative boxes are disjoint. The
verified counts are $432{,}357{,}967$ positive, $37{,}797{,}110$
negative, and $0$ missing, exhausting the domain.

Now take any feasible original with $d_7\ge81$ and clip prefix $p$.
The prefix cannot lie in a negative box, by Lemma 2. It therefore
lies in a positive box, and its word serves $(p,81)$, which is the
clip at $81$. This proves sufficiency of cap $81$, simultaneously
for all coordinates above the cap. Necessity and the finer
classification occupy the next two sections.

## Sharpness: one word, one rejection

The cyclic word (concatenate the three lines)

```text
CABDACBAEDABCADBACEABDACBAFDABCADBAECABDACBADEABCADBAC
FABDACBAEDABCADBACEABDACBAGDABCADBAECABDACBADEABCADBAF
CABDACBAEDABCADBACEABDACBADFABCADBAECABDACBADEABCADBAG
```

has length $162$ and sorted cyclic gaps
$(3,5,7,7,17,53,81)$. By Lemma 1 it serves $(p_0,81)$, hence every
$(p_0,g)$ with $g\ge 81$. Equivalently, with letters assigned deadlines
$(3,5,7,7,17,53,81)$ in order, every window of each deadline length
contains its letter, and some window of one fewer slot misses it,
for all seven letters.

**Proposition (rejection at 80).** No schedule meets
$(3,5,7,7,17,53,80)$.

Suppose a schedule exists. Start just after a service of the seventh
task, late enough that every task has appeared. The seventh age is
$0$ and the other six ages are at least $1$. Relax the other six
ages to $1$. A younger start preserves every continuation: applying
the same services keeps each relaxed age at most the corresponding
real age, by induction, since incrementing and resetting to $0$ are
monotone. It therefore suffices to show that the relaxed start has
no infinite legal continuation.

Track reachable states step by step, grouped by the first five ages
$(A,B,C,D,E)$ with deadlines $(3,5,7,7,17)$. In each group keep the
Pareto-minimal pairs of the last two ages $(F,G)$, with deadlines
$53$ and $80$. Sorting pairs by the $F$ age and retaining strict
record lows of the $G$ age gives exactly this minimal antichain.
The relaxed start is the single state with key $(1,1,1,1,1)$ and
pair $(1,0)$. After one step the frontier is:

| first five ages | retained $(F,G)$ pairs |
|---|---|
| Each permutation of $(0,2,2,2,2)$ | $(2,1)$ in each group |
| $(2,2,2,2,2)$ | $(0,1)$, $(2,0)$ |

The last row has the two one-step choices that serve $F$ or $G$.

The update is exact. Serving one of the first five increments both
last ages of every retained pair. Serving $F$ resets the $F$ age to
$0$, so only the smallest old $G$ age in the group can matter;
serving $G$ symmetrically only needs the smallest old $F$ age. An
idle slot needs no branch: replacing it by a service of $F$ leaves
every other age unchanged and makes the $F$ age younger, so any
continuation after an idle slot is also legal after serving $F$.
Pruning within a group discards only pairs dominated by a retained
pair with the same first five ages.

The invariant is that after each step, for every state reachable from the relaxed start there is a retained state componentwise at most that state. Its ages are younger or equal in all seven coordinates,
possibly under a different first-five key. It holds
at the start. Given a real successor by one service, serve the same
task from a retained younger state. The successor is generated
before pruning, with the extremal choices above only improving the
last two ages, and pruning replaces it by a retained state no older
in any coordinate. Legality is preserved throughout because younger
ages stay below the same deadlines. Consequently an infinite real
schedule would force a nonempty retained frontier at every step.

Both computations reach an empty frontier after $255$ steps. Emptiness contradicts the invariant,
so no schedule meets $(p_0,80)$. By monotonicity no cap below $81$
can work for all instances: the feasible instance $(p_0,81)$ clips
at any $K\le 80$ to an instance componentwise at most $(p_0,80)$,
which is infeasible. Together with sufficiency, $81$ is the least
uniform cap.

## Worked example: the exceptional prefix and its neighbour

The sharp word above is the whole story at $p_0$: feasible with last
deadline $81$, infeasible with $80$, and therefore infeasible after
clipping at every $K\le 80$. Its immediate neighbour with sixth
deadline $54$ behaves oppositely. The 54-slot word

```text
CABDACBAEDABCADBACEABDACBAFDABCADBAECABDACBADEABCADBAG
```

has sorted gaps $(3,5,7,7,17,54,54)$. Raising the sixth deadline
from $53$ to $54$ drops the required seventh gap from $81$ to $54$,
so this neighbour is feasible after clipping at every $K\ge 54$,
including all $K$ from $72$ to $80$. The transfer proof below shows
that this pattern is general: every feasible prefix except $p_0$
itself has such a witness with maximum gap at most $72$.

## Transfer to caps 72 through 80

Fix $K$ with $72\le K\le 80$. Words with maximum gap at most $72$
also have maximum gap at most $K$, so one literal check at $72$
serves the whole range; the checker nevertheless tests every $K$
directly. The certificate pools $497$ words: the $407$ base words,
$14$ further words, $39$ more words, and $37$ words added expressly
for cap $72$. Exactly $410$ pooled words have maximum gap at most
$72$, rising to $483$ at cap $80$.

Call the first six sorted gaps of a base word a *generator*. There
are $407$ generators with multiplicity. The finite transfer claim,
verified from literal gaps, is:

> Among the generators together with the six sorted unit increments
> of $p_0$, every prefix except $p_0$ itself dominates the first six
> sorted gaps of some pooled word with maximum gap at most $72$.
> Equivalently, the set of such prefixes dominating no retained
> six-gap vector at any $K$ from $72$ to $80$ is exactly $\{p_0\}$.

The six increments sort to five distinct vectors, since $p_0$ has a
repeated entry $7$: $(4,5,7,7,17,53)$, $(3,6,7,7,17,53)$,
$(3,5,7,8,17,53)$, $(3,5,7,7,18,53)$, and $(3,5,7,7,17,54)$. The
last is the worked neighbour above.

Now let $d$ be feasible with $d_7>K$, so clipping at $K$ changes
$d$. Let $p_i=\min(d_i,81)$ for $i\le 6$ and $q$ be a generator with
$q\le p$, supplied by the positive coverage at cap $81$. To apply that coverage when $d_7<81$, first enlarge the last deadline to $81$. This preserves feasibility and leaves $p$ unchanged. If
$q\ne p_0$, choose a pooled word $u$ with maximum gap at most
$72\le K$ and first six gaps at most $q$. Sortedness gives
$u_i\le u_7\le K$ for $i\le 6$, and $u_i\le q_i\le p_i\le d_i$, so
$u$ meets $\operatorname{clip}_K(d)$ in every coordinate. Clipping
at $K$ therefore preserves feasibility. This covers every case in
which some early deadline exceeds $K$, and the case
$K<d_7<81$ as well, because the same word $u$ already serves $d$
itself. The case $q\ne p_0$ cannot arise when $p=p_0$: then $u$ would serve
$(p_0,K)$, contradicting the rejection.

It remains to consider $q=p_0\le p$. If $p\ne p_0$, let $i$ be the
first index with $p_i>p_{0,i}$. Incrementing coordinate $i$ of $p_0$
gives a vector componentwise at most $p$ before sorting, since
$p_{0,i}+1\le p_i$ and every other coordinate is unchanged and at
most $p$; sorting both sides preserves the inequality by order
statistics, so the sorted increment is at most $p$. That increment is covered at cap $72$ by the
finite claim, and the argument above applies. Hence $p=p_0$. Every
entry of $p_0$ is below $81$, so $p_i=\min(d_i,81)=p_{0,i}$ forces
$d_i=p_{0,i}$ for $i\le 6$. If $d_7\le 80$ then $d$ is componentwise
at most $(p_0,80)$ in its first six coordinates and equals it or is
tighter in the last, contradicting the rejection. Thus $d_7\ge 81$,
which is the exceptional family. Its clip at $K$ is $(p_0,K)$,
infeasible by the rejection and monotonicity. Conversely every
$(p_0,g)$ with $g\ge 81$ is feasible by the sharp word and fails
under every clip $K\le 80$. This proves part 2 of the theorem.
Instances with $d_7\le K$ are unchanged by clipping and need no
argument.

**Remark on $71$.** The range stops at $72$ in this note. The
earlier $(3,4,5)$ note cited above records a different feasible
instance whose clip fails at $71$, so uniqueness cannot extend to
$71$. That dependency is prior work and is not rechecked here; the
theorem above asserts nothing about caps below $72$.

## Verification

From this folder, with Python $3.9$ or later and assertions enabled:

```text
python3 -B check.py
python3 -B lower.py
```

Both scripts use the Python standard library and require assertions. The main checker authenticates the three JSON inputs by SHA-256, computes cyclic gaps, checks all negative layers, counts all prefixes, tests the generator and increment sets together at every cap from 72 to 80, and rejects the seventh deadline 80. The second program reads no certificate and implements the lower-bound search independently.

## Credits and scope

The kernel question and state-graph viewpoint are due to
[Gąsieniec, Smith and Wild](https://arxiv.org/pdf/2111.01784#page=3);
the sharp six-task obstruction is credited to
[MathIsEvenEasier](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample).
The [six-task cap 36](../cap36/README.md) and the
[$(3,4,5)$ seven-task note](../seven.md) are earlier results in this
series and are cited as background only. This note is an unrefereed
computer-assisted proof: the theorem is exactly as strong as the
literal words, the layer certificates, and the frontier computation
checked by the accompanying scripts. No bound on the shortest period of an
arbitrary feasible instance is claimed beyond the words exhibited,
and no priority claim is made.

## Research process and availability

Daniel Dutu ([ORCID 0009-0009-1348-3383](https://orcid.org/0009-0009-1348-3383)), independent researcher, Bucharest, Romania. Correspondence at danieldutu3.14@gmail.com.

Daniel Dutu selected the literature and questions, developed ideas and arguments, checked proofs and interpreted results. This research received no external funding.

Generative AI tools including GPT-6.3 Astra, Muse Ember, DeepSeek Flash and Gemini proposed arguments, drafted proofs and text, wrote verification programs, and assisted in running checks and reviewing results. These internal checks do not constitute external peer review or formal verification. The scripts and certificates accompany this draft.
