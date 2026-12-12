# The fourth position-sum cutoff

**Proposed theorem · unrefereed.** For $n\ge4$, the maximum size of a binary single-deletion-correcting code of length $n$ whose words have position sum at most $n+4$ is $q(n+4)-3$. Here $q$ counts partitions into distinct positive parts.

This argument adapts [No's extension partition](https://doi.org/10.3390/e21121202) and [Park's proof at the third cutoff](https://doi.org/10.5281/zenodo.24507371), especially his use of low-weight representatives. The extra constraint here comes from the first two triple groups. The argument below does not assume Park’s upper bound.

Write a word by listing the positions of its ones, starting at 1. Its sum is the sum of those positions. Distinct codewords must have disjoint sets of one-deletion outputs. Set $m=n+4$.

## Construction

From any word of length $h$ and weight $w$, distinct one-bit extensions increase the sum by precisely $0,1,\ldots,h+1$, once each. Inserting a zero adds the number of ones to its right. Inserting a one adds $w+1$ plus the number of zeros to its left. Moving the inserted bit past equal bits leaves the extension unchanged.

Consequently, two distinct words of sum $m$ cannot have a common deletion output. Every output of this layer has sum at least $m-n=4$. Add zero and $(1,2)$, whose output sums are respectively $\{0\}$ and $\{1,3\}$. Exactly five distinct-part partitions of $m$ contain a part larger than $n$, since removing it leaves one of $\varnothing,(1),(2),(3),(1,2)$. This gives $q(m)-3$ words.

![All six outputs of the three codewords at length four](../figures/deletion.svg)

*Figure 2.* At $n=4$ the top layer consists of $1011$. Lines show distinct outputs of a single deletion. Sums are recomputed after the surviving bits shift into place.

## What equality one word higher would force

Replace any singleton codeword by zero. There can be at most one singleton, and its presence excludes zero. The replacement is safe since every other word has weight at least two.

Append three zeros to each length-$n$ word. Each padded word has a unique one-bit extension of sum $m$, by the insertion observation with $h=m-1$. Group the words by that extension, indexed by a distinct-part partition of $m$. Each group supplies at most one representative. Two distinct deletions of the same extension have a common deletion output obtained by removing both positions. Padding preserves disjointness because a collision after appending one zero either cancels the last zero or involves a deletion of the appended zero. In the latter case removing the last bit of the unshortened original word gives a shared output. Iterate three times.

The extension $(m)$ represents zero. The groups $(1,n+3)$ and $(2,n+2)$ can supply only singletons, since retaining the large part would leave a one past position $n$. Thus at most $q(m)-2$ groups are occupied. Suppose all remaining groups are occupied. In the rest of the argument all representatives are displayed **after** stripping the padding.

## A forced sequence of pairs

For $3\le i\le\lfloor(n+3)/2\rfloor$, the group $(i,m-i)$ must contribute a pair. Deleting a zero from the extension gives just the following possibilities, subject to strict order and range.

$$
 A_i=(i,m-i),\quad B_i=(i,m-i-1),\quad C_i=(i-1,m-i-1).
$$

A pair $(a,b)$ produces singleton positions $a$ and $b-1$. Now $A_3$ exceeds the length. Inductively $A_i$ would repeat the second singleton of either $B_{i-1}$ or $C_{i-1}$. Also $B_{i-1}$ and $C_i$ share their first singleton. The sequence therefore consists of some $C$ choices followed by some $B$ choices.

**The first two choices cannot both be $C$.** If $C_3=(2,n)$ is used, group $(1,2,n+1)$ must supply $(1,2)$. Its other possible representatives $(1,n)$ and $(1,2,n)$ share, respectively, $(n-1)$ and $(1,n-1)$ with $C_3$. If $C_4=(3,n-1)$ is also used, consider group $(1,3,n)$. Its possible triples are exhausted as follows.

| Representative | Shared output | Earlier word |
| --- | --- | --- |
| $(1,3,n)$ | $(2,n-1)$ | $C_3$ |
| $(1,3,n-1)$ | $(2,n-2)$ | $C_4$ |
| $(1,2,n-1)$ | $(1,2)$ | $(1,2)$ |

Its possible pairs $(2,n-1),(1,n-1),(1,3)$ each produce singleton 1 or 2, already taken. This proves the obstruction.

For odd $n=2s+1\ge5$, the last index is $s+2$, where $B_{s+2}$ repeats a coordinate. This forces every choice to be $C$, contradicting the obstruction.

## Even lengths

Let $n=2s\ge4$. For each $2\le j\le s+1$ put $d=n+3-j$ and consider the group $(1,j,d)$. We show each such group must use an output in

$$
 \{(1,\ell):2\le\ell\le s\}.
$$

The unchanged triple is out of range for $j=2$. For $j\ge3$ deleting its first bit yields $(j-1,d-1)$. This is also obtained from $B_j=(j,d)$ by deleting the leading zero or from $C_j=(j-1,d)$ by deleting a zero between the ones. The other possible triples are $(1,j,d-1)$ and $(1,j-1,d-1)$. Deleting the last one works in both cases, since the first choice repeats a coordinate at $j=s+1$ and the second is invalid at $j=2$.

It remains to check representatives of weight two.

* If every pair choice is $B$, the singleton positions already used are $3,\ldots,2s-1$. An additional pair can only be $(1,2),(1,3)$ or $(2,3)$. Each produces $(1,2)$.
* If the sequence starts with $C_3$, group $(1,2,n+1)$ already contributes $(1,2)$. For $s=2$ all singleton positions are now used. For $s\ge3$ the remaining $B$ choices leave only singleton 3 free, so the only further pair could be $(3,4)$. A group $(1,j,d)$ could supply this pair only by deleting the first one, giving $j=4,d=5$, hence $n=6$. But then $B_4=(4,5)$ also produces $(3,4)$ by deleting its leading zero.

There are $s$ groups and only $s-1$ available outputs of the indicated form. The contradiction completes the upper bound. $\square$

## Scope of review

The argument is a manuscript for checking. In particular, a reader can audit the list of representatives by deleting one bit from each extension and rejecting any support beyond $n$. The finite experiments in [the coding directory](../deletion/) are a separate check on the statement.
