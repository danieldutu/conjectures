# Three research plans

## 1. A sharp pinwheel cap for the prefix $(3,4,5)$

**Hypothesis.** For integers $5\le x\le y\le z$, clipping every period of a feasible $(3,4,5,x,y,z)$ at 36 preserves feasibility. One task runs per slot, and task $i$ must occur in every block of $p_i$ consecutive slots. [MathIsEvenEasier’s certificates](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) establish the exact last-period threshold 36 for $(3,4,5,20,22)$. This gives the lower bound. Sufficiency even for this three-period prefix needs a separate argument.

**Finite reduction.** Clipping changes nothing when $z\le36$. This leaves 528 possible clipped tails $(u,v,36)$ with $5\le u\le v\le36$. For each, compare two questions.

1. Can the six tasks meet the clipped deadlines?
2. Can the tasks with periods below 36 meet their deadlines while leaving infinitely many free slots?

Question 2 has a positive answer exactly when **some** feasible tuple clips to this tail. Erasing all tasks with original periods at least 36 gives recurrent free slots. Conversely, in the finite graph of task ages, recurrent free slots give a reachable closed walk containing a wildcard. If $h$ tasks were omitted, concatenate $h$ copies of this walk and assign the wildcard slots to them in rotation. Every task now appears in the cycle. Give each omitted task the same period equal to the larger of 36 and the full cycle length.

**Search and proof.** Start all ages at zero. Reset the chosen age and increment the rest, rejecting any age reaching its period. A wildcard increments every tracked age. A reachable cycle decides question 1. A wildcard edge internal to a reachable strongly connected component decides question 2. Feasibility increases coordinatewise, so find the least feasible $v$ in each row $u$, allowing an empty row. Save cyclic words for minimal feasible pairs and test question 2 only at maximal infeasible pairs. Every smaller pair inherits a negative answer by tightening deadlines or restoring omitted tasks.

**Independent check.** Reproduce the known threshold at 35 and 36. Have a separate checker cover all 528 pairs by dominance, measure wraparound gaps in each word and regenerate every legal transition from the certified states. Negative certificates must include the initial state, be closed under successors and carry nonincreasing integer ranks, strictly decreasing on wildcard moves. For ordinary infeasibility require strict decrease on every move.

**Falsifier and fallback.** A positive wildcard answer at a clipped infeasible pair yields a concrete six-task cycle. Pair it with an ordinary infeasibility certificate for its clip. Minimize the offending periods and report the exact last-period threshold for the resulting fixed first five periods.

## 2. Binary single-deletion codes with position sum at most $n+4$

**Hypothesis.** Put $s(x)=\sum_{i=1}^n i x_i$, $m=n+4$ and let $q(m)$ count partitions into distinct positive parts. For $n\ge4$, the largest family of binary words with $s(x)\le m$ and pairwise disjoint sets $D(x)$ of one-deletion outputs has size $q(m)-3$.

**Lower bound.** Take the layer $T=\{x:s(x)=m\}$, the zero word and the word supported on $\{1,2\}$. Exactly five partitions have a part exceeding $n$. After removing that part, the possible remainders are $\varnothing,(1),(2),(3),(2,1)$. Thus $|T|=q(m)-5$. For a fixed output of weight $w$, inserting a zero increases its sum by the number of ones to the right, and inserting a one adds $w+1$ plus the number of zeros to the left. Distinct parents therefore realize increments $0,\ldots,n$ exactly once. This separates the top layer. Its outputs have sum at least 4, while the two extra words give output sums $\{0\}$ and $\{1,3\}$ respectively.

**Upper bound to pursue.** [Jongseo Park’s preprint](https://doi.org/10.5281/zenodo.24507371) reports $q(N+3)-2$ at cutoff $N+3$ for length $N\ge3$, as stated in Theorem 1 of the manuscript. Append a zero to every word and take $N=n+1$. Disjointness persists since $D(x0)=\{x\}\cup\{y0:y\in D(x)\}$ and any cross-collision would make the length-$(n-1)$ prefix of $x$ a shared output. Park’s bound leaves only one extra word to rule out.

For a deletion-correcting family $B$ below $T$, let $H(B)$ be the set of top words sharing an output with $B$. With the lower words fixed, the largest completion is $B\cup(T\setminus H(B))$. Prove $|B|-|H(B)|\le2$. Try matching all but at most two lower words to distinct top neighbors via outputs of sum at least 4. Each such output has a unique top parent. Start with words of weights two and three, whose deletions can fall below 4. One may replace a weight-one word by zero since all weight-one words share the zero output.

**Tests and independent check.** Begin at $n=4,5,6$ with predicted sizes $3,5,7$. At $n=4$ the sole top support is $\{1,3,4\}$. Enumerate admissible supports, deduplicate outputs within each word and solve exact set packing in increasing lengths. Independently generate short binary strings, join pairs with longest common subsequence of length $n-1$ and certify the independence number by exhaustive branching. For larger lengths retain replayable branch bounds and report the last completed length.

**Falsifier and fallback.** A family with $|B|-|H(B)|\ge3$ gives a larger code. Publish the completed supports and independently check every deletion. Conditional on Park’s bound, this fixes the optimum there at $q(m)-2$. Identify which lengths admit the same exchange.

## 3. Simultaneous optima for balanced Petersen subdivisions

**Hypothesis.** For each $r\in\{0,\ldots,14\}$ there exists an $r$-edge subset $L$ of the Petersen graph $P$ that works for **every** integer $b\ge1$ and every deletion count $k$. Replace edge $e$ by a path of length $\ell_e=b+\mathbf{1}_{e\in L}$. Among these placements, $L$ maximizes the number $C_k(L,b)$ of $k$-edge deletion sets leaving the subdivision connected and spanning. [Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256) study fixed redundancy and long-chain placement. Here the comparison stays within balanced subdivisions of a single graph.

**Counting identity.** Two deletions on one path isolate internal vertices. With at most one per path, connectivity is equivalent to connectivity after deleting the affected base edges. The weighted cographic independence polynomial therefore gives

$$
C_k(L,b)=\sum_{\substack{F\subseteq E(P),\ |F|=k\\P-F\ \mathrm{connected}}}
 b^{k-|F\cap L|}(b+1)^{|F\cap L|}.
$$

Only $0\le k\le6$ matter since the cycle rank is six. Counts for $k\le2$ are placement independent by 3-edge-connectivity. At $k=6$ the count equals the number of spanning trees.

**Search and proof.** Model vertices by two-element subsets of five symbols, adjacent when disjoint. Reduce placements under the 120 symbol permutations and verify that orbit sizes sum to $\binom{15}{r}$ for each $r$. Tabulate the counts by $k$ and $|F\cap L|$. Intersect the maximizers at $b=1,2$ and for eventual growth by lexicographic comparison from highest degree, retaining all ties.

For each survivor subtract every rival’s polynomial at each $k$. Nonnegative coefficients after substituting $b=1+t$ suffice. Mixed signs are inconclusive. For a nonzero difference $\sum_{i=0}^d a_i b^i$ of positive degree, check positive integers through $\lceil1+\max_{i<d}|a_i/a_d|\rceil$. Beyond this root bound the leading sign decides. Handle constants directly. Dominance of all $C_k$ implies reliability dominance at every failure probability by summing with nonnegative weights. The converse need not hold.

**Independent check.** Rebuild the graph as a pentagon, spokes and pentagram. Enumerate all $2^{15}$ labelled placements without symmetry reduction, detecting disconnected deletions by contained cuts. Compare the polynomial multisets with orbit multiplicities. For selected small subdivisions enumerate actual edge deletions and check $C_6$ by a Laplacian cofactor.

**Falsifier and fallback.** Fix one $r$. For every placement orbit give a rival, integer $b$ and $k$ witnessing a strict loss. A crossing between two placements alone leaves other candidates open. Use the same polynomial bounds to classify the integer ranges admitting a common maximizer over $k$ and the eventual winners for each $k$.

## After the first experiments

The statements above preserve the initial questions. The first round produced [a proposed scheduling classification](notes/pinwheel-proof.md), [a proposed fourth-cutoff proof](notes/cutoff-proof.md) and [a negative answer with a fixed-length classification](petersen/). These are the most useful next checks for a reader.

1. **Scheduling.** Can the two-state reduction be extended to other prefixes? A first test is to determine which three-task prefixes have exactly two recurrent age vectors immediately after a free slot.
2. **Coding.** Which other maximum codes exist at the fourth cutoff? Start by classifying the deletion groups that can be absent at equality. Even after normalizing the zero word, the proof leaves a choice of one more missing group.
3. **Reliability.** For six or nine longer paths, at what failure probabilities does the optimal orbit change as a function of $b$? The two endpoint winners alone do not rule out a third placement winning in the middle.

These are directions for investigation. Each needs its own literature screen before any claim of novelty.
