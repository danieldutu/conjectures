# Can sixteen weighted steps improve the seven-cycle bound?

**04 · Open conjecture in zero-error information theory**
12 December 2026 · [Working paper](../output/pdf/seven.pdf) · [Exact verifier](check.py)

Imagine a noisy dial with seven positions. The receiver can confuse neighbors, including 6 and 0. A message is a sequence of dial settings. Every two messages must be separated by at least two clicks somewhere. How fast can the number of messages grow with the number of settings?

Write $d$ for cyclic distance and $A$ for a nonempty set of such messages of length $n$. Write $\alpha_n$ for the largest possible size and $\Theta(C_7)=\sup_{n\ge1}\alpha_n^{1/n}$. The [bounds ledger](https://teorth.github.io/optimizationproblems/constants/9a.html) lists [Lovász's 1979 upper bound](https://doi.org/10.1109/TIT.1979.1055985) of approximately 3.317667. Our target is a **strict improvement**. A proof would still leave the exact capacity open.

## What is at stake?

A single setting carries at most three distinguishable messages. Each selected setting needs a gap after it on a circle of seven, and $0,2,5$ work. Using this scheme twice sends nine messages. Yet the [ten dots on the right](../figures/seven.svg) give ten distinguishable messages in two uses. A code can gain by treating the two settings together. Could longer blocks keep gaining until they approach the upper bound?

[Lovász solved the five-position version](https://doi.org/10.1109/TIT.1979.1055985) exactly. For seven positions, the same method gives an upper bound. The proposed inequality would show that **no sequence of ever longer codes can approach that bound**. This question survives even if we know the exact answers for many short lengths.

The numerical improvement would be about 0.154% in the growth factor. Over 1,000 positions the old ceiling on the number of messages would be about 4.66 times the proposed one, since the ratio is $(7h^2/1.570)^{1000}$ with $h$ defined below. This compares two mathematical ceilings. It gives no new encoder, measured throughput gain or exact capacity.

## A falsifiable claim

On $A$ put $W_{xy}=\prod_i b(d(x_i,y_i))$, with weights

| Distance | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $b$ | 1000 | 802 | 357 | 0 |

Start with one unit at each word. Sixteen times, replace each value by the sum of its neighbors' values times their edge weights. Include the loop at the word itself.

**Conjecture.** For every $n\ge1$, every such $A$ and every $x\in A$,

$$
(W^{16}\mathbf{1})_x\le1570^{16n}.
$$

One code and one starting word with a higher score refute the claim. The exponents and integer constants are fixed. We chose them after looking at short walks and the available margin below the Lovász bound. The experiments informed the question.

## Why this would matter

Set $c=\cos(\pi/7)$ and $h=c/(1+c)$. Let $J$ be the all-ones matrix. On the full alphabet put

$$
S_{ij}=\frac{c+\cos(2\pi(i-j)/7)}{1+c}.
$$

This is a constant Gram term $hJ$ plus the Gram matrix of seven equally spaced circle vectors scaled by $1/\sqrt{1+c}$. Thus $S\succeq hJ$ in positive semidefinite order. All entries are nonnegative. Let $B$ be the single-coordinate matrix of integer weights above. Entry by entry,

$$
1000 S\le B\le1001 S.
$$

For the rounding, $0.900968<c<0.900969$ by the increasing branch of $8c^3-4c^2-4c+1=0$. The distance-one and distance-two entries use $2c^2-1$ and $2(2c^2-1)^2-1$ in the numerator in place of the cosine. Both entries increase on this interval. At distance three both matrices vanish. [The verifier](check.py) checks the endpoints with rational arithmetic.

Tensor products preserve the positive semidefinite comparison, and products of nonnegative entries preserve the entrywise comparison. Test the restricted matrices on $\mathbf{1}$ and use the largest row sum of $W^{16}$ to bound its spectral radius. The conjecture would give

$$
(1000h)^n |A|\le \frac{\mathbf{1}^T W\mathbf{1}}{|A|}
\le \lambda_{\max}(W)\le \|W^{16}\|_\infty^{1/16}\le1570^n.
$$

Consequently **$\Theta(C_7)\le1.570/h\approx3.312568535<3.313$**. Only this implication is proved here. Proving a strict estimate at a single dimension cannot bound the supremum this way.

## What we verified

Run `python3 -B seven/check.py` from the repository root. Scores below are the $16n$-th roots of the largest row sums, rounded for comparison to 1570. The assertions use integers.

| Coordinates | Scope | Largest observed score |
|---:|---|---:|
| 1 | All 3 maximal codes containing zero | 1522.68 |
| 2 | All 15,113 maximal codes containing zero | 1531.84 |
| 3 | 1,000 distinct greedy completions and local changes, including the seed | 1528.78 |
| 5 | One published code of size 367 | 1546.81 |

Translation can put any codeword at zero. Extending a code preserves old walks and only adds nonnegative terms. This proves exhaustiveness of the first two rows. A separate search by maximal-clique enumeration reproduced the same exact maxima. The third row is a biased sample seeded by a product of the two small maximizers. The seed attained the highest sampled value. The final row uses [Polak and Schrijver's construction](https://arxiv.org/abs/1808.07438) from [Itty et al.'s pinned data](https://github.com/nathanielitty/lower-bounds-for-shannon-capacity/blob/fe8966079013abaac21d1c08441500100f8e3b86/c7/R367.txt). The checker verifies the file hash and every pair in [the data](R367.txt).

A maximizing two-coordinate code is $00,02,14,20,22,34,41,46,53,65$. Its score strictly exceeds the best product of one-coordinate scores. For $A=\{0,2,5\}$ the first row at zero has sum 1714. For each of lengths 1 through 4 the analogous walk inequality fails already in dimension one.

## Partial result · arbitrary suffixes

The checked examples give an infinite family with a little room to spare. Split the coordinates into a prefix of length $m$ and a suffix of length $t$. Suppose the set $P$ of distinct prefixes satisfies

$$
\|W_P^{16}\|_\infty\le1547^{16m}.
$$

**Proposition.** The conjecture holds whenever $3t\le m$ under this hypothesis. The suffix code can be different at every prefix. In particular take $P$ to be any product of one- or two-coordinate codes and copies of the 367-word code, or any nonempty subset of such a product. Products multiply the row maxima and taking a subset can only decrease them. The assumption does not require that $P$ itself separate pairs.

**Proof.** Write $F_p$ for the suffixes occurring at prefix $p$. Each $F_p$ is a code. Let $K$ be circulant with first row given by $(1,1/(2c),0,0)$ by distance. Its Fourier eigenvalues are $1+\cos(2\pi j/7)/c\ge0$. Restricted to any suffix code, $K^{\otimes t}$ is the identity. Its constant mode gives $|F_p|\le(7h)^t$. Also $S\preceq7h^2 K$. Indeed, at frequency zero the eigenvalues agree after scaling, at $\pm1$ the eigenvalue $7/(2(1+c))$ of $S$ is smaller than the scaled one, and elsewhere it is zero.

For two suffix codes $F,G$ the rectangular block $S^{\otimes t}[F,G]$ has Euclidean operator norm at most $(7h^2)^t$. Apply Cauchy–Schwarz to its Gram factorization and use the preceding bound on each diagonal block. Since the matrices are entrywise nonnegative, replacing test vectors by their absolute values gives

$$
\|B^{\otimes t}[F,G]\|_2\le(1001\cdot7h^2)^t\le1575^t.
$$

Fix a starting suffix and a particular sequence of sixteen prefix steps. The suffix sum for this sequence is a coordinate vector times sixteen such rectangular blocks times the final all-ones vector. Its magnitude is at most $1575^{16t}(83/25)^{t/2}$ since $7h<83/25$. Sum over the prefix walks with their own weights. The result is at most

$$
1547^{16m}1575^{16t}(83/25)^{t/2}\le1570^{16(m+t)}.
$$

The last step follows by squaring and using $83\cdot1547^{96}1575^{32}<25\cdot1570^{128}$ once per suffix coordinate. This proves the proposition. It offers no way yet to find a suitable projection in a general code.

## Why two-point information falls short

Consider the candidate pair frequencies $p(a)=(c+\cos(6\pi a/7))/(1+c)$ on the cyclic group. They are nonnegative with $p(0)=1$, vanish at neighboring differences, and have nonnegative Fourier transform. Their sum is $7h$. Products satisfy the corresponding forbidden-difference conditions in all dimensions. Orthogonality gives $\sum_a p(a)S_{0a}=7h^2>1.570$. These pair constraints alone permit an average one-step weight above the bound implied by the conjecture. This candidate is a relaxation, with no claim that a real code realizes it.

**Next test.** Look for a code whose large row sum survives successive multiplications. Try maximal three-coordinate codes outside the product search, recording each offending word and its exact integer recurrence. A proof needs to exclude the pair-frequency example using simultaneous constraints on several neighbors. Merely improving a lower-bound construction does not address this barrier.

## Prior work and scope

[Polak and Schrijver](https://arxiv.org/abs/1808.07438), [Itty et al.](https://arxiv.org/abs/2607.21517), [Buys, Polak and Zuiddam](https://arxiv.org/abs/2607.29681) and [Tandon](https://arxiv.org/abs/2608.30273) provide lower-bound context. [Mergen's project](https://www.gokhanmergen.com/agentic-information-theory/problems/shannon-capacity-c7.html) also studies the upper-bound gap. We searched for weighted walks, restricted spectral radii, circular kernels, autocorrelations and typewriter channels and checked the [Davis catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/CONTENTS.md). We found no exact match for this fixed test. The channel, Gram matrices, Fourier comparison and spectral method have established antecedents. Priority remains open.
