# A first-step bound and codes with conditional blocks

Unrefereed research note. This strengthens the sufficient conditions in the [seven-cycle note](../../seven/README.md). It does not resolve the unrestricted conjecture or change the capacity bound. Priority has not been checked.

## What is covered

A code is a set of length-n words on the seven-cycle such that two distinct words are at cyclic distance at least two in some coordinate. Use the same matrix W as the seven-cycle note, multiplying the weights 1000, 802, 357, 0 at distances 0 through 3. Our target at each starting word is a 16-step walk sum at most 1570^(16n).

**Conditional blocks.** At a node choose one or two of the remaining coordinates. Require that the distinct values of this block among the words at this node form a code. Branch by the observed value, remove the chosen coordinates, and repeat separately at each child. Both the choice of coordinates and the next block code may depend on the earlier values. Stop with arbitrary suffix codes of length t. Suppose every path processes m coordinates in blocks before stopping, so n=m+t. Then the target holds whenever **5t ≤ 3m**. If t=0 the bound improves to 1552^(16n).

**Fixed prefix.** If the m-coordinate prefix set P satisfies the original hypothesis that its maximum 16-step walk sum is at most 1547^(16m), the unrestricted suffix can now have **7t ≤ 5m**, improving the previous sufficient condition 3t ≤ m. For the stronger hypothesis 1532^(16m), which holds for products of one- and two-letter codes and their subsets, **5t ≤ 6m** suffices. A different suffix code is permitted at every prefix. These are sufficient ranges, with no assertion of sharpness.

## A sharper first step

Write B for the single-coordinate weight matrix. For any code F of length d and any starting word z, including a word outside F,

    sum over y in F of (B^⊗d)[z,y]² ≤ L^d,    L = 2 × 802² = 1,286,408.

Translate z to zero and ignore terms containing a distance-three factor. Use disjoint sets with squared weights. Give four cells numbered 0,1,2,3 masses 500000, 500000, 143204, 143204 respectively. Associate symbols 0,1,−1,2,−2 with sets {0,1}, {0,2}, {1,3}, {2}, {3}. Each set has mass at least the squared weight. Symbols separated by at least two have disjoint sets. The corresponding Cartesian products for the codewords are therefore disjoint, proving the bound. Equality is possible for an external start, using {−1,1} in each coordinate.

## Norm estimate on the tree

Use the positive semidefinite Gram matrix S from the seven-cycle note and set Q=1001 S. The existing rational estimates give entrywise B ≤ Q ≤ 1.001 B. They also give, for any code F of length d,

    ||Q^⊗d[F,F]||₂ ≤ 1575^d,      |F| ≤ (83/25)^d.

Here the norm is the Euclidean operator norm. A rectangular block of a positive semidefinite matrix has norm at most the geometric mean of the corresponding diagonal block norms by Gram factorization. For nonnegative matrices entrywise domination implies norm domination by taking absolute values of test vectors.

On every code F of length j=1 or 2 the checker certifies ||B^⊗j[F,F]||₂ ≤ 1522^j. Translate a word to zero, extend to a maximal code, and use the [project enumeration](../../seven/check.py) of 3 and 15,113 maximal rooted codes respectively. For each matrix M the checker finds a positive vector v=M^s 1 with Mv ≤ 1522^j v using integer arithmetic, with s at most 11. Diagonal similarity by v bounds the spectral radius, which is the norm by symmetry. Hence the corresponding Q bound is 1524^j. The size of F is at most (317/100)^j, since the maximum sizes are 3 and 10.

Induct from the leaves of the tree. At a node with j chosen coordinates and m processed coordinates still to go including this block, let F_p denote the child set after block value p. Each diagonal child Q matrix has norm at most 1524^(m−j) 1575^t by induction. The rectangular child blocks satisfy the same bound since they come from the same Gram matrix on the remaining coordinates. Children can have different subsequent decompositions. Multiply each block by the corresponding entry of the j-coordinate Q matrix. For unit test vectors, bound each term using the norms of the two vector pieces on those children. The lists of piece norms themselves have Euclidean norm one. The resulting bilinear sum is therefore at most the child bound times 1524^j. This proves

    ||W||₂ ≤ 1524^m 1575^t,       |A| ≤ (317/100)^m (83/25)^t.

The size bound follows by the same tree induction, summing child sizes. Apply Cauchy–Schwarz to the initial row, the next fifteen matrices and the final all-ones vector. Squaring the result and dividing by 1570^(32n) gives an upper bound U^m V^t where

    U = L × 1524^30 × (317/100) / 1570^32,
    V = L × 1575^30 × (83/25) / 1570^32.

Exact arithmetic gives U < 1 < V, U^5 V^3 < 1 and U × 1570^32 < 1552^32. These are the conditional-block assertions.

## Fixed prefix calculation

Fix a path of sixteen prefix steps. For this path, use the squared first-step estimate for the row from the starting suffix to the next suffix code. Each of the next fifteen rectangular suffix blocks has norm at most 1575^t by the Gram estimate. The last all-ones vector has squared norm at most (83/25)^t. The suffix contribution to this path is therefore bounded by 1570^(16t) V^(t/2). Sum over the nonnegative prefix path weights. If the prefix score is bounded by c^(16m), the squared ratio to the goal is at most (c/1570)^(32m) V^t. The checker verifies

    (1547/1570)^(32×7) V^5 < 1,     (1532/1570)^(32×5) V^6 < 1.

A general code need not have a separated block of size at most two at the root or a prefix meeting either score hypothesis. Obtaining such structural control remains open.

## Verification

Run python3 -B extensions/seven/blocks.py from the repository root. The [checker](blocks.py) uses exact integer and rational arithmetic. The 1522 estimate controls an operator norm, which differs from the sixteen-step score.

The finite examples mostly reflect the rates available from known constructions. They leave the behavior near the proposed threshold of 1570 unresolved.
