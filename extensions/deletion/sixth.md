# A proposed sixth-cutoff calculation

Unrefereed computer-assisted argument. It uses [No’s insertion partition](https://doi.org/10.3390/e21121202), [Park’s padding argument](https://doi.org/10.5281/zenodo.24507371) and the [column lemma](finite-lemma.md). Priority is unchecked. The single-deletion construction follows the Varshamov–Tenengolts codes and Levenshtein’s deletion-correction result. See the [background and references](README.md).

**Proposed theorem.** For every n≥5 the maximum size of a binary length-n single-deletion-correcting code of position sum at most n+6 is q(n+6)−7, where q counts partitions into distinct positive parts. This addresses size only.

Let n≥5 and m=n+6. Supports give 1-based positions of ones. The full layer of sum m has q(m)−10 members, where q counts partitions into distinct positive parts. Indeed a part above n leaves remainder 0 through 5, with counts 1,1,1,2,2,3. There cannot be two such oversized parts. The largest part of a remainder is at most 5≤n. Every bit deletion from the layer has sum at least 6. The three extra words zero, (1,4) and (2,3) have smaller sum. Their output sets are respectively {zero}, {(1),(3),(1,3),(1,4)} and {(2),(1,2),(2,3)}. The layer itself is a code by the unique parent property. This gives q(m)−7.

For an upper bound normalize a maximum by replacing its unique word of weight at most one by zero. As in the earlier proof such a word must exist by maximality and the replacement is safe. Pad with five zeros to length m−1. Use the unique sum-m insertion into each padded word. Two different words cannot occupy the same parent since deleting both chosen positions gives a common output, and appending zeros preserves separation. Zero uses (m). Pair labels (a,m−a) with a=1,...,4 cannot give two surviving parts at most n, since the last part starts at n+2 or higher. Thus any code of size ≥q(m)−6 has at most **two** skips among all the other labels.

## Test family and induction

The [calculation](sixth.py) takes groups (P,i,m−i−sum P) in columns 2≤i≤floor((m−1)/2), requiring strict increase and i≥5 for the empty prefix. Only the four families in this table were needed.

| Prefixes | Entry column a | Largest fixed coordinate u | Largest prefix sum s | Initial m₀=2a+s+3 |
|---|---:|---:|---:|---:|
| (), (1), (2), (1,2) | 9 | 2 | 3 | 24 |

Each label may supply any deletion at length m of weight at least two with last part ≤n, or use one skip. Track the number of skips and the union of occupied deletion outputs of these choices at length n. Reject only a collision or a third skip. After column i keep outputs whose parts are all in [1,u] or [i−1,m−i−1]. A later variable coordinate starts in [i+1,m−i−1] and can only move left by at most two under the two deletions. A surviving fixed coordinate stays in [1,u]. This proves safety. Deduplicate identical states.

At i≥a, m−2i≥s+3, every retained coordinate is in [1,u], [i−1,i] or [m−i−s−2,m−i−1]. The first two ranges receive disjoint positive names, and the last uses offsets relative to m−i. These names are injective. For entry i=a and m≥m₀ the last variable starts at least at a+3 in every column through a, hence after two deletions remains larger than a whenever present. The zero gap before it survives one deletion when the adjacent parts survive. Increasing m by one therefore changes no deletion type in these early columns. It shifts a surviving large coordinate and the endpoint n together, so trailing gaps and eligibility against n are identical. If the large coordinate is removed, there are trailing zeros available at both lengths. Ignoring earlier safe forgetting, this identifies the complete renamed entry sets.

For an interior step into column i>a with m−2i≥s+3, all prefixes occur. The new large part is at least i+3 and at most m−i<n. The fixed, middle and large parts have gaps admitting a zero even after the first deletion. All relevant old and new middle coordinates are in [i−2,i]. Relative to m−i the combined large range has offsets −s−2 through 0. No region overlaps another. The next filter drops outputs involving i−2 or m−i and uses the same renaming at every step. Thus the transition is fixed. Exact set equality at (m₀+2,a) and (m₀+2,a+1) suffices to propagate the entry set indefinitely.

For the last such cut I=floor((m−s−3)/2), δ=m−2I equals s+3 or s+4. The remaining columns have variable parts I+j and I+δ−j−sum P for j=1 through floor((δ−1)/2). Existence of a group and its interior gap depend only on offsets and δ. Every variable part still present after deletions is at least I−1. The trailing gap is available even in the stripped word because the largest new part is at most I+δ−1<n=2I+δ−6. Fixed and variable parts remain separated. Thus m₀ and m₀+1 test both exits. Empty terminal states in these two cases, together with the common entry and fixed transition, rule out a selection for every m≥m₀. For smaller m the calculation checks each length directly.

## Evidence and conclusion

The [checker](sixth.py) gives zero terminal states at every m from 11 through 26. The renamed sets at (m,i)=(24,9),(25,9),(26,9),(26,10) have 61 members each, with zero symmetric difference from the first. Thus the exclusion holds at all m≥11. A normalized code of size ≥q(m)−6 would have produced one of these impossible selections. This proves the claimed upper bound subject to the finite verification and the argument above, matching the construction.

From the repository root run python3 -B extensions/deletion/sixth.py. The scan is internally checked. A separate implementation for this cutoff would be useful.
