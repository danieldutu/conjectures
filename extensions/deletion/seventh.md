# The seventh cutoff for position-limited single-deletion codes

Unrefereed computer-assisted argument using [No’s insertion partition](https://doi.org/10.3390/e21121202) and [Park’s padding method](https://doi.org/10.5281/zenodo.24507371). See also the [previous cutoff](sixth.md). Priority is unchecked. The single-deletion construction follows the Varshamov–Tenengolts codes and Levenshtein’s deletion-correction result. See the [background and references](README.md).

## Proposed result

Let q(s) count partitions of s into distinct positive parts, with q(0)=1. For every n≥6 the largest number of binary words of length n with sum of positions of ones at most m=n+7 that correct one deletion is

    A(n,n+7) = q(n+7) − 10.

The position of the leftmost bit is 1. This is a size statement for a restricted family. It leaves equality classification and unrestricted optimality open.

## A code attaining the bound

Use every support of sum m or 6. Inserting a zero raises the sum by the number of ones on its right. Inserting a one raises it by the old weight plus one plus the number of zeros on its left. Within each type equal increments slide an insertion through identical symbols and produce the same word. Thus the distinct length-L extensions of a length-(L−1) string realize each increment from 0 to L once. Equal-sum words cannot share a deletion, and sums separated by n+1 cannot arise from the same output either. This is a truncated Varshamov–Tenengolts class.

A partition of m with a part above n has just one such part because 2(n+1)>m for n≥6. Its remainder has sum at most 6 and every such partition of a remainder works. Removing all these labels and adding the sum-6 supports leaves q(m) minus the sum of q(0) through q(5), namely q(m)−10.

## Reduction to a selection problem

A maximum code has a unique word of weight at most one. Two would share the zero output, and in their absence zero could be added. Replace this word by zero. Appending a common zero preserves disjointness of deletion outputs. If the appended bit survives on both sides, cancel it. If it is deleted on just one side, that original word ends in a zero whose deletion gives the common shorter output. Deleting both appended bits would imply equal original words.

Append six zeros to length m−1 and assign each padded word its unique extension of sum m at length m. Distinct padded codewords cannot use the same label, since deleting the two chosen sites from one parent gives a common output. Zero uses (m). The five pairs (i,m−i), 1≤i≤5, must be absent because their second part is at least n+2 and a single deletion cannot keep both parts within n. A maximum of size at least q(m)−9 could therefore skip at most four further labels.

Take only the strictly increasing labels

    (P,i,m−i−sum(P)),   P in {(), (1), (2), (1,2), (3), (1,3)},

with i≥2 and i≥6 for the empty prefix. These are disjoint groups of labels, all outside the compulsory omissions. For each, allow a skip or any one deletion of its length-m word that retains at least two ones, all within n. Strip the trailing padding. Reject a choice if any of its length-(n−1) deletion outputs has appeared before. Every hypothetical larger maximum would pass this weaker test.

## Why the finite calculation suffices

After column i keep the skip count and the union of used outputs whose every part belongs to [1,3] or [i−1,m−i−1]. This is safe because every later variable part starts between i+1 and m−i−1 and moves left by at most two during the two deletions. A surviving prefix part stays in [1,3]. Thus discarded outputs can never cause a later collision. States with identical retained data have identical continuations.

For i≥11 and m−2i≥7, name the surviving parts by three disjoint ranges. Keep [1,3] literally, name [i−1,i] relative to i, and name [m−i−6,m−i−1] relative to m−i. These cover every retained coordinate because the earlier column index is at most i and every prefix sum is at most four. Write E(m,i) for the resulting set of states.

**Entry.** At i=11 and m≥29 every last part j through this column begins at least at 14 and remains above 11 whenever it survives. Increasing m by one adds one to j and n together. To see the bijection on choices, specify each deletion by the one it removes or by the gap of zeros from which it deletes. All zeros within a gap are equivalent. The gap before j has at least two zeros, so if j survives the first deletion that gap is still available for the second. Deleting the preceding one merges gaps. All earlier gaps, including absent gaps, are unchanged under translation. The first trailing gap has length m−j. At the second stage, if the last part survives, eligibility and the trailing gap depend only on n−j and whether that part shifted. If it was removed, the largest remaining part is at most 11, strictly below n. Thus deletion categories, coincidences and eligibility are preserved. In the complete history only the surviving last parts shift, all above 11. Applying the safe filter at the end gives the same renamed set for every m≥29.

**Interior.** In a step into i≥12 with m−2i≥7, all six groups occur. The large part starts at least at i+3 and at most at m−i<n. The gap from the fixed prefix to i and the gap from i to the last part both contain at least two zeros. A trailing zero is always available, and gaps within a fixed prefix are unchanged. As at entry, all two-deletion categories are independent of i and m. In comparisons between old and new outputs, small parts stay fixed, middle offsets relative to i lie in [−2,0], and large offsets relative to m−i lie in [−6,0]. These ranges in actual coordinates are disjoint. The new filter removes outputs containing i−2 or m−i. Thus the same map acts on the renamed sets at every such step.

**Exit.** For m≥29 the last separated cut is I=floor((m−7)/2)≥11, with δ=m−2I in {7,8}. The interior rule applies only to steps into columns 12 through I. At column I+s, s≥1, the variable parts are I+s and I+δ−s−sum(P). A group exists precisely when 2s+sum(P)<δ. Equality would repeat a part. An absent group costs no skip and offers no choice. Prefixes (1,2) and (3) have the same sum but label different groups. The three remaining columns contain 6,3,1 groups for δ=7 or 6,5,2 for δ=8. The incoming skip count is inherited and increases once for each existing group skipped.

The gap after a nonempty prefix has at least I−3 zeros. For the empty prefix there are at least I leading zeros. The gap between the two variable parts has exactly δ−2s−sum(P)−1 zeros and can be empty. The largest possible final part I+δ−1 is below n by I−6≥5. Thus the available deletions, including a trailing zero, are translation invariant. Choices retaining fewer than two ones remain forbidden. Surviving variable parts stay at least I−1, separate from [1,3]. All comparisons and filters depend only on the offsets, δ and the incoming state.

## Finite certificate

The proposed earlier entry at column 7 does not immediately repeat. The two sets at m=23 have 1,308 and 1,320 elements, with symmetric difference 2,576. The later entry works. The [support-based scan](cutoff7.py) and [literal-string check](cutoff7_literal.py) verify the following facts.

* No terminal state survives at any m from 13 through 31.
* E(29,11), E(30,11), E(31,11) and E(31,12) coincide as sets of 1,347 states. The implementations also compare the actual E(29,11) sets with each other.

The second checker enumerates all candidate labels by combinations, deletes literal bits, and forgets an output only when it is absent from every remaining candidate ball and is not required for the requested final cut. It uses the first implementation only for the final cross-check. Both implementations share authorship. The first also checks that permitting a fifth skip leaves a survivor at m=13.

A [direct exit replay](cutoff7_exit.py) starts from only the renamed literal entry at (29,11). The 1,347 states include 1 with two skips, 49 with three and 1,297 with four. It decodes the offsets at I=15 and carries all conflicts forward without further filtering. For δ=7 the three successive state counts are 492, 8 and 0. For δ=8 they are 2,321, 1 and 0. The replay verifies both terminal failures without regenerating the earlier columns at those lengths.

The common entry is therefore fixed by the interior map, using the step at m=31. Induction carries it to the last cut at every m≥29. The two exits at m=29 and 30 both fail, so no length beyond them admits a selection either. The remaining shorter lengths were checked directly. This proves the claimed upper bound subject to the finite certificate.

Run from the project root with assertions enabled.

    python3 -B extensions/deletion/cutoff7.py
    python3 -B extensions/deletion/cutoff7_literal.py
    python3 -B extensions/deletion/cutoff7_exit.py
