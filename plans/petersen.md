# Six redundant edges beyond one fixed core

For connected simple graphs with $m=n+5=15b+r$, $b\ge1$ and
$0\le r<15$, can any graph maximize all-terminal reliability for every
independent edge failure probability $p$? Write $C_k$ for the number of
connected spanning outcomes after exactly $k$ deletions. The first target
is a **necessary** condition at small $p$. A competing graph with more
spanning trees could then settle nonexistence. A positive result inside
a reduced family would leave competitors outside it to check at other
probabilities.

Start from the [fixed-core results](../petersen/README.md), their
[polynomial checks](../checks/fixed_base.py), and the
[comparison with Brand, Cohen, Haber and Barzel](../notes/petersen-prior.md).
The following are proposed investigations. Their conclusions require
separate verification.

## Twenty checks and constructions

1. Prove the chain reduction for bridgeless graphs, including returning
   chains and articulation vertices. Bound the number of chains by 15.
2. Audit the equality cases for $C_2$, including the transition at
   $m=15$, multiple edges, and strict loss from a core cut of size two.
3. Derive a sharp $C_3$ bound using incidence counts of long edges and
   identify the obstructions from nontrivial cuts.
4. Classify the four-edge cuts remaining after the three-edge test and
   account for overlaps among disconnected deletion sets.
5. Seek an analytic inequality for the weighted four-edge cuts when
   $5\le r\le10$, where a vertex can meet one or two long edges.
6. Construct an exhaustive generator for simple connected cubic graphs
   of order ten using order of discovery. Document completeness.
7. Independently enumerate the triangle-free candidates by rooting at a
   shortest cycle. Check the surviving core counts.
8. Test the sharpness of the four-failure test on a pentagonal prism
   and search for near-zero ties or reversals.
9. Implement a polynomial transform for $C_3,\ldots,C_6$ on an arbitrary
   15-edge core. Check direct sums on a second core.
10. Independently check selected tree counts by exact Laplacian
    determinants on expanded graphs, including the one-tree margin.
11. Compute the exact pairwise switching equations in failure odds
    for $r=6,9$ and study their dependence on $b$.
12. Look for an intermediate maximizer among the other Petersen
    placements by certifying or refuting dominance by two candidates.
13. Check the exceptional $b=1$ cases $r=5,7$ over the whole probability
    interval using exact arithmetic.
14. Check published theorem scopes for edge excess five and cycle rank
    six, including any known nonexistence classes.
15. Reconcile the small-failure objective with the long-chain choices
    and separation criteria of Brand and coauthors.
16. Try to falsify stronger positive claims with unbalanced Petersen
    lengths near the balanced optima, using a bounded search.
17. Check the outer remainders $r\le4$ and $r\ge11$ analytically by
    comparing matchings and their complements at four failures.
18. Test the weighted deletion identity directly on a non-Petersen
    subdivision and on a graph with a two-edge cut.
19. Audit the quantifiers in the endpoint argument and give explicit
    bounds for small and large failure probabilities.
20. Check the uniqueness step for a cubic core of girth at least five
    and the symmetry needed to interpret a winning placement orbit.

## Evidence standard

Keep all counts integral. To certify a polynomial inequality on integer
$b\ge B$, first expand the difference in $b-B$. Mixed signs need a
separate argument. To establish a crossing, compare reliability in the
odds $p/(1-p)$ and account for every other competitor in the family
under discussion. Record assumptions, counterexamples and exact replay
commands. Separate prior theorems, proof arguments, finite enumerations
and exploratory tests. No priority claim follows from a literature search.
