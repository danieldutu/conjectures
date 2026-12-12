# Beyond the fourth position-sum cutoff

The [proposed proof](../notes/cutoff-proof.md) gives a target of
$q(n+4)-3$ for binary single-deletion codes of length $n\ge4$ with
position sum at most $m=n+4$. Here $q$ counts distinct-part partitions.
The [original question](../RESEARCH.md) asks which codes attain the
target. The extension groups come from
[No](https://doi.org/10.3390/e21121202) and the use of low weights follows
[Park](https://doi.org/10.5281/zenodo.24507371) at the third cutoff.
This plan lists tests and open questions. It makes no priority claim.

A normalized code contains the zero word. At the target size the
groups $(1,n+3)$ and $(2,n+2)$ are absent and exactly one other group
is missing. A main goal is to locate this third hole, including the
possibility of a hole among the triples with smallest part 1.

## Twenty investigations

1. Audit padding, singleton replacement and the group of zero. Determine
   whether every maximum family can be normalized without losing size.
2. Derive and check the complete pair-group transition rules, with
   special attention to the last group in each parity.
3. Try to break the first-two-triple obstruction. Enumerate legal
   representatives and exhibit every claimed common output at small lengths.
4. Audit the even-length counting step, especially the spare singleton
   and adjacent pair at lengths four and six.
5. Test the proof's local obstruction by searching only the required
   pair and triple groups for a simultaneous transversal.
6. Count all normalized codes at the target for small lengths and
   tabulate their missing groups, with an explicit stopping rule.
7. Independently enumerate short codes before normalization using
   longest common subsequences. Record the zero and singleton split.
8. Deduce necessary locations for a hole by removing unused hypotheses
   from the two parity arguments.
9. Analyze a missing pair group by splitting the forced sequence on
   either side. Seek further restrictions on its index.
10. Analyze a missing triple group when every pair group is filled.
    Determine whether a switch in the pair choices can be realized.
11. Construct nonstandard target-size codes by a single exchange with
    the top layer. Prove any uniform construction directly from outputs.
12. Classify singleton substitutions for zero in the standard code
    using all output sums, including the low-weight exceptions.
13. Look for simultaneous independent exchanges and a resulting
    lower bound on the number of maximum families.
14. Derive a construction at the fifth cutoff $n+5$ and compute the
    exact number of excluded partitions, stating the range of validity.
15. Solve the fifth cutoff at short lengths by bounded exact search.
    Preserve witnesses, branch bounds and any unfinished lengths.
16. Test a possible fifth-cutoff upper bound by retaining only the
    low-weight groups. Identify where this relaxation loses information.
17. Check the version and scope of Park's result and search for overlap
    with fourth-cutoff equality or the fifth cutoff.
18. Build an independent direct verifier for claimed holes and example
    codes. Include deliberately corrupted examples.
19. Determine which below-layer words individually block no top word.
    Use this to characterize codes retaining the entire top layer.
20. Work through a short nonstandard equality example by hand. Show the
    group labels and the distinct deletion outputs in reader-checkable form.

## Evidence standard

Separate constructions, necessary conditions and exhaustive classifications.
Use portable Python 3.9+ standard-library commands for retained finite
checks. State exactly what was counted, including any normalization,
range and stopping conditions. A partial search can give a witness but
cannot certify absence. Cross-check selected tables by a different
representation, and label all mathematical arguments as unrefereed.
