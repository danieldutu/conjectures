# Eighth cutoff in Lean 4

[Packing.optimal](Optimal.lean) proves the exact maximum **q(n+8) − 14 for every n ≥ 7** under the position-sum restriction in [the preprint](../README.md). [Packing.exactDeficit](Optimal.lean) also proves the addition form. The explicit code has size exactly fourteen below q(n+8), and every legal code has at most that size.

## Replay

Run the following command from the repository root with Python 3.9 or later and Lean 4.24.0 on PATH.

```sh
python3 -B extensions/verify_lean.py deletion
```

The driver builds in a fresh directory with warnings treated as errors. It requires only the Lean distribution and the checked-in source files. The final axiom reports include the standard Lean principles `propext`, `Classical.choice`, and `Quot.sound`, plus `Lean.ofReduceBool` and `Lean.trustCompiler` for the finite computations using `native_decide`. There are no proof placeholders or additional mathematical axioms. The Python scripts that discovered the certificates are outside the trusted proof.

## Statement and construction

[Legal](Upper.lean) requires each binary word to have length n and sum of occupied one-based positions at most n+8. The words must have pairwise disjoint sets of outputs after deleting one bit. [Construction.lean](Construction.lean) defines q(m) by counting length-m bit strings of position sum m. Their occupied positions encode partitions of m into distinct positive parts. The theorem concerns this restricted maximum only. It leaves uniqueness and unrestricted codes outside its scope.

[Packing.construction](Bounds.lean) proves legality and the size of the explicit code for all n ≥ 7 without native computation. The code combines the zero word, the entire sum-(n+8) layer and four specified sum-7 words. [Packing.exactFinite](Bounds.lean) proves optimality for lengths 7 through 15. The respective maxima are 13, 18, 24, 32, 40, 50, 62, 75 and 90.

## Finite proof

[Upper.lean](Upper.lean) maps a code to a packing of bit masks. Each bit records membership of one output in a deletion ball. Disjoint balls give disjoint masks even if the dictionary omits outputs. [Finite.lean](Finite.lean) checks that every allowed word is represented and every group is a clique of conflicting masks. [Packing.lean](Packing.lean) proves that a packing must skip a chosen clique or take one member and drop every conflicting option. It also proves the bound of one per remaining clique used to terminate the search.

[Groups.lean](Groups.lean) supplies grouping hints. They can be regenerated with `python3 -B hints.py` from this folder, but regeneration is unnecessary for verification. The checker verifies the groups directly against binary words. It does not need the padding and extension argument used to find the groups.

## Upper bound from length 16 onward

1. **Counting unused labels.** [Injection.lean](Injection.lean) and [Selection.lean](Selection.lean) pad words and associate them with parents of sum n+8. Seven exceptional parents together can account for at most one word. If a legal code beat the construction, every list of distinct eligible parent labels would have at most seven unused labels.
2. **Checking the finite certificate.** [Scan.lean](Scan.lean) computes choices by deleting individual bits from the representative parents. [Replay.lean](Replay.lean) verifies entry into a set of 606 states, closure under one more column, and empty exits for both parities. The state records a skip count and a mask of reserved outputs. [ScanProof.lean](ScanProof.lean) and [Trace.lean](Trace.lean) prove that a legal selection can be followed by the checker. Forgetting outputs and replacing a state by one with fewer skips and a subset of its reservations can only relax the constraints.
3. **Transport.** [Pump.lean](Pump.lean) proves that a block of zeros can be inserted at a cut followed by two zeros. A selected word for the longer label has a representative for the shorter one, and every deletion output of that representative lifts to an actual output. This direction suffices to preserve collisions. [Stretch.lean](Stretch.lean), [Stages.lean](Stages.lean) and [Cases.lean](Cases.lean) control position sums, eligible labels and distinctness. [Boundary.lean](Boundary.lean) proves that the reserved outputs agree when the coordinates change.
4. **Induction.** [Optimal.lean](Optimal.lean) writes n = 16 + 2a + d with d equal to 0 or 1. Starting with the entry scan, it applies the repeating step a times. Each step uses fresh labels, distinguished by how many occupied positions lie beyond the cut. The parity exit would then have a surviving state, contradicting the checked empty exit.

[ScanData.lean](ScanData.lean) contains untrusted hints. To reproduce it, run `python3 -B scan_data.py` from this folder and compare standard output with the file. The proof checks the properties it needs directly, including the boundary transformations. A missing reserved output would weaken the test, so dictionary completeness is unnecessary.

See the [preprint](../README.md) for prior work. AI-assisted formalization, unrefereed.
