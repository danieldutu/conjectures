# Sixty follow-up investigations

These are the work plans for the second round. The [first-round papers](../papers/) give the statements under review. Entries in a plan describe work to be checked. Inclusion here does not give a result any verification status.

| Area | Main question | Assignments |
|---|---|---:|
| [Pinwheel scheduling](pinwheel.md) | Which deadline triples allow exactly two recurrent states after a free slot? | 20 |
| [Deletion coding](deletion.md) | Which codes attain the fourth-cutoff bound, and what happens at the next cutoff? | 20 |
| [Network reliability](petersen.md) | Do the endpoint obstructions persist when the graph core can change? | 20 |

## Results under review

The [scheduling follow-up](../extensions/pinwheel/) proposes a classification of all three-task prefixes with exactly two recurrent states after a free slot. It includes [minimum cycle lengths and counts](../extensions/pinwheel/cycles.md) and a [conditional two-cost result](../extensions/pinwheel/weighted.md). The latter has a regime whose realization by a scheduling instance remains open.

The [coding follow-up](../extensions/deletion/) proposes a classification at the fourth cutoff and an exact size at the fifth. The [finite-state argument](../extensions/deletion/finite-lemma.md) uses induction to pass from the computation to unbounded lengths. The proposed classification at the fifth cutoff remains open.

The [network follow-up](../extensions/petersen/) extends the endpoint argument to connected simple graphs and gives switching thresholds for balanced subdivisions of all 19 cubic cores. [Romero](https://doi.org/10.1002/net.70022) previously established one entire family of the nonexistence cases.

The plans separate attempts to break the arguments from searches for extensions. Computational claims need a reproducible procedure with explicit ranges. A versioned prior result takes precedence over a rediscovery. See [the review guide](../CONTRIBUTING.md) to report either kind of correction.
