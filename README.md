![Conjectures — A notebook in discrete mathematics](figures/cover.svg)

[Working papers](papers/) · [Initial questions](RESEARCH.md) · [60 follow-up investigations](plans/) · [Why these questions?](notes/significance.md) · [Prior work](notes/prior-art.md) · [How to review](CONTRIBUTING.md) · [Citation](CITATION.cff)

# Mathematical research notes and preprints

**[The sharp deadline cap for seven pinwheel tasks](https://arxiv.org/abs/2612.27613)** · [arXiv PDF](https://arxiv.org/pdf/2612.27613) · [Lean 4 proof](extensions/pinwheel/cap81/lean/) · [Earlier preprints](#follow-up-working-papers)

## Three new research questions · 18 seconds

[![An animated introduction to progression-free sets, sparse signals and stable roommates](presentation/three-results/preview.gif)](presentation/three-results/)

[Watch in HD](https://raw.githubusercontent.com/danieldutu/conjectures/main/presentation/three-results/three-results.mp4) · [Read the examples and prior work](presentation/three-results/) · [Reproduce the checks](presentation/three-results/check.py)

These three unrefereed preprints disclose substantial AI assistance. Each Zenodo record includes the PDF, LaTeX source and Lean 4 verification files.

| Preprint | Zenodo DOI | Worked example |
|---|---|---|
| [Progression-free sets modulo four with exponential rate above three](https://zenodo.org/records/25424045) | [10.5281/zenodo.25424045](https://doi.org/10.5281/zenodo.25424045) | [Modulo four](presentation/three-results/README.md#modulo-four) |
| [One missing site in sparse periodic phase retrieval](https://zenodo.org/records/25424061) | [10.5281/zenodo.25424061](https://doi.org/10.5281/zenodo.25424061) | [Phase retrieval](presentation/three-results/README.md#phase-retrieval) |
| [Counting pairs of stable roommate matchings in the symmetric marriage market](https://zenodo.org/records/25424071) | [10.5281/zenodo.25424071](https://doi.org/10.5281/zenodo.25424071) | [Stable roommates](presentation/three-results/README.md#stable-roommates) |

## Follow-up working papers

These unrefereed drafts include code and finite certificates. AI systems proposed arguments, drafted proofs and text, wrote code and assisted with verification. No external peer review or priority determination is claimed.

| Paper | Scope | Reproduction |
|---|---|---|
| [Seven pinwheel tasks](output/pdf/cap81.pdf) · [arXiv:2612.27613](https://arxiv.org/abs/2612.27613) · [DOI](https://doi.org/10.5281/zenodo.25228493) | Sharp uniform cap 81 and the sole exception family for each cap from 72 through 80 | [Schedules and exclusions](extensions/pinwheel/cap81/) · [Lean proof](extensions/pinwheel/cap81/lean/) |
| [Eighth deletion cutoff](output/pdf/eighth.pdf) · [DOI](https://doi.org/10.5281/zenodo.25229260) | Maximum size for the position-sum restriction at length *n* ≥ 7 | [Finite scans and invariant](extensions/deletion/eighth/) · [Lean proof](extensions/deletion/eighth/lean/) |
| [Spanning trees](output/pdf/classification.pdf) · [DOI](https://doi.org/10.5281/zenodo.25229417) | Proposed uniqueness for *m* = *n* + 5 ≥ 15 and a conditional reliability classification from 30 links | [Reduction and comparisons](extensions/petersen/classification/) |
| [Weighted seven-cycle walks](output/pdf/three.pdf) · [DOI](https://doi.org/10.5281/zenodo.25229518) | A bound for length three only. The capacity question remains open. | [Fourier bounds and enumeration](extensions/seven/three/) |

[Reuse terms](FOLLOWUP-LICENSE.md) for the four follow-ups are CC BY 4.0 for text and data and MIT for code.

## Initial results

Two proposed proofs, one counterexample and an [open question about the seven-cycle](seven/). These are **unrefereed research notes**. The computations use only Python’s standard library. The arguments have no formal verification, and the [literature screen](notes/prior-art.md) leaves priority open.

**[Download the interactive presentation](https://raw.githubusercontent.com/danieldutu/conjectures/main/presentation/index.html)** · [How to open it and check each example](presentation/)

The original questions and PDFs below describe the first stage of the project. The [research update](presentation/README.md) covers the six-task deadline cap, a seven-task family, two further deletion limits, positive Petersen subdivisions and conditional blocks for the seven-cycle. It separates the reproducible results from the larger network argument still in preparation.

## 01 · Can six recurring tasks live with a 36-slot limit?

One task runs per slot. The first three tasks must recur within 3, 4 and 5 slots. If the remaining three deadlines allow a schedule, can we shorten every deadline above 36 to 36?

**Proposed answer — yes.** In fact, a sorted tail is feasible exactly when it is at least **(14, 28, 28)**, **(20, 22, 36)** or **(22, 22, 22)** coordinate by coordinate. Just two states of the first three tasks explain this boundary.

![Schedule of length 36 with one occupied square per slot](figures/schedule.svg)

*Figure 1.* Read columns from left to right and repeat. Each row gives the task and its largest gap. The middle triple is the [known sharp example](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample). Our proposed classification lets all three deadlines vary.

[Paper (PDF)](output/pdf/pinwheel.pdf) · [Read the argument](notes/pinwheel-proof.md) · [Check the frontier](checks/frontier.py) · [Inspect the search](pinwheel/) · [Four two-state prefixes](extensions/pinwheel/)

## 02 · Can one more word survive a deletion?

Number the bits from the left, starting at one. Keep only the words whose ones occupy positions summing to at most *n* + 4. A receiver who loses one bit should still know which word was sent.

**Proposed maximum** — *q*(*n* + 4) − 3 for every *n* ≥ 4, where *q* counts partitions into distinct parts. We extend [Park’s argument at *n* + 3](https://doi.org/10.5281/zenodo.24507371) by showing that an extra word would force two messages to share a deletion output.

![The deletion outputs of 0000, 1100 and 1011 are disjoint](figures/deletion.svg)

*Figure 2.* At length four these three words give six distinct received strings. Each identifies a unique original message. The exact packing search matches the formula for every length from 4 through 20.

[Paper (PDF)](output/pdf/deletion.pdf) · [Read the argument](notes/cutoff-proof.md) · [Test the obstruction](checks/cutoff.py) · [Inspect the exact search](deletion/) · [Equality and the fifth cutoff](extensions/deletion/)

## 03 · Can one network layout win at every failure count?

Replace the 15 edges of a Petersen graph with paths. Each path gets *b* links, and *r* paths get one extra link. Can we choose those *r* paths once and maximize the number of ways the network stays connected after exactly *k* failures, for **every** *b* and *k*?

**Counterexample.** The conjecture fails for *r* = 5, 6, 7, or 9. For 5 and 7 the conflict disappears at *b* = 2. For 6 and 9 it persists at every base length.

![Two layouts with seven longer paths differ by one spanning tree](figures/placements.svg)

*Figure 3.* With seven longer paths and *b* = 1, the best layout for four failures loses by a single spanning tree at six failures.

[Paper (PDF)](output/pdf/petersen.pdf) · [Read the classification](petersen/) · [Compare prior candidates](notes/petersen-prior.md) · [Check all labelled placements](checks/petersen.py) · [Beyond the Petersen core](extensions/petersen/)

## 04 · How many messages can a seven-position dial carry?

The receiver can confuse neighboring settings, including 6 and 0. For every pair of messages there must be at least one position where they are two or more clicks apart. The maximum growth rate of such a code is the Shannon capacity of the seven-cycle.

**Open.** We propose a bound on sixteen weighted steps between messages. A proof for all lengths would lower [the upper bound from 1979](https://doi.org/10.1109/TIT.1979.1055985) from about 3.317667 to below 3.313. We have an argument for a restricted family in every dimension and exact checks in dimensions one and two.

![Two-coordinate seven-cycle code with ten marked pairs](figures/seven.svg)

*Figure 4.* Each dot is a two-symbol message. Opposite sides wrap around. These ten words give a higher score than any product of two one-symbol codes. They still satisfy the proposed bound.

[Paper (PDF)](output/pdf/seven.pdf) · [Read the conjecture and partial result](seven/) · [Check the finite cases](seven/check.py)

## Reproduce the results

From the repository root with Python 3.9 or newer, run

```sh
python3 -B verify.py
```

For the full negative scheduling certificates and a fresh search, run `python3 -B verify.py --full`. No package install or network connection is required.

The project was initiated by [@danieldutu](https://github.com/danieldutu) with [AI assistance](CONTRIBUTING.md). The practice of documenting each claim and its checks separately was inspired by [Cinna Davis’s collection](https://github.com/1337isnot1337/solved-conjectures). Corrections, earlier references and independent reviews are welcome.
