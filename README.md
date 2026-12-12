![Conjectures — A notebook in discrete mathematics](figures/cover.svg)

[Working papers](papers/) · [Initial questions](RESEARCH.md) · [60 follow-up investigations](plans/) · [Why these questions?](notes/significance.md) · [Prior work](notes/prior-art.md) · [How to review](CONTRIBUTING.md) · [Citation](CITATION.cff)

# Three conjectures in discrete mathematics

Two proposed proofs and one counterexample. These are **unrefereed research notes**. The computations use only Python’s standard library. The arguments have no formal verification, and the [literature screen](notes/prior-art.md) leaves priority open.

## 01 · Can six recurring tasks live with a 36-slot limit?

One task runs per slot. The first three tasks must recur within 3, 4 and 5 slots. If the remaining three deadlines allow a schedule, can we shorten every deadline above 36 to 36?

**Proposed answer — yes.** In fact, a sorted tail is feasible exactly when it is at least **(14, 28, 28)**, **(20, 22, 36)** or **(22, 22, 22)** coordinate by coordinate. Just two states of the first three tasks explain this boundary.

![Schedule of length 36 with one occupied square per slot](figures/schedule.svg)

*Figure 1.* Read columns from left to right and repeat. Each row gives the task and its largest gap. The middle triple is the [known sharp example](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample). Our proposed classification lets all three deadlines vary.

[Paper (PDF)](output/pdf/pinwheel.pdf) · [Read the argument](notes/pinwheel-proof.md) · [Check the frontier](checks/frontier.py) · [Inspect the search](pinwheel/)

## 02 · Can one more word survive a deletion?

Number the bits from the left, starting at one. Keep only the words whose ones occupy positions summing to at most $n+4$. A receiver who loses one bit should still know which word was sent.

**Proposed maximum — $q(n+4)-3$** for every $n\ge4$, where $q$ counts partitions into distinct parts. We extend [Park’s argument at $n+3$](https://doi.org/10.5281/zenodo.24507371) by showing that an extra word would force two messages to share a deletion output.

![The deletion outputs of 0000, 1100 and 1011 are disjoint](figures/deletion.svg)

*Figure 2.* At length four these three words give six distinct received strings. Each identifies a unique original message. The exact packing search matches the formula for every length from 4 through 20.

[Paper (PDF)](output/pdf/deletion.pdf) · [Read the argument](notes/cutoff-proof.md) · [Test the obstruction](checks/cutoff.py) · [Inspect the exact search](deletion/)

## 03 · Can one network layout win at every failure count?

Replace the 15 edges of a Petersen graph with paths. Each path gets $b$ links, and $r$ paths get one extra link. Can we choose those $r$ paths once and maximize the number of ways the network stays connected after exactly $k$ failures, for **every** $b$ and $k$?

**Counterexample.** The conjecture fails for $r=5,6,7,9$. For 5 and 7 the conflict disappears at $b=2$. For 6 and 9 it persists at every base length.

![Two layouts with seven longer paths differ by one spanning tree](figures/placements.svg)

*Figure 3.* With seven longer paths and $b=1$, the best layout for four failures loses by a single spanning tree at six failures.

[Paper (PDF)](output/pdf/petersen.pdf) · [Read the classification](petersen/) · [Compare prior candidates](notes/petersen-prior.md) · [Check all labelled placements](checks/petersen.py)

## Reproduce the results

From the repository root with Python 3.9 or newer, run

```sh
python3 -B verify.py
```

For the full negative scheduling certificates and a fresh search, run `python3 -B verify.py --full`. No package install or network connection is required.

The project was initiated by [@danieldutu](https://github.com/danieldutu) with [AI assistance](CONTRIBUTING.md). The practice of documenting each claim and its checks separately was inspired by [Cinna Davis’s collection](https://github.com/1337isnot1337/solved-conjectures). Corrections, earlier references and independent reviews are welcome.
