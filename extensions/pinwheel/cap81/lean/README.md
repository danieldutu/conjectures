# Seven-task pinwheel scheduling in Lean 4

Formal companion to Daniel Dutu, [The sharp deadline cap for seven pinwheel tasks](https://doi.org/10.5281/zenodo.25228493). The preprint is unrefereed. This formalization was developed with OpenAI GPT-6.3 Astra. It uses the preprint's schedule data and exclusion witnesses.

## Statements

[Pinwheel.lean](Pinwheel.lean) defines a schedule as a function from natural-number slots to seven labelled jobs. For every start time and every job, a slot serving that job must occur within the next prescribed number of slots, including the start. There is no periodicity hypothesis. A zero deadline is automatically infeasible. Clipping replaces every deadline by its minimum with the cap.

[Theorem.lean](Theorem.lean) proves two results for arbitrary label order.

* **Pinwheel.universal**. Clipping preserves feasibility for every seven-job instance if and only if the cap is at least 81.
* **Pinwheel.unique_family**. For each integer cap from 72 through 80, a feasible instance becomes infeasible exactly when its deadlines are a permutation of (3, 5, 7, 7, 17, 53, g) with g ≥ 81.

The proofs include the boundary schedule, exclusion at 80, the infinite-domain reduction, and invariance under relabelling. The development concerns a single machine with one job per slot. If idle slots are allowed, they may always be filled by any job.

## Reproduce

Use the official Lean 4.24.0 release and Python 3.9 or later. No Mathlib or external Python packages are needed. From this directory run

```sh
python3 -B verify.py
```

The runner uses a fresh temporary directory. It reads the three JSON files and lower.py in the parent directory. It regenerates hints, checks all four Lean modules with warnings treated as errors, and prints the axiom dependencies of the final results. Allow a few minutes. The large intermediate tables and compiled modules are temporary.

## What the proof checks

1. **Exclusions.** [Pinwheel.lean](Pinwheel.lean) proves the soundness of a finite ranking graph. After a service of the seventh job, the initial row is no older than the real ages. For every legal move, a checked successor is again no older. Ranks cannot increase and must decrease on every seventh-job service. Each finite deadline forces another such service, so an infinite feasible schedule would force an impossible descent. The same proof handles the 379 prefix exclusions and the full seven-job exclusion at 80.
2. **Positive witnesses.** [Cover.lean](Cover.lean) checks every job at every cyclic offset, then proves that the repeated word meets every window on the infinite timeline.
3. **Coverage.** A binary tree partitions the first six sorted deadlines truncated at 81. Lean checks both branches at each split. A leaf either supplies a schedule at cap 72, excludes the original instance even with arbitrarily long remaining deadlines, or forces the exact exceptional prefix. This single stronger check handles all intermediate caps. If the largest deadline is below 72, clipping at 72 does nothing.
4. **Finite data.** [Data.lean](Data.lean) checks 408 words, 380 graphs with 1,307,323 rows, and a tree generated with 12,955 nodes. [generate.py](generate.py) expands tied coordinates, supplies successor indices, and builds the tree. Python supplies hints only. Soundness does not depend on the search, reported counts, or the correctness of the generator. Lean checks the decoded objects, including the precise boundary deadlines.
5. **Assembly.** [Theorem.lean](Theorem.lean) derives the exact threshold and exception family, then uses a sorted permutation of job labels to remove the ordering assumption.

## Trust boundary

The general implications are proved in Lean. Four finite computations use `native_decide`, which trusts Lean's compiler and runtime. The reported dependencies include `Lean.ofReduceBool` and `Lean.trustCompiler` in addition to `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted proofs or custom mathematical axioms. This is a compiler-assisted formal verification, not a kernel-only computation or an independent peer review.

The [paper and prior work](../README.md) credit Gąsieniec, Smith and Wild and the earlier six-task example from MathIsEvenEasier. The Lean proof does not assume any smaller-task cap theorem.

Code in this directory is released under the MIT license in [the project terms](../../../../FOLLOWUP-LICENSE.md). Text and data are CC BY 4.0.
