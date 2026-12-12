# Where the questions came from

Literature screen · 12 December 2026

We looked for a tractable change in the quantifiers of an existing result. A good test was whether an outsider could audit a negative answer without trusting the search algorithm. Each question here is a project proposal. The search below found no matching statement in the material inspected. It cannot establish priority.

## Reading the Davis collection

We read the [catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/CONTENTS.md), [verification guide](https://github.com/1337isnot1337/solved-conjectures/blob/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/docs/verification.md) and [Lean status](https://github.com/1337isnot1337/solved-conjectures/blob/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/docs/lean-status.md) as a map of what Cinna Davis, GPT-6.2 Astra and contributors report. We did not revalidate their mathematics.

The [ranked table](https://github.com/1337isnot1337/solved-conjectures/blob/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/README.md) contains 206 status markers on rows beginning with `| **`. We counted 81 marked complete in Lean, 8 partial with computer assistance, 27 other partial and 90 with no Lean verification. These count editorial entries. Several entries can concern one problem. The [order 2396 Hadamard work](https://github.com/1337isnot1337/solved-conjectures/tree/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/results/hadamard-2396) illustrates why the scope matters. Proving restrictions on a possible construction leaves existence open. The [Chow priority audit](https://github.com/1337isnot1337/solved-conjectures/blob/8b9b4119de0c37e8c9ba796abcba3d46a1f369ea/results/chow-conjecture/NOVELTY.md) distinguishes a strict strengthening from an earlier weak interlacing consequence. We follow that practice by spelling out exactly what changed.

We screened those four documents and the file names on the [research branch snapshot](https://github.com/1337isnot1337/solved-conjectures/tree/405abedde143c524d94216e07a70a7ae2ef85989) for pinwheel, Varshamov, Tenengolts, single-deletion, all-terminal reliability and related terms. GitHub issue and pull request searches included “pinwheel”, “Tenengolts”, “Petersen subdivisions” and “all-terminal reliability”. No relevant overlap surfaced. A filename or keyword screen can miss different terminology, recent work and unpublished results.

## 01 · Which deadlines can safely be shortened?

[The density threshold](https://arxiv.org/abs/2606.27104) addresses a sufficient condition for feasibility. [The six-task counterexample](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) rules out a different proposal, a universal cap of 32 for six tasks. Its authors establish the exact threshold 36 for a **fixed** five-task prefix. Those two questions are poor targets for a new search.

[Gąsieniec, Smith and Wild](https://arxiv.org/abs/2111.01784) compute the full minimal feasible sets through five tasks and density-restricted sets beyond that. We keep only the first three periods fixed and vary **all three** remaining periods. Is clipping at 36 always safe on this entire slice? An affirmative result would justify a finite preprocessing rule here. A single failure would raise the necessary universal six-task cap. Neither direction alone gives a general scheduling algorithm.

Search terms included “pinwheel kernel conjecture”, “six-task”, “36”, “3,4,5”, “universal cap” and “Pareto surface”. We also checked Zenodo records under “pinwheel scheduling”. Exact searches for the two outer triples of our proposed frontier, prefixed with 3, 4, 5, returned no matches. Real-valued periods and finite-horizon variants have different feasibility rules.

## 02 · How many messages survive a deletion?

[No (2019)](https://doi.org/10.3390/e21121202) studies upper bounds for binary deletion codes. [Park's first-cutoff classification](https://doi.org/10.5281/zenodo.24506684) and [his November 2026 preprint](https://doi.org/10.5281/zenodo.24507371) are the nearest results we found. The latter gives $q(n+3)-2$ for the cutoff $n+3$, with $q$ counting distinct-part partitions. We checked the sign and range in the manuscript because a secondary index gives inconsistent summaries.

At $n+4$ the support $\{1,2\}$ can join the zero word and the top layer. Padding by one zero and applying Park bounds the optimum within one word of this construction. The question is whether any code closes that gap. This is a restricted packing problem. It leaves unrestricted Varshamov–Tenengolts optimality open.

We searched “position sum”, “cutoff”, “single-deletion”, “n+4”, “Jongseo Park” and variants on the web and Zenodo. [Park's exchange paper](https://doi.org/10.5281/zenodo.24513633) uses a different restriction on the covered outputs.

## 03 · Which links should be longer?

[Romero and Safe's study of least corank](https://doi.org/10.1016/j.dam.2025.10.028) and [Brand, Cohen, Haber and Barzel](https://arxiv.org/abs/2603.01256) motivate the distinction between optimizing near zero failure probability and across the full interval. The Petersen graph itself already has a [reliability literature](https://pmu.uy/pmu17/pmu17-0231.pdf).

Section 5.5 of the Brand et al. preprint links a [database of marked configurations](https://github.com/RotemBrand/cubics_db/tree/b6143fb69b74a2a5e5e2bfeb0970ea7be2cd0f54). It gives candidates using asymptotic cut coefficients and a separation criterion. We take no credit for identifying those placements.

Fix the Petersen core, use two consecutive path lengths and ask for one placement for each remainder that wins **separately for every failure count and every base length**. This criterion implies a uniform probability comparison within that family. A failure of the criterion need not reverse a probability comparison. Real networks can have correlated failures or heterogeneous link reliabilities outside this model.

Searches combined “Petersen”, “corank 6”, “n+5”, “chains”, “balanced subdivisions”, “uniformly most reliable” and “all-terminal”. Older papers that catalogue subdivisions without naming the core in their abstracts remain a priority risk.

## Corrections

Please provide a theorem number, version and a map between definitions when reporting overlap. A proof in a larger class can settle a question even when it uses different terminology. In that case the result here should be credited as a reproduction or a consequence.
