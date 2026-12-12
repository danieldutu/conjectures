# Where the three questions fit

These are deliberately narrow questions we formulated from existing research. The broader problems are established in the literature. The merit of each extension depends on the proof, its novelty, and how far the method travels. All three initial drafts are unrefereed.

## Scheduling · Algorithms and operations research

A schedule for recurring jobs must respect the longest allowed gap for each job. A safe rule for shortening large deadlines makes an infinite range of inputs finite. The danger is real even on six tasks. [The known counterexample](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) changes from schedulable to impossible when one deadline is reduced from 36 to 35.

Our [scheduling draft](../output/pdf/pinwheel.pdf) proposes a complete test for one prefix. For instance, the tail $(20,24,36)$ is feasible because it dominates $(20,22,36)$. Tightening it to $(20,24,35)$ misses all three minima. The immediate use is a small, auditable set of scheduling test cases. The harder question is whether 36 suffices for **every** feasible six-task instance. The two-state reduction depends on the prefix and does not settle that question.

## Deletion codes · Coding and information theory

In a deletion channel the receiver loses a symbol without learning its position. [No's paper](https://doi.org/10.3390/e21121202) develops upper bounds for the size of binary codes that can correct such an error. [Park's preprint](https://doi.org/10.5281/zenodo.24507371) obtains an exact bound under a particular position-sum restriction.

Our [coding draft](../output/pdf/deletion.pdf) increases the allowed sum by one. The restriction is substantial. At length 20 it admits only 751 of the 1,048,576 binary words. The exact search selects 119 mutually compatible messages from those 751. The mathematical value would be a reusable obstruction to packing more messages, especially if it extends to a sequence of cutoffs. The result gives no new capacity bound for an unrestricted communications channel.

## Network reliability · Graph theory and applied probability

When links fail rarely, the smallest sets of failures that disconnect the network decide the comparison. When almost all fail, the number of spanning trees decides a strict comparison. [Brand et al.](https://arxiv.org/abs/2603.01256) study these objectives for sparse graphs, and [Romero and Safe](https://doi.org/10.1016/j.dam.2025.10.028) study nonexistence of uniformly best graphs.

Our [network draft](../output/pdf/petersen.pdf) gives conflict examples at both endpoints. With seven longer paths at base length one the four-failure leader loses by one spanning tree. With six or nine longer paths, a rival wins the spanning-tree comparison at every base length. It matters whether this conflict survives a change of topology. A theorem excluding a uniformly best graph across an entire class would answer a broader design question. The model still assumes independent, equally likely link failures and gives no deployment recommendation for a particular network.
