# Four questions in discrete mathematics

[Download the presentation](https://raw.githubusercontent.com/danieldutu/conjectures/main/presentation/index.html) by saving the link as `four-questions.html`. Open the file in a browser. The four examples run offline. Choose a topic. Start with the example, then read the question and our work. Use the buttons or the left and right arrow keys to advance one step at a time. The paper links require a connection.

These are unrefereed working notes. The [original papers](../papers/) predate the extensions below. The calculations and the review were internal. We have not checked priority for these extensions. We welcome corrections and independent reproductions.

## Petersen

**Compare three failures with six.** Layout A stays connected in two more cases with three broken links. Layout B stays connected in 655 more cases with six broken links.

**Try failure probabilities of 24% and 25%.** Both networks have 31 points and 36 links. The difference in their probabilities of staying connected changes sign. In the [published edge order](../petersen/README.md), the two masks are 683 and 603. A set bit marks a path with three links. Every other path has two. Both layouts use the Petersen graph.

For $k$ failed links, count the sets of failures that leave all nodes connected. For $k=0$ through $6$, the counts are

| Layout | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 1 | 36 | 603 | 6102 | 40207 | 169006 | 369645 |
| B | 1 | 36 | 603 | 6100 | 40179 | 168894 | 370300 |

Multiply each count by $p^k(1-p)^{36-k}$ and add the seven terms. More than six failures leave fewer than 30 links, so connection is impossible. The sign of the difference for $0<p<1$ is the sign of $2+28x+112x^2-655x^3$ for $x=p/(1-p)$. It changes exactly once by the single sign change of its coefficients and the opposite endpoint signs.

**Reproducible scope.** The [balanced comparison](../extensions/petersen/) credits Brand, Cohen, Haber and Barzel for the earlier candidates and Romero for the remainder-nine obstruction. A [further enumeration](../extensions/petersen/positive.md) covers positive Petersen path lengths at 15 through 29 links. Its 881,817 evaluations account for 77,525,993 labelled unbalanced assignments.

**Draft argument, full write-up pending.** For connected simple graphs with $m=n+5$ links and $m\ge30$, we conjecture that balanced Petersen subdivisions give every optimum up to relabelling. For remainders 6 and 9 upon dividing $m$ by 15, two layouts would tie at one probability and exchange the lead. The other 13 remainders would have one winner throughout $0<p<1$. The threshold is sufficient in the draft and is not claimed sharp. This release does not certify the comparison against all graphs. Checking two layouts alone cannot exclude a third.

## Pinwheel

**Change the last deadline from 36 to 35.** The [known example](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) supplies the lower bound. Our proposed [six-task proof](../extensions/pinwheel/cap36/) gives the matching upper bound for every six-task list. It covers 658,008 sorted prefixes with 76 repeating words and 69 exclusions. Two programs check the same certificate by different methods.

The [seven-task result](../extensions/pinwheel/seven.md) requires the three shortest deadlines to be 3, 4 and 5. The remaining four have eleven minimal feasible choices. A deadline of 72 is necessary in one row. The number 72 limits deadlines, not the length of a repeating schedule.

## Deletion

**Delete any bit from any of three messages.** At length four with a position sum at most eight, the messages 0000, 1100 and 1011 have disjoint outputs. The demo shows why they work. Adding 1000 creates two ambiguous results. Both 0000 and 1000 can produce 000. Both 1100 and 1000 can produce 100. The [fourth-cutoff proof](../notes/cutoff-proof.md) gives the upper bound.

Let $q(s)$ count partitions of $s$ into distinct positive parts. Building on [No](https://doi.org/10.3390/e21121202) and [Park](https://doi.org/10.5281/zenodo.24507371), the proposed maxima for limits $n+4,n+5,n+6,n+7$ are $q(n+t)$ minus 3, 5, 7 and 10 respectively, where $t$ is the added amount. The minimum lengths are 4, 4, 5 and 6. See the [first two limits](../extensions/deletion/), [sixth cutoff](../extensions/deletion/sixth.md) and [seventh cutoff](../extensions/deletion/seventh.md). The last two use a written induction and finite checks. The two seventh-cutoff implementations agree on all 1,347 states at the repeated step. The unrestricted problem remains open.

## Seven

**Switch between nine and ten messages.** A single use permits three choices. Two uses together allow ten messages. Select a message to see which digit distinguishes it from the others. The wraparound at 0 and 6 matters.

Our [weighted-walk conjecture](../seven/) is open. The [conditional-block argument](../extensions/seven/) proves it for a larger restricted class. Testing known codes leaves a gap to the proposed threshold. We have no improvement to [Lovász’s upper bound](https://doi.org/10.1109/TIT.1979.1055985).

## Verification

Run `python3 -B verify.py --full` from the repository root with Python 3.9 or later and assertions enabled. [The example checks](../checks/presentation.py) independently count the two networks’ connected outcomes and verify the schedule, deletion outputs and both sets of symbol pairs. No external service is required.
