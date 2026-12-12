# Pinwheel scheduling after a free slot

Follow-up to the [proposed six-task classification](../notes/pinwheel-proof.md) and [the first research question](../RESEARCH.md). The question here is which sorted integer triples admit exactly two recurrent age vectors just after a free slot. We also ask how much of the six-task argument depends on the specific transition costs for $(3,4,5)$.

Tasks retain their labels even when periods coincide. A **free slot** runs none of the three tasks. Call an age vector **recurrent** if it occurs immediately after a free slot on a legal periodic schedule. Count the vectors themselves, even if they occur on different cycles. Transition times include the destination free slot. A prefix can have no recurrent vectors even when it admits a schedule without free slots.

## Twenty investigations

| No. | Question or check | Expected evidence |
| --- | --- | --- |
| 01 | Does repetition of a post-slot vector suffice for periodicity, including schedules with an initial transient? | Prove the cycle criterion and identify the starting-age assumptions. |
| 02 | Are the four transition minima in the original proof exact? | Enumerate short prefix words directly, including the closing free slot, and record first witnesses. |
| 03 | Can a legal short/long pattern evade either local contradiction at $z=35$? | Exhaust the adjacent five-letter neighborhoods and their overlapping gap constraints. |
| 04 | Is there a six-task counterexample just below any frontier corner? | Test the four maximal rejections by a separate finite obstruction on tail histories. |
| 05 | Are the three displayed feasible cycles shortest at their respective deadlines? | Bound cycle lengths via necessary counts and possible tail walks. |
| 06 | How can all recurrent vectors be enumerated for a given prefix? | Implement a direct slot graph with a test for cycle membership. |
| 07 | Can we reconstruct the same set without a slot graph? | Implement a check using only words between consecutive free slots. |
| 08 | What changes for repeated periods, idle runs, unreachable starts or equality at deadlines? | Supply small adversarial regression cases with justified outcomes. |
| 09 | Which triples in a small box have zero, one or two vectors? | Supply a bounded census and flag minimal examples with at least three. |
| 10 | Does relaxing a period preserve every recurrent vector? | Prove or disprove monotonicity and give conditions for extending a finite census. |
| 11 | What restrictions follow when the first period is 2? | Derive the projection onto non-first tasks and locate impossible families. |
| 12 | How many vectors can occur along $(2,4,c)$? | Bound the possible ages at the free slot and give sharp witnesses. |
| 13 | How do odd deadlines affect $(2,5,c)$? | Analyze the first changes in the count by explicit schedules or forced windows. |
| 14 | What happens when $a=2$ and $b\ge6$? | Bound the exceptional region with coordinatewise minimal cycles. |
| 15 | How does $(3,3,c)$ behave? | Determine the small counts and a threshold beyond which three vectors persist. |
| 16 | Which triples with $a\ge3$ and $b\ge4$ could have exactly two vectors? | Cover the remaining region by witnesses and obstructions, including $(3,4,5)$. |
| 17 | Can the two-state proof be parameterized by its two distinct transition lengths? | Identify hypotheses for extending the lower bounds and test a borderline case. |
| 18 | How does a related prefix change the cost of consecutive free slots? | Derive a small transition table and one sharp consequence for appended tasks. |
| 19 | Which conclusions already follow from prior pinwheel work? | Compare definitions, theorem scope and known certificates using primary sources. |
| 20 | Can a reader check the proposed classification without trusting a search program? | Audit exceptional cases, boundary coverage and the distinction between labeled and quotient states. |

## Standards for reporting

A finite census can suggest exceptions. To cover unbounded periods we need explicit monotone witness families and a proof for every region left over. A count of two does not by itself identify a transition matrix or imply the same frontier. Record counterexamples and exact bounds even if a conjectured generalization fails.

Credit the [known sharp last-period example](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) separately from the proposed three-variable result. Compare with [Gąsieniec, Smith and Wild](https://arxiv.org/abs/2111.01784) before discussing priority. Report mathematical arguments, reproducible finite checks and independent validation separately. The work is unrefereed.
