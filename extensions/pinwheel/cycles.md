# Shortest six-task cycles above (3, 4, 5)

**Proposed result, unrefereed.** Here a cycle means a word repeated forever. Count words up to rotation, keeping labels fixed even when periods coincide. Reversal is not an allowed identification. Consider sorted integer deadlines $5\le x\le y\le z$ for $D,E,F$ after the three tasks $A,B,C$ of periods $3,4,5$.

| Feasible region | Minimum length | Number of shortest cycles |
| --- | ---: | ---: |
| $x\ge22$ | 22 | 12 |
| $14\le x\le19$, $y\ge28$ | 28 | 2 |
| $20\le x\le21$, $y\ge28$ | 28 | 4 |
| $20\le x\le21$, $22\le y\le27$, $z\ge36$ | 36 | 4 |

By the [proposed frontier](../../notes/pinwheel-proof.md) these regions cover every feasible tail. The length and counting arguments below apply directly to each listed region. The [known threshold of 36 for the fixed first five periods](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample) concerns the last deadline. The question here is the least number of slots in a repeating word and the multiplicity at that minimum.

## Why these are the minimum lengths

The [two states](README.md) at a tail slot are $X=(1,3,2)$ and $Y=(2,1,3)$. The shortest segments, including the next tail slot, are unique.

| From | To $X$ | To $Y$ |
| --- | --- | --- |
| $X$ | `BACABCA.` | `BACAB.` |
| $Y$ | `ACBABCA.` | `ACBACAB.` |

To see uniqueness, use the [transition lower bounds](../../notes/pinwheel-proof.md#only-two-states-matter). The start forces `BAC` from $X$ and `ACBA` from $Y$. The destination forces the last three prefix letters to be `BCA` or `CAB`. In the only case with a slot still open, $X\to X$, the second $A$ is due by slot 5 so slot 4 must be $A$.

Suppose a cyclic word has $t$ tail slots. A closed walk contains equally many $X\to Y$ and $Y\to X$ transitions. At most $\lfloor t/2\rfloor$ of the former can occur. Its length $N$ therefore satisfies
$$
N\ge 8t-2\lfloor t/2\rfloor = 7t+(t\bmod 2).
$$
For $t=3,4,5,6$ this gives $22,28,36,42$, and the bound increases strictly. At equality every segment is shortest and there are as many $X\to Y$ transitions as possible.

Every tail label occurs. If $x<22$, then $D$ cannot occur just once, since its gap would be $N\ge22$. Thus $t\ge4$ and $N\ge28$. If also $y<28$, the same argument forces a second $E$, so $t\ge5$ and $N\ge36$. The lower bounds are attained by the following words.

| Length | Word | Maximum gaps for $D,E,F$ |
| --- | --- | --- |
| 22 | `BACABDACBABCAEBACABCAF` | $(22,22,22)$ |
| 28 | `BACABDACBABCAFBACABDACBABCAE` | $(14,28,28)$ |
| 36 | `ACBABCAFBACABDACBABCAEBACABCADBACABE` | $(20,22,36)$ |

The last two words are from the original argument, with the 36-slot word due to MathIsEvenEasier. The 28-slot construction already follows by alternating copies of one period-14 task in a schedule for $(3,4,5,14,14)$, using [Gąsieniec, Smith and Wild, Table 1 and §5.2.2](https://arxiv.org/pdf/2111.01784#page=9). The 42-slot example there also works for $(22,22,22)$. A loop at $X$ lets the 22-slot word close after just three tail slots.

## Counting at equality

Call $X\to Y$ short. It costs six slots, all other shortest edges cost eight. A cyclic list of state and tail labels determines the full word at equality by uniqueness. The full word recovers that list by reading off the tail slots and the ages there. This prevents double counting beyond rotation.

**Length 22.** There is one short edge, one return and a loop at either $X$ or $Y$. Anchor the short edge to remove rotation. Assign the three distinct labels in $3!$ ways, giving $2\cdot3!=12$.

**Length 28.** The states alternate. Anchor the single $E$. Each of $E,F$ occurs once and $D$ twice. Opposite $D$'s have gaps 14 and 14, with either phase of the alternating states allowed. Adjacent $D$'s have gaps 6 and 22 or 8 and 20. The former exceeds $x$. The latter works exactly when $x\ge20$, adding two words since there are two adjacent pairs avoiding $E$ and one valid phase for each.

**Length 36.** Anchor the single $F$. Each of $D,E$ occurs twice. They must alternate in the four positions following $F$, since any adjacent pair of the same label would leave a complementary gap of at least 28. There are two label orders. The three-step $D$ gap must cost at most 21, forcing short, long, short. The two remaining edges return from $Y$ to $X$ with one loop, which can be at either state. Each choice gives $D$ gaps 20 and 16, $E$ gaps 22 and 14, and a single $F$ gap of 36. Thus there are four cycles.

## Reproduction

Run `python3 -B extensions/pinwheel/verify.py` from the repository root. The check regenerates the shortest segments, enumerates the equality cases and measures all six cyclic gaps. The counting bound excludes longer walks without a search cutoff.
