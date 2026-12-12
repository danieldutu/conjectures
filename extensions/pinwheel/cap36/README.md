# The sharp deadline cap for six pinwheel tasks

Unrefereed computer-assisted argument

**Proposed theorem.** Given any six positive integer deadlines, an infinite schedule exists if and only if one exists after reducing every deadline above 36 to 36. No smaller integer has this property.

A task of period p must occur at least once in every block of p consecutive slots. Each slot contains one task. Idle slots, if allowed, may always be filled. Tasks keep distinct labels even when their periods coincide.

The known obstruction at (3,4,5,20,22,35) and positive neighbor at 36 are due to [MathIsEvenEasier](https://github.com/MathIsEvenEasier/pinwheel-kernel-counterexample), as credited in the project’s first scheduling paper. The question here is the matching upper bound for **all** six-task inputs. No outside search was performed in this experiment. Prior publication of the general answer has not been ruled out.

## The entire reduction

Sort deadlines increasingly, keeping the labels in that order. If the last is at most 36 there is nothing to prove. Otherwise write the clipped vector as (p,36), where p is a nondecreasing five-tuple in [1,36]. There are exactly 658,008 such p, including repeats.

**Positive test.** A cyclic word for (a,36) works for (p,36) whenever each coordinate of a is at most its counterpart in p. The file data.json gives 76 such pairs of a and a word. Read A through F as the six labels and wrap back to the beginning. Every word has length at most 36 and exactly one F. No search heuristic is needed to verify any word.

**Negative test.** For a five-tuple b in the list of 69 negative cases, keep just its entries strictly below 36 and call their count k. Any original feasible input with p at most b would give a schedule of these k tasks at the relaxed deadlines b[1] through b[k]. Replace every other task by a dot. The sixth task has a finite original deadline, so dots occur infinitely often. This is impossible by the next test. The argument includes cases where several clipped deadlines equal 36. It needs no converse from erasing tasks.

## Proving a negative case

The age of a task is the elapsed time since it last ran. Start at the all-zero vector. An ordinary slot resets its chosen coordinate to zero and increments all others. A dot increments all coordinates. Reject any new age reaching its period. Starting at zero enforces the first deadline as well as every subsequent gap.

For every negative b, check.py generates every reachable state and edge. It constructs a nonnegative integer rank on states. Along each ordinary edge u to v it checks rank(u) at least rank(v). Along a dot edge it checks rank(u) at least rank(v)+1. Therefore no legal path can contain more dots than its initial rank. The 69 graphs have 225,721 reachable states in total, counted separately, and the largest rank is eight. The rank generation limit is a guard that fails the check if exceeded. It cannot certify a case by timing out.

## Verifying coverage

Fix a sorted quadruple a,b,c,d in [1,36]. The fifth coordinate ranges from d through 36. Every applicable positive witness covers a final interval, and every applicable negative certificate covers an initial interval. Compute the smallest fifth coordinate of any applicable positive (37 if absent) and the largest fifth coordinate of any applicable negative (0 if absent). Intersect with [d,36]. The checker verifies that these intervals meet without overlap or gap for every quadruple. The positive count is 549,568 and the negative count is 108,440. Thus an original feasible instance must land on the positive side and has a clipped schedule. In the reverse direction, enlarging deadlines preserves every schedule.

This also gives the stronger statement that any feasible instance with **largest period at least 36** has a cyclic schedule of length at most 36. The proof does not give a cycle-length bound when every deadline is smaller.

## Sharpness

The witness for (3,4,5,20,22,36) is

    FACBABCAEBACABDACBABCAEBACABCADBACAB

At (3,4,5,20,22,35) no dots are allowed. The checker gives a rank strictly decreasing on every edge of the reachable six-task graph. It has 56,284 states and the greatest rank is 101. Thus no infinite path exists at 35. Any smaller cap only tightens this example.

## Audit

From the repository root with Python 3.9+ and assertions enabled, run both checks.

    python3 -B extensions/pinwheel/cap36/check.py
    python3 -B extensions/pinwheel/cap36/review.py

Both read [the same certificate](data.json) and use the same mathematical reduction. The second imports the original pinwheel solver.

- check.py verifies every cyclic window, reconstructs the negative graphs and ranks, and counts all boundary cases.
- review.py checks cyclic gaps instead of windows. It uses strongly connected components to exclude any cycle containing a dot, and ordinary depth-first cycle detection at 35. Separately, it removes each positive upper set from the full domain. For each remaining maximum y above a positive point x, replace y by the five maxima formed by lowering coordinate j to x[j]-1 and clipping every preceding coordinate to that same limit. These choices express precisely the five ways a sorted point can fail to dominate x. Discard dominated maxima. The survivors agree exactly with the 69 negative cases. Both lists are antichains.
