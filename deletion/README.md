# The fourth cutoff, by exact search

Can a family of binary words survive one deletion if the positions of the ones in each word sum to at most $n+4$? How large can that family be?

The [proposed proof](../notes/cutoff-proof.md) gives $q(n+4)-3$ for all $n\ge4$. Here $q$ counts partitions into distinct parts. The computation below independently tests this with an exact search at lengths **4 through 20**. It uses neither the proposed upper bound nor [Park’s third-cutoff bound](https://doi.org/10.5281/zenodo.24507371) to prune a branch.

## A code you can check by hand

At length four, start with the word $1011$ of position sum eight. Add $0000$ and $1100$. Every possible received string has just one parent in this code.

![Deletion outputs at length four](../figures/deletion.svg)

For general $n$, take all words of sum $n+4$, add zero and the word with ones only in positions 1 and 2. The search begins with this family as a lower bound. [The data](results.json) give the actual words and search counts for each length.

## What was checked

| Length | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 3 | 5 | 7 | 9 | 12 | 15 | 19 | 24 | 29 |

| Length | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 35 | 43 | 51 | 61 | 73 | 86 | 101 | 119 |

- [Packing search](deletion_exact.py) joins two admissible words when their deletion sets are disjoint. A code is a clique. A proper coloring of the remaining vertices bounds the size of any further clique because at most one vertex of each color may join it. The length-19 search initially hit its 15,000-node limit. The final run closed at 15,295 nodes, and length 20 at 25,462.
- **Second optimization through length eight.** For a compatible set $B$ of lower words, count the top-layer words $H(B)$ that conflict with it. Including every unblocked top word is optimal for this $B$. The largest gain $|B|-|H(B)|$ was two at each tested length.
- [Witness checker](deletion_check.py) recomputes partition counts and checks words by longest common subsequence. Two distinct words of length $n$ share a deletion output precisely when this length is $n-1$. This verifies feasibility. Replaying the search is required for the computational upper bound.
- [Proof check](../checks/cutoff.py) generates the disputed low-weight groups by direct deletion and tests their joint incompatibility through length 28. This tests an intermediate claim over a wider range.

## Replay

Run from the root with Python 3.9 or later.

```sh
python3 -B deletion/test_deletion_search.py
python3 -B deletion/deletion_check.py deletion/results.json
python3 -B checks/cutoff.py
python3 -B deletion/deletion_solve.py --ns 4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20 --delta-upto 8 --generic-node-limit 80000 --out replay.json
```

Choose a fresh output path for the last command. A run reporting `limit` gives a lower bound only. The scope throughout is the position-sum restriction. The unrestricted deletion problem remains separate.
