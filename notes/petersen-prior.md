# Comparing the published Petersen candidates

## Data

Source data is RotemBrand/cubics_db at commit `b6143fb69b74a2a5e5e2bfeb0970ea7be2cd0f54`:

- [marked_graphs.csv](https://raw.githubusercontent.com/RotemBrand/cubics_db/b6143fb69b74a2a5e5e2bfeb0970ea7be2cd0f54/marked_graphs.csv)
- [graphs.csv](https://raw.githubusercontent.com/RotemBrand/cubics_db/b6143fb69b74a2a5e5e2bfeb0970ea7be2cd0f54/graphs.csv)

Both files were streamed from `raw.githubusercontent.com` with `curl` and parsed in memory. No dataset was copied into this repository.

In `marked_graphs.csv` (105391 data rows) the filter `graph6 = >>graph6<<IsP@PGXD_`, `n_nodes = 10`, `girth = 5` gives 14 rows. They are data rows 252–265 (0-based, header excluded), with `n_edges = 15` and `n_long_chains = r = 1, ..., 14` in order. No `r = 0` row is present. The empty placement at `r = 0` is degenerate, so nothing needs comparison there.

In `graphs.csv` (36119 data rows) the same `graph6` occurs once, at data row 8, with `tree_num = 2000` and `edge_list` equal to the edge list used below:

`(0,1) (0,2) (0,3) (1,4) (1,5) (2,6) (2,7) (3,8) (3,9) (4,6) (4,8) (5,7) (5,9) (6,9) (7,8)`

Each Petersen row carries two candidate sets, `optimal_A5_terms.long_chains` and `optimal_long_chains.long_chains`. On all 14 rows the two sets are equal. Every row also has `A5_terms_rank = 1.0` and `optimal_long_chains.is_optimize_A5_and_separation = True`. This note therefore tests one candidate `L` per `r`. The candidate edges in prior labelling, sorted, are listed in the results table.

## Criterion

RESEARCH.md §3 fixes `r` and the Petersen graph `P`. A placement `L` is an `r`-edge subset. Edge `e` is replaced by a path of length `b + 1` when `e` is in `L`, and of length `b` otherwise. For `0 <= k <= 6`,

`C_k(L,b) = sum over connected P-F with |F| = k of b^(k-|F cap L|) (b+1)^|F cap L|`.

The criterion asks for one `L` that maximizes `C_k(L,b)` for every integer `b >= 1` and every `k`. Counts for `k <= 2` do not depend on placement. This note follows the search stages in §3 and in [petersen/search.py](../petersen/search.py): maximality at `b = 1`, at `b = 2`, and for eventual growth, then exact dominance for all `b >= 1` by the `t = b - 1` coefficients or the Cauchy root bound.

## Procedure

1. Stream each CSV with `curl -sL` from the URLs above. Parse with `csv`. Parse chain and edge lists with `ast.literal_eval`. Keep only the 14 filtered rows. Check that each candidate has `r` distinct edges and that every candidate edge belongs to the `edge_list` above.
2. Map prior vertices `0..9` to the Kneser vertices of `search.py` (2-subsets of five symbols in lexicographic order). One isomorphism, found by backtracking with prior vertex 0 fixed, is `phi = [0,7,8,9,3,6,5,2,4,1]`. The mapped prior edge set equals the `search.py` edge set exactly. Translate each prior candidate to a mask under this map.
3. Enumerate connected deletion sets by breadth-first search in both labellings. The counts by `k = 0..6` are `[1, 15, 105, 445, 1230, 2172, 2000]` in both cases. The `k = 6` count 2000 matches `tree_num` above. For every prior candidate the `n[k][j]` table is identical in the two labellings.
4. Reduce placements by the 120 symbol permutations using `orbit_representatives`, `canonical_and_size`, `n_table`, `poly_from_n`, and `eval_poly` from `search.py`. Orbit sizes were asserted to sum to `binom(15,r)` for each `r`. Compute the `b = 1` and `b = 2` maxima and the eventual lexicographic maxima over orbit representatives. Values are constant on orbits, so representative maxima are placement maxima.
5. For placement-survivors, test dominance against every rival orbit at every `k` with `sub_poly` and `dominates_all_b` from `search.py`. A separate direct script recomputed `C_k(L,1)` on the prior graph from the definition, with no orbit reduction and no isomorphism. For `r = 5, 6, 7, 9` it also brute-forced the `k = 6`, `b = 1` maximum over all placements. The direct values and maxima agree with the orbit computation.

## Results

At `b = 1` every prior candidate attains the maximum for `k <= 5`. The only `b = 1` deficits are at `k = 6`, for `r = 5, 6, 7, 9`. Orbit index means the position in the `search.py` representative list for that `r`, sorted by canonical mask.

| r | Prior candidate `L` (prior edges) | Orbit (index, size, of N orbits) | Verdict under §3 criterion |
|---|---|---|---|
| 1 | (1,5) | 0, size 15, of 1 | Universal winner. Only orbit. |
| 2 | (4,8) (5,9) | 1, size 15, of 3 | Wins for all lengths and failure counts. |
| 3 | (0,2) (4,8) (5,9) | 5, size 5, of 9 | Wins for all lengths and failure counts. |
| 4 | (1,5) (2,7) (3,9) (4,8) | 17, size 60, of 19 | Wins for all lengths and failure counts. |
| 5 | (0,3) (1,5) (2,7) (4,8) (6,9) | 36, size 6, of 37 | Loses at `b=1, k=6`: 10125 < 10168. Rival: (0,1) (0,2) (4,8) (5,7) (6,9). |
| 6 | (0,3) (1,4) (2,6) (3,9) (5,7) (7,8) | 26, size 120, of 58 | Loses at `b=1, k=6`: 13623 < 13689. Rival: (0,1) (0,2) (4,8) (5,9) (6,9) (7,8). |
| 7 | (0,2) (0,3) (1,5) (3,9) (4,6) (4,8) (5,7) | 19, size 120, of 70 | Loses at `b=1, k=6`: 18095 < 18096. Rival: (0,1) (0,2) (4,8) (5,7) (5,9) (6,9) (7,8). |
| 8 | (0,2) (0,3) (1,5) (2,7) (3,9) (4,6) (4,8) (5,9) | 22, size 120, of 70 | Wins for all lengths and failure counts. |
| 9 | (0,2) (0,3) (1,5) (3,9) (4,6) (4,8) (5,7) (6,9) (7,8) | 54, size 120, of 58 | Loses at `b=1, k=6`: 31125 < 31212. Rival: (0,1) (0,2) (0,3) (4,6) (4,8) (5,7) (5,9) (6,9) (7,8). |
| 10 | (0,2) (0,3) (1,4) (1,5) (2,6) (3,9) (4,8) (5,7) (6,9) (7,8) | 36, size 6, of 37 | Wins for all lengths and failure counts. |
| 11 | (0,1) (0,2) (1,4) (1,5) (2,7) (3,8) (3,9) (4,6) (5,7) (6,9) (7,8) | 12, size 60, of 19 | Wins for all lengths and failure counts. |
| 12 | (0,1) (0,2) (1,4) (1,5) (2,6) (2,7) (3,8) (3,9) (4,8) (5,9) (6,9) (7,8) | 0, size 5, of 9 | Wins for all lengths and failure counts. |
| 13 | (0,2) (0,3) (1,4) (1,5) (2,6) (2,7) (3,8) (3,9) (4,6) (4,8) (5,7) (5,9) (6,9) | 0, size 15, of 3 | Wins for all lengths and failure counts. |
| 14 | (0,1) (0,2) (0,3) (1,4) (1,5) (2,6) (2,7) (3,8) (3,9) (4,6) (4,8) (5,7) (5,9) (6,9) | 0, size 15, of 1 | Universal winner. Only orbit. |

For each universal winner, every rival difference at every `k` had only nonnegative coefficients after the substitution `b = 1 + t`. The difference is therefore nonnegative for every integer `b >= 1`, with no case split needed. Rival witnesses above are orbit representatives translated back to prior edges. Each witness placement attains the stated `b = 1, k = 6` maximum, as the direct brute force confirmed.

Two losing candidates also fail later stages at `k = 6`. At `r = 6` the candidate is below the maximum at `b = 2` (369645 < 370300) and in eventual growth. At `r = 9` the candidate is below the maximum at `b = 2` (600655 < 601425) and in eventual growth. The candidates at `r = 5` and `r = 7` pass the `b = 2` and eventual stages, but they already fail at `b = 1`.

## Overlap conclusions

- The two prior columns coincide on the Petersen graph. There is one prior candidate per `r`, not two different candidates.
- The prior candidate is the unique universal winner up to symmetry under the §3 criterion for `r = 1, 2, 3, 4, 8, 10, 11, 12, 13, 14`. At `r = 1` and `r = 14` the orbit is the only orbit, so the result is forced by symmetry.
- The prior candidate loses already at `b = 1, k = 6` for `r = 5, 6, 7, 9`, by 43, 66, 1, and 87 counts respectively. At these four values of `r` the survivor set is also empty. No placement attains all three stage maxima there, so §3 has no universal winner at `r = 5, 6, 7, 9` in this enumeration.
- This comparison tests only the long-chain sets. It does not reinterpret the prior A5-terms or separation notions named in the CSV columns.

## Limits

This is one streamed snapshot at one commit, for the Petersen graph only, with two consecutive path lengths only. The §3 criterion is per-`k` dominance for all `b`. A candidate that loses here can still win a summed reliability comparison at a fixed failure probability, since the converse in RESEARCH.md §3 need not hold. The enumeration is exact for this finite case, subject to the stated procedure. It is not a validation of other graphs, other commits, or the prior columns beyond the Petersen rows.
