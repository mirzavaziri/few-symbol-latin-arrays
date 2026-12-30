# Counting Latin arrays with few symbols

Archived version: [doi:10.5281/zenodo.25810643](https://doi.org/10.5281/zenodo.25810643).

Fill an `n x n` board with the symbols `1, 2, ...`, each symbol exactly once in every row and every column, one
symbol at a time. Symbol `m` is a permutation `x_m` (row to column). The number of ways to place the next
symbol is the number of permutations `a` with `a(i) != x_m(i)` for all `m`, `i`: the number of perfect matchings
of the complement of the forbidden bipartite graph `G`.

- For the third symbol this is a **double derangement** count `D_n(x, y)`, and it equals half a signed sum of
  **menage numbers** `U_s` (Lucas, Touchard) over sign functions compatible with `x` and `y`; only the cycle
  type of `x^-1 y` matters.
- For any step there is a formula through the **leafless subgraphs** of `G` (a matching-polynomial expansion
  for regular graphs, after Nagle and Watanabe-Fukumizu) and the functional `L(t^j) = j!`.
- For the fourth symbol `G` is cubic, and the count is a sum over leafless subgraphs weighted by universal
  numbers `Phi_e(n)`; the leading correction is the number of 4-cycles.

This repository recomputes these values from scratch, mostly by exhaustive counting.

## What the script checks

`few_symbol_latin_arrays.py` prints `PASS` or `FAIL` for each claim:

| claim | range checked |
|---|---|
| menage numbers `U_0..U_10`, by Touchard's formula and by counting; `Q_s(4 cos^2 t) = 2 cos 2st` | `s <= 8` for counting |
| Table 1 values: `D_n(e, z)` for every fixed-point-free cycle type, by direct count and by the signed sum | `4 <= n <= 8` |
| the signed sum over compatible `phi: [n] -> {-1, 0, 1}` (literally enumerated) equals the direct count | 600 random pairs, fixed points allowed, `n <= 8` |
| `|D_n - U_n| <= 2^(n/2) (n-4)!` over all pairs `x perp y` | `6 <= n <= 30` |
| three-line rectangles: the closed formula for `R_3(n)`, direct counts, the generating function, `A_3(n)` | `n <= 10`, direct for `n <= 7` |
| the leafless expansion (all edge subsets enumerated) equals the matching-polynomial form, and the integral formula equals the direct count of the next symbol | random rectangles with `k = 2, 3, 4, 5`, `n <= 9` |
| the matching polynomial has nonnegative coefficients in the tree basis; for cubic bipartite graphs they are ballot numbers corrected by 4-cycles | 60 random graphs; `n <= 7` |
| Table 2 values `Phi_e(n)` (`n = 5..8`) and `Phi_0(n)` for `n <= 13`, by two different expressions | |
| `n = 5`: two rectangles with all quotients 5-cycles and 2 or 4 next placements (`-8 + 2q(G)`) | |
| the count of 4-cycles through 2-cycles and fixed points of the quotients | 200 random rectangles |
| all values of the fourth-symbol count: `{1}`, `{2, 4}`, `{17, 18, 20, 36}`, `{144, 148}` | every rectangle, `n = 4..7` |
| Table 3 values: `A_4(n)` and the loop expansion `L_e(n)` | `n <= 8`, complete |
| `n = 7`: `D_7 = 32 + 16q + 4(C_6 - 4K) - 4R` on every graph, and every `7 x 7` zero-one matrix with line sums 4 has permanent 144 or 148; the Heawood graph gives 144 | all 2317 graphs up to relabelling |
| the last two symbols (`2^c` and `1` placements), and 812851200 Latin squares of order 6 from four-line rectangles | |
| `n = 18`: the size `q Phi_4 / Phi_0` of the leading correction | |

Not rerun here: the deviations of three random rectangles of order 18 (they depend on the rectangles chosen).

## Running

```bash
python3 few_symbol_latin_arrays.py           # all checks, about 30 seconds
python3 few_symbol_latin_arrays.py --quick   # without the n = 8 totals and the larger enumerations, about 10 seconds
python3 -m unittest discover -s tests        # unit tests (includes the quick run)
```

Python 3.8 or later, standard library only. The exit status is 0 exactly when every check passes. The output of
a full run is in `RESULTS.txt`.

## The game

The game LatStep at <https://latstep.arith.land> is built on these values: its board challenges (82, 4752 and
4738 ways for the third symbol; 4, 36, 17 and 148 for the fourth), the menage table, the sign machine and its
research room all rely on the numbers checked here.

## License: MIT

See `LICENSE`.
