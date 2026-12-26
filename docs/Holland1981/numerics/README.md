# Numerical checks

Python scripts (NumPy, SciPy) that recompute the paper's numbers and those of the
[report](../REPORT.md). No proof depends on them. The digraphs are read from the Lean definitions.

| Script | What it computes |
| --- | --- |
| [`data.py`](data.py) | the statistics of the digraphs of Figures 3 and 5, and their null expected values, Eqs. (6) and (7) |
| [`p1_fit.py`](p1_fit.py) | the fit of the `p₁` distribution to Sampson's data: Tables 4 and 7, the large residuals, the likelihood ratio, and the estimate of Eq. (66) |
| [`iterative_scaling.py`](iterative_scaling.py) | the algorithm of Eqs. (31)–(41), cycle by cycle, on the same data, with the numbers of cycles that give the printed Tables 4 and 7, and on small random digraphs |
| [`triad_census.py`](triad_census.py) | the observed triad census of Table 8 |

Run each from this directory, for example `python p1_fit.py`.
