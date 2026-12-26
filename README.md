# Holland, Leinhardt 1981, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-holland1981/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-holland1981/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Paul W. Holland and Samuel Leinhardt (1981), "An Exponential Family of
Probability Distributions for Directed Graphs", Journal of the American Statistical Association 76,
33–50, <https://doi.org/10.1080/01621459.1981.10477598>. It belongs to the hub
[lean4-netsci-statistics](https://github.com/formal-network-science/lean4-netsci-statistics) (The
statistics of networks), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

The paper introduces the `p₁` distribution: a random directed graph whose pairs of nodes are
independent, with a parameter `ρ` of reciprocity, a parameter `θ` of density, and parameters `α_i` and
`β_j` for the productivity and the attractiveness of each node. It fits the distribution by iterative
scaling, tests hypotheses on its parameters, tests its fit by the numbers of the 16 kinds of triads,
applies it to Sampson's data on the monks of a monastery, and extends it to two relations.

Every mathematical claim of the paper is formalized and proved, the two theorems of other works that it
uses included. Some printed numbers are wrong, and a few statements need a
correction ([below](#what-the-audit-found)). The chi-squared approximation that the paper supports by
simulation, the asymptotic normality that it assumes, and the interpretation of the data are not
formalized ([`REPORT.md`](docs/Holland1981/REPORT.md), Section 9).

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1 and Eqs. (1)–(8): the statistics of a digraph, Figure 2, the null expected values | proved |
| Section 2.1: independent dyads and the `p₁` distribution, Eqs. (9)–(25), and its special cases, Table 1 | proved; the parameters are identified for at least three nodes (E7), and the case `ρ = ∞` is made precise (E6) |
| Section 2.2: simulated digraphs, Figure 3 | proved; two decimals corrected (E11) |
| Section 3 and 3.1: the likelihood equations, the two algorithms, estimates in closed form, Eqs. (26)–(54) | proved, the convergence for every observed digraph (E4) |
| Section 3.2: hypotheses, the likelihood ratio, conditional tests, Eqs. (55)–(60), Table 2 | proved; one average of Table 2 is out of the trend (E8) |
| Section 3.3: the tests of fit and the triad census, Eqs. (61)–(64), Figure 4 | proved |
| Section 4: Sampson's data, Eqs. (65) and (66), Tables 3 to 8, Figures 5 and 6 | proved, with the values of `ρ̂` corrected (E1) |
| Section 5: two relations, Eqs. (67)–(79) | proved; the range of one sum corrected (E13) |

## Main results

The theorems marked ★ are in the Challenge,
[`palomar/Holland1981/Challenge.lean`](palomar/Holland1981/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Eqs. (6), (7) ★ | [`equation6`](Holland1981/NullModel.lean#L171), [`equation7`](Holland1981/NullModel.lean#L232) | the expected number of mutual pairs, and the expected variance of the in-degrees, when the digraphs with the given out-degrees are equally likely |
| Eqs. (9)–(25) ★ | [`p1_iff_hasDyads`](Holland1981/P1.lean#L84) | a random digraph has the `p₁` distribution if and only if its dyads are independent with the probabilities of Eqs. (22)–(24) |
| Eqs. (19), (20) ★ | [`equation22`](Holland1981/P1.lean#L58) | these probabilities are those whose natural parameters are restricted to `ρ_ij = ρ` and `θ_ij = θ + α_i + β_j` |
| p. 36 ★ | [`p1_injOn`](Holland1981/P1.lean#L201) | for at least three nodes the constraint `α_+ = β_+ = 0` identifies the parameters |
| Eqs. (28)–(30) ★ | [`isMLE_iff`](Holland1981/LikelihoodEquations.lean#L173) | the maximum likelihood estimates are the solutions of the likelihood equations |
| Eqs. (31)–(41) ★ | [`cycle_tendsto`](Holland1981/IterativeScaling.lean#L118) | the algorithm converges, for every digraph and every start in the family, to probabilities that satisfy the likelihood equations and attain the least upper bound of the likelihood |
| Eqs. (47)–(53) ★ | [`tieCycle_tendsto`](Holland1981/IterativeScaling.lean#L229) | so does the algorithm for `ρ = 0` |
| Eqs. (54), (66) ★ | [`equation54`](Holland1981/ClosedForms.lean#L37), [`equation66`](Holland1981/ClosedForms.lean#L250) | the estimates in closed form when `ρ = 0` and `β_j = 0`, and when `α_i = β_j = 0` |
| p. 41 ★ | [`isUMPUnbiasedTest_mutuals`](Holland1981/ConditionalTests.lean#L101) | the uniformly most powerful unbiased test of `ρ = 0` when `β_j = 0` is based on the conditional distribution of `M` given the out-degrees |
| Eq. (61) ★ | [`isUMPUnbiasedTest_p2`](Holland1981/ConditionalTests.lean#L180) | for every statistic `Z`, that of `δ = 0` is based on the conditional distribution of `Z` given `M` and the degrees |
| p. 43 ★ | [`existsUnique_isomorphic_triad`](Holland1981/TriadCensus.lean#L88) | there are 16 triads up to isomorphism, those of Figure 4 |
| Eq. (64) ★ | [`map_tauSqMax_multivariateGaussian`](Holland1981/TriadCensus.lean#L359) | `τ²(max)` has a chi-squared distribution when the triad census is normal |
| p. 44 | [`rank_censusCovariance_le`](Holland1981/TriadCensus.lean#L670), [`exists_rank_censusCovariance_eq`](Holland1981/TriadCensus.lean#L804) | it has at most ten degrees of freedom, and exactly ten for some digraphs |
| p. 47 ★ | [`llr_sampson`](Holland1981/Sampson.lean#L694) | for Sampson's data the likelihood ratio statistic of `ρ = 0` is 30.41 |
| Table 7 | [`table7`](Holland1981/Sampson.lean#L225) | for Sampson's data `ρ̂ = 3.153` |
| Eqs. (68)–(79) ★ | [`equation79`](Holland1981/Bivariate.lean#L397) | independent dyads of two relations with the restricted natural parameters have the bivariate distribution `p₁(x, y)` |
| p. 49 ★ | [`bivariateP1_eq_mul`](Holland1981/Bivariate.lean#L497) | it is the product of two `p₁` distributions when `ρ₁₂ = θ₁₂ = 0` |

All the claims, with their labels, are listed in
[`docs/Holland1981/paper_routes.tsv`](docs/Holland1981/paper_routes.tsv).

## What the audit found

| | Finding |
| --- | --- |
| E1 | The estimate of `ρ` for Sampson's data is 3.153, where the paper prints 3.10 and 3.14, and the odds ratio is 23.4, where it prints 22.2. Stopped after 33 to 35 cycles, the paper's algorithm gives every value that Table 7 prints |
| E2 | Table 4 is truncated, not rounded. Four of the six residuals said to be .90 or larger are .893, and the counts of Table 6 change |
| E3 | Assuming `ρ = 0` does not make the estimates for nodes 16 and 18 equal, unless `α_i = 0` is assumed too |
| E4, E5 | The likelihood equations have no solution for the paper's own data, since node 1 receives no choices, and the theorem cited for the convergence of the algorithm does not cover this case. The algorithm converges all the same, to the limits that give the data the largest likelihood |
| E7 | The constraint `α_+ = β_+ = 0` identifies the parameters for three nodes or more, not for two |

The full list is in [`REPORT.md`](docs/Holland1981/REPORT.md), Section 3. The proofs follow the
paper's arguments where it gives them, except as listed in
[`REPORT.md`](docs/Holland1981/REPORT.md), Section 7.

## Trust

- `lake build` succeeds; the only `sorry`s are the Challenge's, by design. There is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends
  only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results from
  which the paper derives the claim; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Holland1981/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and NanoDa.
- The statements, the proofs and the findings were checked against the published pages by AI agents
  independent of their writers. No person has reviewed the proofs.

## Palomar

The submission is in [`palomar/Holland1981/`](palomar/Holland1981):
[`Challenge.lean`](palomar/Holland1981/Challenge.lean),
[`Solution.lean`](palomar/Holland1981/Solution.lean),
[`comparator.json`](palomar/Holland1981/comparator.json) and
[`formalization.yaml`](palomar/Holland1981/formalization.yaml). To run Comparator:

```sh
lake env lake comparator --config=palomar/Holland1981/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The repository requires the collection's libraries
[NetworkScience](https://github.com/formal-network-science/lean4-netsci), from which the proofs take
products over dyads, the convergence of generalized iterative scaling, finite exponential families and
the chi-squared law of sums of squares, and `NetSciStatistics`. The statements of the paper's results use
no definition of theirs.

## Layout

| Path | Contents |
| --- | --- |
| [`Holland1981/`](Holland1981) | the paper's library: `Defs` (the definitions of the Challenge), `Introduction` (Section 1), `NullModel`, `Dyads`, `DyadModel`, `P1`, `SpecialCases`, `Simulation` (Section 2); `LikelihoodEquations`, `IterativeScaling`, `ClosedForms`, `Hypotheses`, `ConditionalTests`, `TriadCensus` (Section 3); `Sampson` (Section 4); `Bivariate` (Section 5) |
| [`Holland1981/Basic/`](Holland1981/Basic) | general mathematics: the chi-squared law of a normal vector and its tails, the logistic function, combinations of the rows of a matrix |
| [`Holland1981/External/`](Holland1981/External) | the cited results: Darroch and Ratcliff 1972, Lehmann 1959 |
| [`palomar/Holland1981/`](palomar/Holland1981) | the Palomar submission |
| [`docs/Holland1981/`](docs/Holland1981) | the report, the credits, the routes, the numerical checks |
| [`scripts/`](scripts) | the audit of the axioms, the route check, the checks of the documents |

## Related work and credits

- The paper in the literature: [`REPORT.md`](docs/Holland1981/REPORT.md), Section 10.
- Some proofs adapt code of
  [lean4-holland1983](https://github.com/formal-network-science/lean4-holland1983), by the same
  maintainer.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of
  The-Anh Vu-Le, who maintains it. Details in [`CREDITS.md`](docs/Holland1981/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
