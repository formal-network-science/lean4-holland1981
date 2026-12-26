# Audit of the paper and the formalization

Paper: P. W. Holland, S. Leinhardt, *An Exponential Family of Probability Distributions for Directed
Graphs*, Journal of the American Statistical Association 76 (1981) 33–50,
<https://doi.org/10.1080/01621459.1981.10477598>. No TeX source, preprint or erratum of the paper was
found, so the audit was made against the pages of the published article. Equation, figure and table
numbers are the paper's; it numbers no theorems. Its claims in running text are named by the labels of
[`paper_routes.tsv`](paper_routes.tsv).

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: its equations (1)–(79), the special
  cases of Table 1, the claims of its running text, and the numbers that it computes from its data in
  Figures 2, 3, 5 and 6 and Tables 2 to 8. Some printed numbers are wrong and are corrected
  (Section 3). Section 9 lists what is not a mathematical claim, and what the paper takes as an
  approximation without claiming a theorem.
- The two theorems of other works that the paper uses are proved, in
  [`Holland1981/External/`](../../Holland1981/External): the convergence of generalized iterative
  scaling (Darroch and Ratcliff 1972), and the uniformly most powerful unbiased tests of an
  exponential family (Lehmann 1959), the latter for finite sample spaces (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Holland1981/Challenge.lean`](../../palomar/Holland1981/Challenge.lean),
  restates the main results in Mathlib's vocabulary.

Checks: the statements, the proofs and the findings below were compared with the pages of the paper by
agents independent of their writers, and the numbers were recomputed
([`numerics/`](numerics/README.md)). No person has reviewed the proofs.

Findings are numbered E1, E2, …. In the numbers of nodes this report follows the paper, from 1; the
Lean indices start at 0.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: the estimate of `ρ` for Sampson's data is 3.153, not 3.10 or 3.14, and the odds ratio 23.4, not 22.2. E2: Table 4 is truncated, not rounded, and four of the six residuals "`.90` or larger" are `.893`. E3: assuming `ρ = 0` does not imply equal estimates for nodes 16 and 18, unless `α_i = 0` is assumed too |
| Gaps | E4: the likelihood equations have no solution for the paper's own data, and the theorem cited for the convergence of the algorithm does not cover this case. E5: nor does it cover the paper's scale factors as written. The algorithm converges all the same |
| Imprecise claims | E6: the case `ρ = ∞` of Table 1. E7: the constraint identifies the parameters only for at least three nodes. E8: the average variances of Table 2 are not monotone between `g = 20` and `g = 30`. E9: Eq. (62) is the exact test for a symmetric conditional distribution, not in general. E10: the degrees of freedom of `τ²(max)` |
| Notation and misprints | E11: Figure 3. E12: Table 8 and p. 47. E13: the sum in `R(x, y)`. E14: other misprints |
| Missing hypotheses | at least three nodes, where the paper identifies the parameters, and positive probabilities, where it takes logarithms (Section 4) |
| Redundant hypotheses | none |
| Use of cited results | correct for Lehmann's theorem; Darroch and Ratcliff's theorem needs the extension of E4 and E5 (Section 2) |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem | Argument |
| --- | --- | --- | --- | --- |
| Generalized iterative scaling converges to the solution of the constraints that has the form of the model | p. 40, the algorithms of Eqs. (31)–(41) and of Eqs. (47)–(53) | Darroch and Ratcliff 1972, Theorem 1 and Corollary 2 | [`External.DarrochRatcliff1972.theorem1`](../../Holland1981/External/DarrochRatcliff1972/Convergence.lean#L156), [`External.DarrochRatcliff1972.corollary2`](../../Holland1981/External/DarrochRatcliff1972/Convergence.lean#L176) | the source's, but for its last step: the divergence of a solution from the iterates decreases, and the iterates converge to the cluster point whose divergence tends to zero, where the source uses that all cluster points have the form of the model (Section 7) |
| The uniformly most powerful unbiased test of one parameter of an exponential family is the conditional test | p. 41, `H₀` against `H₂`; p. 43, `δ = 0` in Eq. (61) | Lehmann 1959, Chapter 4, Theorem 3, p. 134 | [`External.Lehmann1959.theorem3`](../../Holland1981/External/Lehmann1959/UnbiasedTests.lean#L405), [`External.Lehmann1959.exists_isConditional`](../../Holland1981/External/Lehmann1959/UnbiasedTests.lean#L154) | the usual one: completeness of the conditioning statistic and the generalized Neyman–Pearson lemma, for a finite sample space |

The paper's algorithms use a more general form of the first, [`GeneralizedIterativeScaling.exists_tendsto`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Analysis/GeneralizedIterativeScaling.lean#L660),
in which the solution of the constraints may have zeros and the denominators may exceed the current
values (E4, E5). Lehmann's book was not available. The statement is that of Theorem 4.4.1 of its third
edition (Lehmann and Romano 2005) as it is reproduced in the literature.

The paper uses the statement of Lehmann's theorem, and appeals to the methods of Darroch and Ratcliff.

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| In an exponential family the sufficient statistics equal their expected values at the maximum likelihood estimates | Eqs. (28)–(30), (45), (46) | [`FiniteExpFamily.forall_prob_le_iff`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean#L119) |
| The maximum of the squares of standardized linear functions of a normal vector is chi-squared | Eq. (64) | [`map_tauSqMax_multivariateGaussian`](../../Holland1981/TriadCensus.lean#L359), proved directly |
| The mean, the variance, the median and the tails of the chi-squared distribution | Table 2, p. 47 | [`chiSquared_one`](../../Holland1981/Hypotheses.lean#L157), [`chiSquared_one_llr`](../../Holland1981/Sampson.lean#L714), [`table8_tau`](../../Holland1981/Sampson.lean#L830) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Darroch and Ratcliff, convergence | p. 40, "can be shown to converge to the MLE by using the methods described by Darroch and Ratcliff (1972)" | the methods suffice, the theorem does not: it assumes a positive solution of the constraints (E4) and scale factors with the exact current values (E5) |
| Lehmann, unbiased tests | p. 41 and p. 43 | correct: the families are exponential, the parameter space is the full space, and the conditional distributions are uniform |
| Holland and Leinhardt 1975, expected values of the triad census given five summary statistics | pp. 44 and 47, Tables 3 and 8 | taken as data: the paper gives the values and not the method |

The other citations give context: the history of the null models of sociometry, applications, and
computer programs.

## 3. Errors and gaps in the paper

### E1. The estimate of `ρ` for Sampson's data

P. 45: "The value of `ρ̂ = 3.10` means that the odds ratio in (17) is 22.2, indicating a 22-fold increase
in the odds". Table 7 gives `ρ̂ = 3.14`. The maximum likelihood estimate is `ρ̂ = 3.153`, and the odds
ratio is 23.4 ([`table7`](../../Holland1981/Sampson.lean#L225), [`odds_ratio_sampson`](../../Holland1981/Sampson.lean#L272)). The other estimates of Table 7 are right to within
0.012. Holland, Laskey and Leinhardt (1983, p. 131, footnote 1) correct 3.10 to the 3.14 of Table 7,
which is still short of the limit. The likely reason is that the algorithm of Section 3.1 was stopped too
early. From the paper's initial values it passes 3.10 after 25 cycles, and after 33 to 35 cycles it gives
every value of Table 7, `ρ̂ = 3.14` included
([`iterative_scaling.py`](numerics/iterative_scaling.py)). The likelihood ratio 30.41 on p. 47 is right
([`llr_sampson`](../../Holland1981/Sampson.lean#L694)).

### E2. Table 4 is truncated, not rounded

The entries of Table 4 are `100 p̂_ij` with the decimals cut off, for the `p̂_ij` that the algorithm gives
when it is stopped early (E1): every entry is reproduced after 28 to 44 cycles. Each is within one of the
value for the estimates ([`table4_values`](../../Holland1981/Sampson.lean#L459)), and many are not the nearest integer. Table 5 is computed from
Table 4, so its residuals of ties are too large by up to .01. As statements on the printed Table 5 the
claims of the paper are right ([`table5_unexpected`](../../Holland1981/Sampson.lean#L558), [`figure6_codes`](../../Holland1981/Sampson.lean#L537), [`table6`](../../Holland1981/Sampson.lean#L519)). For the residuals of the
estimates some change ([`p1_fit.py`](numerics/p1_fit.py)):

- P. 44, "Six of the positive residuals are .90 or larger", the ties (6, 7), (6, 11), (7, 4), (11, 12),
  (13, 14) and (14, 12). The residuals are .937 for (13, 14), .903 for (14, 12), and .893 for the other
  four. These six are the largest residuals, and only two reach .90 ([`residuals_sampson`](../../Holland1981/Sampson.lean#L597)).
- P. 44, the residuals range "down to -.47". The smallest is -.476.
- Figure 6 marks the residuals "`.70` or larger". For the tie (16, 9) the residual is .698.
- Table 6 counts the residuals by their first digit. For the digits 9, 8, 7, 6 and 5 the numbers are 2,
  18, 17, 18 and 1, printed 6, 14, 18, 17 and 1.

### E3. Nodes 16 and 18 when `ρ = 0` is assumed

P. 47: "an estimate of the relative attractiveness of nodes 16 and 18 assuming `ρ = 0` would imply no
difference between the two individuals", since both receive three choices. Under the hypothesis `H₁`, in
which `ρ = 0` and the `α_i` are free, the estimates differ: `β̂_16 - β̂_18 = 0.026`
([`table7_rho_zero`](../../Holland1981/Sampson.lean#L372)). The reason is that no node chooses itself: node 16 can be chosen by node 18 and not
by itself, and conversely, and the two nodes have different productivities. If the `α_i` are assumed to be
zero too, the estimates are equal: the estimated probability of a tie from `i` to `j` is `X_{+j} / (g - 1)`,
also when some estimates are infinite ([`IsFit.tie_columns`](../../Holland1981/IterativeScaling.lean#L321)), so that nodes 16 and 18 are chosen with the
same probability ([`table7_rho_alpha_zero`](../../Holland1981/Sampson.lean#L393)). The paper may mean this, since it says of earlier analyses that
they assume "that the nonestimated parameters are all zero". Its conclusion stands: the difference under `H₁` is a tenth of the difference -0.254 under `H₃`, and of the opposite
sign.

### E4. Estimates that do not exist, and the convergence of the algorithm

P. 39: "The MLE of `π` is the solution to the system (28), (29), and (30)." This holds when the system
has a solution ([`isMLE_iff`](../../Holland1981/LikelihoodEquations.lean#L173)), and for many digraphs it has none. The paper names one case, `X_{+j} = 0`,
where `β̂_j = -∞` ([`not_isMLE_of_inDegree_eq_zero`](../../Holland1981/LikelihoodEquations.lean#L309)), and its own example is of this kind: in Figure 5
node 1 receives no choices, and p. 47 sets `β̂_1 = -∞`. It is not the only case: for three nodes no
digraph has estimates, and for four nodes 96 of the 4096 digraphs have them (Rinaldo, Petrović and
Fienberg 2010, [arXiv:1010.0745](https://arxiv.org/abs/1010.0745)).

P. 40 says that the algorithm "can be shown to converge to the MLE by using the methods described by
Darroch and Ratcliff (1972)". Their theorem assumes that the constraints, here the observed degrees and
the observed `M`, have a strictly positive solution, which is the case exactly when the estimates exist.
The conclusion holds without this: for every digraph and every start in the family, the algorithm
converges to probabilities `m̂_ij`, `â_ij`, `n̂_ij` that satisfy the likelihood equations and give the
data the least upper bound of the likelihood ([`cycle_tendsto`](../../Holland1981/IterativeScaling.lean#L118)). They are limits of the family, with
zeros where a parameter is infinite, and they are the estimates of Eqs. (22)–(24) when these exist
([`IsMLE.isFit`](../../Holland1981/IterativeScaling.lean#L72)). This makes precise the paper's remark that "iterative scaling automatically adjusts"
for infinite estimates. The proof follows the source's argument with the observed digraph itself, which
satisfies the constraints, in the place of the positive solution. To identify the limit, the observed
digraph is approximated by positive arrays, for which the source's theorem applies (Section 7). Csiszár (1989,
[doi](https://doi.org/10.1214/aos/1176347279), p. 1412) observes that the source's hypothesis is not
needed for convergence, for one set of constraints.

### E5. The scale factors of the algorithm

The source's scale factors are the ratios of the prescribed values of the constraints to the current
values. In the mutual step the factor `L` of Eq. (39) divides by `(g choose 2) - ∑_{i<j} m_ij`, which is
the current value only if the dyads have total mass `(g choose 2)`. After the row and the column steps
the total mass is at most that, and usually less. The algorithm of the paper is therefore not literally
an instance of the source's. It converges all the same: the argument needs only that the denominators
are at least the current values, that they add up to at most the prescribed total, and that one step of
the cycle, here the normalizing one, has the exact values ([`GeneralizedIterativeScaling.exists_tendsto`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Analysis/GeneralizedIterativeScaling.lean#L660)).

### E6. Table 1, the case `ρ = ∞`

Table 1 describes the case `ρ = ∞` as "`X_ij = X_ji` and the graph is symmetric". If the other
parameters are fixed, the limit is concentrated on one symmetric digraph, the complete one
([`table1_symmetric_complete`](../../Holland1981/SpecialCases.lean#L406)). A nondegenerate limit needs `θ → -∞` at the same time: for
`θ = τ - ρ / 2` the limit has independent undirected edges with the log-odds
`2τ + α_i + β_i + α_j + β_j` ([`table1_symmetric_limit`](../../Holland1981/SpecialCases.lean#L437)). The formalization proves the paper's
description in a form that covers all choices of `θ`: the probability of a symmetric digraph tends to
one, uniformly in `θ` ([`table1_symmetric`](../../Holland1981/SpecialCases.lean#L374)).

### E7. The identifying constraint

P. 36 calls `α_+ = β_+ = 0` "the identifying constraint". With it the distribution determines the
parameters if there are at least three nodes ([`p1_injOn`](../../Holland1981/P1.lean#L201)). With two nodes it does not: only `α_1 - β_1`
is determined ([`not_injOn_p1_two`](../../Holland1981/P1.lean#L238)). Likewise Eq. (14) is "a more general family" than Eq. (8) (p. 37)
only for at least three nodes ([`exists_not_p1`](../../Holland1981/P1.lean#L133)); with two nodes every distribution of Eq. (14) is a
`p₁` distribution ([`exists_p1_eq_two`](../../Holland1981/P1.lean#L152)).

### E8. The trends of Table 2

P. 42: the averages of the means over the two cases with the same `g` decrease with `g`, and "a similar
trend can be observed in the other A, B-g averages". It holds for the medians and for the two
percentages. The averages of the variances are 3.855, 2.715, 2.735 and 2.155, and increase between
`g = 20` and `g = 30` ([`table2_trend`](../../Holland1981/Hypotheses.lean#L238)). The A cases are nearer to the chi-squared values than the B
cases for the mean, the variance and the second percentage, equally near for the first percentage, and
farther for the median ([`table2_A_B`](../../Holland1981/Hypotheses.lean#L251)).

### E9. The test of Eq. (62)

P. 43: the uniformly most powerful unbiased test of `δ = 0` rejects for values of `Z(x)` that are
extreme in its conditional distribution, and Eq. (62) is offered for a conditional distribution that is
approximately normal. The rule "reject when `|Z - E(Z)|` is large" is the exact test when the
conditional distribution is normal ([`equation62`](../../Holland1981/ConditionalTests.lean#L228)), and for any other symmetric distribution, which is not
formalized. For other distributions the two cut-off values need not be at equal distances from the mean.

### E10. The degrees of freedom of `τ²(max)`

P. 44: "the degrees of freedom for `τ²(max)` are 16 - 1 - 5 = 10". The number is the rank of the
conditional covariance matrix of the triad census. It is at most ten for every digraph
([`rank_censusCovariance_le`](../../Holland1981/TriadCensus.lean#L670)), and it is ten for some digraphs with six nodes
([`exists_rank_censusCovariance_eq`](../../Holland1981/TriadCensus.lean#L804)). It is smaller for others: when no other digraph has the same five
summary statistics, or few do. For the statistic to have the chi-squared distribution with ten degrees
of freedom, the rank must be ten and the triad census conditionally normal, which the paper assumes.

### E11. Figure 3

The headings of the margins are interchanged: the row sums, which are the out-degrees, are printed under
`X_{+j}`, and the column sums on the line of `X_{i+}` ([`figure3_margins`](../../Holland1981/Simulation.lean#L156)). Two of the null expected
values are slightly off ([`figure3_statistics`](../../Holland1981/Simulation.lean#L195), [`data.py`](numerics/data.py)): in case 1 `E(M)` given the
out-degrees is 5.222, printed 5.20, and in case 2 `E(V(in))` is 1.767, printed 1.78. The comparisons of
p. 39 hold ([`figure3_comparisons`](../../Holland1981/Simulation.lean#L213), [`figure3_near`](../../Holland1981/Simulation.lean#L230)).

### E12. Table 8 and p. 47

The difference between the observed and the expected number of the triads 030C is `1 - .62 = .38`,
printed `.36` ([`table8_differences`](../../Holland1981/Sampson.lean#L766)). P. 47 gives the odds ratio 10.0 for the estimate 2.30 of Eq. (66).
It is 9.94 ([`equation66_sampson`](../../Holland1981/Sampson.lean#L661)); 10.0 is the exponential of the rounded 2.30.

### E13. The statistic `R(x, y)`

P. 49 prints `R(x, y) = ∑_{i<j} x_ij y_ji`. The sum must run over all `i ≠ j`: the terms of Eq. (73)
with the coefficients `ρ_{12ij}`, `i ≠ j`, become this sum under the restriction that they are equal, and
the distribution must not depend on the numbering of the nodes. The formalization takes the sum over
`i ≠ j` ([`Defs.lean`](../../Holland1981/Defs.lean), [`equation79`](../../Holland1981/Bivariate.lean#L397)).

### E14. Other misprints

- P. 39: "`n_ij = n_ji` for `i < j`", for `i > j`. Case 4 of Figure 3 "is the same as case 3 except that
  `ρ = -2`", but `θ` differs too, -0.42 for -1.67.
- P. 41, before Eq. (59): `n_in*` for `n_ij*`.
- P. 44: "given `M`, `X`, `V(in)`", for `X̄`.
- P. 48: relations are "mutually exclusive" if `X_ij = 1` implies `Y_ij = 0`, and `X_ij = 0` implies
  `Y_ij = 1`. The two together say that they are complementary; the first alone is what the name says.
- Eq. (67): the last sum has `y_+` for `y_{+j}`. Eqs. (67) and (79): the sums of the terms `β_j x_{+j}` are
  over `i`.
- Eq. (73): the left side is `P(X = x, Y = x)`, for `P(X = x, Y = y)`; the ranges of two sums are
  "`i ≠ 1`" and "`i ≠`", for `i ≠ j`; and the indices `ij` of a coefficient `ψ₁₂` are missing.
- Table 7: the caption refers to the data in Figure 4. They are in Figure 5.

In the definition of an intransitivity on p. 44, "`X_ij = 1`, `X_jk = 1` but `X_ik = 0`", the nodes `i`, `j`
and `k` are those of a triad, so distinct: with `i = k` every mutual pair would count twice
([`intransitivities`](../../Holland1981/TriadCensus.lean#L289)).

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| p. 36, the constraint `α_+ = β_+ = 0` identifies the parameters | at least three nodes | [`not_injOn_p1_two`](../../Holland1981/P1.lean#L238) | [`p1_injOn`](../../Holland1981/P1.lean#L201) |
| p. 37, Eq. (14) is more general than Eq. (8) | at least three nodes | with two nodes the parameters `ρ`, `θ` and `α_1 - β_1` give all positive distributions of one dyad | [`exists_not_p1`](../../Holland1981/P1.lean#L133) |
| pp. 36 and 48, Eqs. (14)–(16) and (73) | the probabilities of the values of a dyad are positive. P. 48 considers relations for which some are zero, just before Eq. (73) | the logarithms are not defined | `IsPositive`; the hypothesis `hq` of [`equation73`](../../Holland1981/Bivariate.lean#L319) |
| p. 41, Eq. (54) | `0 < X_{i+} < g - 1` for all `i` | the estimate of `α_i` is infinite; that of the probability is still `X_{i+} / (g - 1)` | [`exists_isMLE_H₀_iff`](../../Holland1981/ClosedForms.lean#L48), [`IsFit.tie_H₀`](../../Holland1981/IterativeScaling.lean#L295) |
| p. 46, Eq. (66) | `M`, `A` and `N` are positive | the estimate of `ρ` or `θ` is infinite | [`equation66`](../../Holland1981/ClosedForms.lean#L250) |

## 5. Redundant hypotheses

None of the paper's hypotheses was found to be redundant.

## 6. How the formalization reads the paper

- **Digraphs.** The nodes are `Fin g`, and an adjacency matrix is a function to `Bool` with a false
  diagonal ([`AdjMatrix`](../../palomar/Holland1981/Challenge.lean#L32)). `g` is any natural number; the statements assume a lower bound on it only
  where they need one.
- **The null expected values.** Eqs. (6) and (7) are stated as averages over the digraphs with the
  out-degrees of the data, which the null model makes equally likely ([`equation6`](../../Holland1981/NullModel.lean#L171), [`equation7`](../../Holland1981/NullModel.lean#L232)).
- **The arrays `m`, `a`, `n`.** They are full arrays with zero diagonals, as on p. 39 ([`Tables`](../../palomar/Holland1981/Challenge.lean#L107),
  [`IsDyadLaw`](../../palomar/Holland1981/Challenge.lean#L142)). A random digraph has independent dyads with these probabilities when [`HasDyads`](../../palomar/Holland1981/Challenge.lean#L117) holds.
- **Infinite parameters.** The parameters are real. The cases `ρ = ±∞` of Table 1 and `β̂_j = -∞` are
  read as limits ([`table1_symmetric`](../../Holland1981/SpecialCases.lean#L374), [`table1_asymmetric`](../../Holland1981/SpecialCases.lean#L469), [`IsFit`](../../Holland1981/IterativeScaling.lean#L24), [`IsSampsonFit`](../../Holland1981/Sampson.lean#L71)).
- **Estimates.** [`IsMLE`](../../palomar/Holland1981/Challenge.lean#L179) is a maximum of the likelihood over a hypothesis, attained at finite
  parameters. [`IsFit`](../../Holland1981/IterativeScaling.lean#L24) is a limit of the family that attains the least upper bound of the likelihood; it
  is unique ([`IsFit.unique`](../../Holland1981/IterativeScaling.lean#L62)), and Eq. (60) is stated for it ([`equation59`](../../Holland1981/Hypotheses.lean#L124)), so that it applies to
  Sampson's data.
- **The likelihood ratio** `λ` is the ratio of the least upper bounds of the likelihood under the two
  hypotheses ([`likelihoodRatio`](../../Holland1981/Hypotheses.lean#L87)).
- **The algorithms** start from any member of the family, or of the submodel, as on p. 40. The entries of
  a row or a column without ties vanish after one cycle ([`cycle_eq_zero_of_inDegree`](../../Holland1981/IterativeScaling.lean#L131), for a column). In the
  later cycles their factors are `0 / 0`, which is zero in Lean.
- **Tests** are functions with values in `[0, 1]`, the probability of rejection. The uniformly most
  powerful unbiased test of p. 41 is the two-sided one, against `ρ ≠ 0`, with rejection probabilities at
  the two cut-off values chosen as in Lehmann's theorem ([`IsConditionalTest`](../../palomar/Holland1981/Challenge.lean#L267)). For p. 41 the alternative
  is `H₂` without `H₀`.
- **Independence of entries.** In Table 1, "iid" is the independence of the entries off the diagonal,
  with the stated probabilities ([`HasTies`](../../Holland1981/SpecialCases.lean#L22)).
- **"Tend to be zero", "vary widely".** That the out-degree "will tend to be zero or small" for a large
  negative `α_i` (p. 37) is a limit of probabilities ([`outDegree_rows_limits`](../../Holland1981/SpecialCases.lean#L542)). The apparent correlation of two
  independent digraphs with the same `β_j` that "vary widely" (p. 48) is the covariance over the pairs of
  nodes of the two probabilities of a tie: it is positive for zero productivities
  ([`expectEntryCovariance_pos`](../../Holland1981/Bivariate.lean#L83)), and positive for arbitrary productivities when the `β_j` vary enough
  ([`eventually_expectEntryCovariance_pos`](../../Holland1981/Bivariate.lean#L118)).
- **The triad census** counts, for each of the 16 triads of Figure 4, the sets of three nodes whose
  digraph is isomorphic to it ([`triadCensus`](../../Holland1981/TriadCensus.lean#L107)).
- **The chi-squared distribution** with `k` degrees of freedom is the gamma distribution with shape
  `k / 2` and rate `1 / 2` ([`chiSquared`](../../Holland1981/Hypotheses.lean#L153)).
- **Printed numbers** are proved to the printed accuracy, except where Section 3 corrects them.
- **Logarithms** are natural, and `Real.log 0 = 0`.

Corrections of statements: E1 (the values of `ρ̂` and of the odds ratio), E2 (the residuals of the
estimates), E3 (the difference of the estimates), E7 (three nodes), E8 (the variances), E11 and E12 (the
decimals), and E13 (the range of the sum).

## 7. Departures from the paper's proofs

The proofs follow the paper's arguments where it gives them, with one exception.

| Result | The paper's argument | The formalization's | Why it is necessary | Finding |
| --- | --- | --- | --- | --- |
| pp. 40 and 41, the convergence of the two algorithms: [`cycle_tendsto`](../../Holland1981/IterativeScaling.lean#L118), [`cycle_H₁_tendsto`](../../Holland1981/IterativeScaling.lean#L152), [`cycle_H₂_tendsto`](../../Holland1981/IterativeScaling.lean#L169), [`tieCycle_tendsto`](../../Holland1981/IterativeScaling.lean#L229) | "by using the methods described by Darroch and Ratcliff (1972)" | the same method with three changes. The observed digraph takes the place of a positive solution of the constraints. The denominators may exceed the current values. The iterates converge to any of their cluster points, because its divergence from them decreases to zero, and approximations of the digraph by positive arrays show that this limit is the one of the model | the estimates need not exist, as for the paper's own data, and then the limit has zeros and does not have the form of the model, on which the source's last step rests; and the scale factor `L` of Eq. (39) does not divide by the current value | E4, E5 |

The two theorems of the source, [`External.DarrochRatcliff1972.theorem1`](../../Holland1981/External/DarrochRatcliff1972/Convergence.lean#L156) and `corollary2`, are cases of the
same general theorem, so their proofs end in the same way: with the divergence of a cluster point, where
the source shows that all cluster points are solutions of the form of the model, of which there is one.
The bound for the decrease of the divergence is `∑ (√u_i - √v_i)²`, where the source has a quadratic form.

For several claims the paper gives no argument, or only names a method, and the formalization supplies
one:

- **Eqs. (6) and (7)**, and the special cases of **Table 1**: by the independence of the rows, by the
  factorization of the probabilities of a dyad, and by limits.
- **The identifying constraint** (p. 36): by comparison of the natural parameters of two pairs with a
  common node.
- **The numbers for Sampson's data** (Tables 4 and 7, the likelihood ratio). The paper computes them by its
  algorithm. The formalization takes a member of the family with rational factors, checks in integers that
  it satisfies the likelihood equations up to `10⁻¹⁵`, and bounds the distance of the estimates from it by
  the relative entropy of the dyads.
- **The sixteen triads** (Figure 4): by enumeration of the 64 digraphs with three nodes.
- **The chi-squared law of `τ²(max)`** (p. 44): the maximum is a sum of squares of standard normal
  variables, as many as the rank of the covariance matrix.

## 8. What each result depends on

From [`scripts/Audit.lean`](../../scripts/Audit.lean). Every result depends only on the axioms [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
[`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), or on some of them. The results not listed use no result from prior
work.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| pp. 40 and 41, the first algorithm, also without the mutual step and without the column step | [`cycle_tendsto`](../../Holland1981/IterativeScaling.lean#L118), [`cycle_H₁_tendsto`](../../Holland1981/IterativeScaling.lean#L152), [`cycle_H₂_tendsto`](../../Holland1981/IterativeScaling.lean#L169) | Darroch and Ratcliff 1972, in the general form [`GeneralizedIterativeScaling.exists_tendsto`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Analysis/GeneralizedIterativeScaling.lean#L660) and [`GeneralizedIterativeScaling.eq_of_tendsto`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Analysis/GeneralizedIterativeScaling.lean#L760) |
| p. 40, the second algorithm, for `ρ = 0` | [`tieCycle_tendsto`](../../Holland1981/IterativeScaling.lean#L229) | the same |
| Table 4, Table 5, and the equal `β̂_j` of nodes with equal degrees in Table 7 | [`table4_values`](../../Holland1981/Sampson.lean#L459), [`table4_margins`](../../Holland1981/Sampson.lean#L475), [`residuals_sampson`](../../Holland1981/Sampson.lean#L597), [`table7_beta_monotone`](../../Holland1981/Sampson.lean#L335) | the same, for the uniqueness of the estimates and for the margins |
| p. 47, the equal estimates for nodes 16 and 18 when `ρ = 0` and `α_i = 0` | [`table7_rho_alpha_zero`](../../Holland1981/Sampson.lean#L393) | the same, for the existence of the estimates |
| p. 41, the test of `H₀` against `H₂` | [`isUMPUnbiasedTest_mutuals`](../../Holland1981/ConditionalTests.lean#L101) | Lehmann 1959: [`External.Lehmann1959.theorem3`](../../Holland1981/External/Lehmann1959/UnbiasedTests.lean#L405), [`External.Lehmann1959.exists_isConditional`](../../Holland1981/External/Lehmann1959/UnbiasedTests.lean#L154) |
| p. 43, the test of `δ = 0` | [`isUMPUnbiasedTest_p2`](../../Holland1981/ConditionalTests.lean#L180) | the same |

[`route_check.py`](../../scripts/route_check.py) compares the results that each proof uses with those from
which the paper derives the claim, listed in [`paper_routes.tsv`](paper_routes.tsv). They are the same
except for the differences recorded in [`route_differences.tsv`](route_differences.tsv), each with its
reason: uses that the paper leaves implicit, and results that it cites in passing.

## 9. Not formalized

- The chi-squared distribution with one degree of freedom as the reference of the likelihood ratio
  statistic for `ρ = 0`. P. 41 says that "the standard theory does not apply in this case" and that the
  authors "have not explored the theoretical analysis"; the paper supports the approximation by
  simulations. For the test of `H₂` against `H₃` it has none: "We have not explored the behavior of this
  test statistic" (p. 42). Whether the limits hold is an open question (Section 10). The formalization
  has the numbers of parameters, the summary of the simulations, and the comparison of 30.41 with the
  tail of the distribution.
- The simulations of Table 2, whose results are taken as data.
- The conditional asymptotic normality of the triad census, which p. 44 assumes.
- The approximate conditional moments of the triad census by the method of Holland and Leinhardt (1975):
  the expected values of Table 8, and the values of `τ(intran)` and `τ²(max)` in Table 3, are taken from
  the paper. What it computes from them is checked.
- The substantive interpretation of the parameters and of the data, the choice of the blocks by White,
  Boorman and Breiger, and the comparison with Newton's method as a way to compute the estimates.

## 10. The paper in the literature

The search was made on 2026-12-26, in Crossref, arXiv, GitHub, the Palomar registry, the Archive of
Formal Proofs and the web. Works marked † are known here only from their abstract or catalogue record.
The discussion of the paper (JASA 76, pp. 51–65) was not available; what is said about it is taken from
the [report](https://github.com/formal-network-science/lean4-holland1983) on Holland, Laskey and
Leinhardt (1983) in this collection, whose author read it.

### Before the paper

- **Random choices.** Katz and Wilson (1956), [doi](https://doi.org/10.1007/BF02289141) †, give the
  variance of the number of mutual pairs when each node chooses at random, with fixed or free numbers of
  choices. Holland and Leinhardt (1970), [doi](https://doi.org/10.1086/224954) †, treat the means and
  variances of measures based on triads.
- **The triad census.** Holland and Leinhardt (1976), [doi](https://doi.org/10.2307/270703), read in the
  [report of 1974](https://doi.org/10.3386/w0044), define the census of the 16 triads and
  give the weighting vectors of `M`, `X_{++}`, the sums of squares of the degrees and the numbers of
  transitive and intransitive triples. Wasserman (1977),
  [doi](https://doi.org/10.1080/0022250X.1977.9989865), read in the
  [report of 1975](https://doi.org/10.3386/w0113), gives the mean and the covariance matrix of the census
  for uniform digraphs, also with given out-degrees.
  Holland and Leinhardt (1978), [doi](https://doi.org/10.1177/004912417800700207) †, introduce
  `τ²(max)` as an omnibus test.
- **Iterative scaling.** Darroch and Ratcliff (1972), [doi](https://doi.org/10.1214/aoms/1177692379),
  prove the convergence of generalized iterative scaling (Section 2). It is a case of the cyclic
  I-projections of Csiszár (1975), [doi](https://doi.org/10.1214/aop/1176996454) †, as Csiszár (1989),
  [doi](https://doi.org/10.1214/aos/1176347279), shows.
- **Many parameters.** Haberman (1977), [doi](https://doi.org/10.1214/aos/1176344001) †, gives conditions
  under which the tests of log-linear models keep their chi-squared limits when the table grows and
  the expected counts stay small.

The paper adds the exponential family with parameters for reciprocity and for the productivity and
attractiveness of the nodes, its estimation by iterative scaling, the tests of reciprocity and of
differential attractiveness within it, its use as the null model of the triad census, and its form for
two relations.

### Concurrent work

- Fienberg and Wasserman (1981), [doi](https://doi.org/10.2307/270741), written with knowledge of the
  paper, represent `p₁` as the log-linear model of no three-factor interaction in a table with four
  dimensions, which standard programs fit. They say that the test of `ρ = 0` "appears to satisfy" the
  conditions of Haberman (1977), while those with `g - 1` degrees of freedom do not, though they expect
  all to behave roughly as chi-squared for moderate `g` (p. 168).
- The discussion of the paper: Breiger ([doi](https://doi.org/10.1080/01621459.1981.10477599)), Fienberg
  and Wasserman ([doi](https://doi.org/10.1080/01621459.1981.10477600)), Frank
  ([doi](https://doi.org/10.1080/01621459.1981.10477601)) and Haberman
  ([doi](https://doi.org/10.1080/01621459.1981.10477602)), with a rejoinder
  ([doi](https://doi.org/10.1080/01621459.1981.10477603)). Haberman doubts that the likelihood ratio of
  `ρ = 0` has a chi-squared limit, and allows that the approximation may hold tolerably well (pp. 60–61).
  The authors expect the approximation to be correct under some conditions on the other parameters (p.
  64), and extend `p₁` by blocks of nodes.

### Since the paper

- **Corrections.** Holland, Laskey and Leinhardt (1983),
  [doi](https://doi.org/10.1016/0378-8733(83)90021-7), correct the value 3.10 of `ρ̂` on p. 45 to 3.14 (E1).
- **Existence of the estimates.** Rinaldo, Petrović and Fienberg (2010),
  [arXiv:1010.0745](https://arxiv.org/abs/1010.0745), characterize the existence of the estimates of `p₁` by
  a polyhedral cone of sufficient statistics, decide it for a digraph by a linear program, and count the
  digraphs with estimates for small `g` (E4). Their article of 2013,
  [doi](https://doi.org/10.1214/12-AOS1078), treats undirected graphs, and `p₁` in its supplement, which was
  not available. According to Feng, Jin, Tian and Yan (2026, below), Theorem 1.5 of the supplement gives
  two conditions on the adjacency matrix, necessary and sufficient, that are hard to check.
- **The likelihood ratio.** Wasserman and Weaver (1985),
  [doi](https://doi.org/10.1016/0022-2496(85)90003-3), say that the standard theory fails for all the
  tests within `p₁` except that of `ρ = 0`, since their degrees of freedom grow with the network
  (p. 409). Wang and Wong (1987), [doi](https://doi.org/10.1080/01621459.1987.10478385), write of evidence
  that the asymptotic distribution may not be chi-squared, since the number of parameters grows (p. 13).
  Yan, Leng and Zhu (2016, below) expect the chi-squared approximation for `ρ = 0` to be good, without
  proof. Yan, Li, Xu, Yang and Zhu (2025), [doi](https://doi.org/10.1080/01621459.2025.2488477),
  [arXiv:2311.05806](https://arxiv.org/abs/2311.05806), prove such limits for undirected graphs, in the
  beta-model. In the model of Bradley and Terry they show that the chi-squared limit fails for a specified
  null hypothesis on a fixed number of parameters. They call the paper's approximation a conjecture that is
  not resolved. For directed graphs with `ρ = 0`, Pan, Wang and Yan,
  [arXiv:2502.09865](https://arxiv.org/abs/2502.09865), a preprint, claim that the likelihood ratio of a
  growing number of parameters has a normal limit, as Fienberg and Wasserman had suggested, and that for a
  specified hypothesis on a fixed number of the `α_i` it is not asymptotically chi-squared. No proof and no
  refutation of the chi-squared limit for `ρ = 0` in `p₁` was found.
- **Consistency of the estimates.** For `ρ = 0`, Yan, Leng and Zhu (2016),
  [doi](https://doi.org/10.1214/15-AOS1343), [arXiv:1408.1156](https://arxiv.org/abs/1408.1156), prove that
  the estimates of the `α_i` and `β_j` are consistent and asymptotically normal. For `p₁` the simulations of
  Yan and Leng (2015), [doi](https://doi.org/10.4310/SII.2015.v8.n3.a1) †, suggest the same. Yan, Li and
  Zhang, [arXiv:2605.00771](https://arxiv.org/abs/2605.00771), a preprint of May 2026, claim that the
  estimates exist with probability tending to one and are consistent, and that the common parameters have a
  normal limit whose bias is of the order of the standard error, in a model that contains `p₁`, under an
  assumption on the inverse of the Hessian. Dzemski (2019),
  [doi](https://doi.org/10.1162/rest_a_00805), proves normal limits after a correction of the bias, for the
  reciprocity parameter and for the number of transitive triangles, in a probit model with the effects of
  `p₁` (read in the working paper).
- **Other estimators of `ρ`.** Feng and Leng, [arXiv:2507.21469](https://arxiv.org/abs/2507.21469) †,
  condition on the degrees in a generalization of `p₁`. Feng, Jin, Tian and Yan (2026),
  [doi](https://doi.org/10.1080/01621459.2026.2736314),
  [arXiv:2601.01325](https://arxiv.org/abs/2601.01325), prove limit theorems for an estimator and a test
  from counts of cycles. Feng, Tian and Yan, [arXiv:2601.06481](https://arxiv.org/abs/2601.06481), a
  preprint of January 2026, use ratios of triples of dyads, and call the consistency of the maximum
  likelihood estimates of `p₁` a "long-standing open problem".
- **Exact conditional tests**, the tests of p. 41 and p. 43 without a normal approximation. Snijders
  (1991), [doi](https://doi.org/10.1007/BF02294482) †, simulates digraphs with given degrees to test
  reciprocity. Petrović, Rinaldo and Fienberg (2010), [doi](https://doi.org/10.1090/conm/516/10180),
  [arXiv:0909.0073](https://arxiv.org/abs/0909.0073),
  describe the moves (a Markov basis) that connect the digraphs with the same sufficient statistics of
  `p₁`, and Gross, Petrović and Stasi (2017), [doi](https://doi.org/10.1007/s10463-016-0560-2) †, generate
  them as needed. McDonald, Smith and Forster (2007),
  [doi](https://doi.org/10.1016/j.socnet.2006.04.003) †, simulate the triad census given the degrees and
  the number of mutual pairs. Pelican and Graham (2026),
  [doi](https://doi.org/10.1093/restud/rdag089) †, give exact, locally best tests of independent links
  against interdependent ones, given the degrees, a question close to that of `δ = 0` in Eq. (61).
- **The triad census.** Nowicki (1989), [doi](https://doi.org/10.1080/15326348908807104) †, proves that the
  counts of the triads are jointly asymptotically normal in random digraphs. No such theorem given the
  degrees was found. Sah and Sawhney (2023), [doi](https://doi.org/10.1112/S0010437X23007364) †, prove it for
  the number of copies of a connected graph other than a star in dense random regular graphs, which are
  undirected.
- **The algorithm.** Wang and Wong (1987, p. 13) report that their extension of it, with blocks of nodes,
  is often faster without the exponents 1/2, and conjecture that it then does not always converge. For
  `p₁` they refer to the comment of Fienberg and Wasserman.
- **Extensions of `p₁`.** Blocks of nodes: Holland, Laskey and Leinhardt (1983), Wang and Wong (1987).
  Several relations: Fienberg, Meyer and Wasserman (1985),
  [doi](https://doi.org/10.1080/01621459.1985.10477129) †, by log-linear models. Random effects of the nodes
  and covariates: van Duijn, Snijders and Zijlstra (2004),
  [doi](https://doi.org/10.1046/j.0039-0402.2003.00258.x) †, whose model `p₂` is not the `p₂` of Eq. (61).
- **Dependent dyads**, which the paper leaves aside. Frank and Strauss (1986),
  [doi](https://doi.org/10.1080/01621459.1986.10478342) †, introduce Markov graphs, and Wasserman and
  Pattison (1996), [doi](https://doi.org/10.1007/BF02294547) †, exponential families with general statistics
  of the network, of which Eq. (61) is a case.

### Formalizations

One formalization of a part of the paper was found, by the maintainer of this repository:

- [lean4-holland1983](https://github.com/formal-network-science/lean4-holland1983) formalizes Holland,
  Laskey and Leinhardt (1983). It proves the form of `p₁` with independent dyads and the expected number of
  mutual pairs of Eq. (6), and takes from this repository the bounds for the likelihood that give the
  likelihood ratio 30.41 and the estimate 3.153 for Sampson's data. It also proves the convergence of
  iterative proportional fitting for the log-linear form of `p₁` of Fienberg and Wasserman. Some proofs of
  this repository adapt code written for it ([`CREDITS.md`](CREDITS.md)).

Related, and not used for the proofs:

- [TauCeti](https://github.com/TauCetiProject/TauCeti) and
  [StatLean](https://github.com/StatLean/Stat-Lean) prove, in Lean 4, the theorem on uniformly most
  powerful unbiased tests for general sample spaces.
- TauCeti and [formal-papers-2024](https://github.com/google-deepmind/formal-papers-2024) prove, in Lean 4,
  the convergence of iterative proportional fitting for the two margins of a table (the algorithm of
  Sinkhorn), TauCeti with a rate.
- [formal-papers](https://github.com/google-deepmind/formal-papers) and
  [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) define exponential random
  graph models in Lean 4, the first of undirected graphs, the second also of directed ones.

No formalization of generalized iterative scaling, with its general constraints, or of the triad census
was found.

## 11. What's next

### Open directions

- **The null distribution of the likelihood ratio for `ρ = 0`** (pp. 41–42), the paper's own question.
  The aim is its limit as `g` grows, with conditions on the `α_i` and `β_j`. What stands in the way is that
  the number of the other parameters, `2g - 1`, grows with `g`, and so does the total error of their
  estimates. The closest step is the claim of Yan, Li and Zhang (Section 10) on the estimate of `ρ`. For the
  test of `H₂` against `H₃`, with `g - 1` degrees of freedom, the number of tested parameters grows too, and
  the natural statement is a normal limit after centering, which is claimed only for the model `ρ = 0`.
- **The consistency of the estimates** in `p₁`, with conditions on the parameters only: the claim of Yan, Li
  and Zhang assumes a property of the inverse of the Hessian. The degrees of a digraph with reciprocity are
  correlated, and the approximation of this inverse that serves for `ρ = 0` does not apply as it is.
- **The conditional distribution of the triad census** (p. 44). The aim is a central limit theorem for the
  census given `M` and the degrees, or given the five summary statistics, with a condition under which
  the rank of the covariance matrix is ten (E10). It would justify `τ(w)` and `τ²(max)` as tests of `p₁`.
- **Existence of the estimates.** The known criteria (Section 10) are a linear program and two conditions
  that are hard to check. The aim is a criterion that can be read from the digraph, and a sharp condition
  on the parameters under which the estimates exist with probability tending to one.
- **The speed of the algorithm.** [`cycle_tendsto`](../../Holland1981/IterativeScaling.lean#L118) gives no rate. In the numerical checks
  ([`iterative_scaling.py`](numerics/iterative_scaling.py)) the error decreases geometrically for
  Sampson's data, and like the inverse of the number of cycles for some digraphs with four nodes. A bound
  on the error after `k` cycles would give a stopping rule, which E1 shows to be of practical use. For
  iterative proportional fitting such rates are known (Qu, Galichon, Gao and Ugander,
  [arXiv:2310.00260](https://arxiv.org/abs/2310.00260) †; Eckstein and Lakhal,
  [arXiv:2502.20264](https://arxiv.org/abs/2502.20264) †).
- **A tractable family with dependent dyads** (p. 43): a statistic `Z(x)` of the triads for which the
  normalizing constant of Eq. (61) can be computed with the `α_i` and `β_j` free. If they are zero, every
  function of `M` and `X_{++}` will do.

### Simpler proofs

- **Eq. (79).** The paper derives it from Eq. (73) by restricting the coefficients. It also follows
  directly: under the restrictions the probabilities of a dyad are exponentials of the terms of Eq. (79),
  and Eq. (72) multiplies them. This uses Eq. (73) for a single dyad only. The formalization follows the
  paper.
- **The uniqueness of the limit of the algorithm** (E4). The divergence of the limit from the approximations
  of another fit is a difference of log-likelihoods, which tends to zero. So two fits are equal, without
  the derivative of the likelihood ([`IsFit.unique`](../../Holland1981/IterativeScaling.lean#L62)).

### The formalization

- [`Holland1981/Basic/`](../../Holland1981/Basic) holds general results that Mathlib could take:
  - the chi-squared law of projections of Gaussian vectors and of the maximal standardized linear
    combination (`Probability/ChiSquared`);
  - the moments of the gamma law, and bounds for the chi-squared law with one degree of freedom
    (`Probability/ChiSquaredOne`).
- The library NetworkScience holds others that Mathlib could take, in the files of `NetworkScience/ForMathlib/`:
  - the convergence of generalized iterative scaling to a nonnegative solution of the constraints
    ([`NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Analysis/GeneralizedIterativeScaling.lean));
  - the maximum likelihood estimates of finite exponential families
    ([`NetworkScience.ForMathlib.Probability.FiniteExponentialFamily`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/FiniteExponentialFamily.lean));
  - the chi-squared law of sums of squares ([`NetworkScience.ForMathlib.Probability.ChiSquared`](https://github.com/formal-network-science/lean4-netsci/blob/78578cc6543a9511477437727cc330846bf55712/NetworkScience/ForMathlib/Probability/ChiSquared.lean)).
- [`Holland1981/External/`](../../Holland1981/External) holds the theorems of Darroch and Ratcliff and of
  Lehmann. The second is for finite sample spaces, which cover every test on graphs with a given set of
  nodes. For general sample spaces it needs the conditional distributions that TauCeti and StatLean
  use.
- The definitions of the digraph, its degrees, its dyads and its triad census could serve other papers on
  directed random graphs.
