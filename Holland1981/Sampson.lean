module

public import Holland1981.Simulation
public import Holland1981.TriadCensus

/-! # Section 4: an empirical example

The friendship data of Sampson among the 18 members of a monastery, and their fit by the `p₁`
distribution. The nodes `1, …, 18` of the paper are `0, …, 17` here. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology MeasureTheory ProbabilityTheory

/-! ### The data -/

/-- **Figure 5, the margins** (`holland1981:fig:5:margins`), p. 45. -/
theorem sampson_margins :
    outDegree sampson = ![4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3] ∧
      inDegree sampson = ![0, 6, 4, 2, 4, 2, 2, 6, 4, 6, 2, 2, 5, 1, 2, 3, 2, 3] ∧
      edges sampson = 56 := by
  sorry

/-- **Table 3** (`holland1981:table:3`), p. 44, to the printed accuracy. -/
theorem table3 :
    |meanDegree sampson - 3.11| ≤ 0.005 ∧ |varOut sampson - 0.099| ≤ 0.0005 ∧
      |varIn sampson - 2.99| ≤ 0.005 ∧ mutuals sampson = 15 ∧
      |nullVarIn sampson - 2.54| ≤ 0.005 ∧ |nullMutuals sampson - 5.12| ≤ 0.005 := by
  sorry

/-- **p. 44** (`holland1981:table:3:ratios`): `M` is nearly three times its null expected value, and
`V(in)` is 1.2 times its null expected value. -/
theorem table3_ratios :
    2.9 * nullMutuals sampson < mutuals sampson ∧ mutuals sampson < 3 * nullMutuals sampson ∧
      |varIn sampson / nullVarIn sampson - 1.2| ≤ 0.05 := by
  sorry

/-! ### The estimates of the parameters -/

/-- `t` holds the maximum likelihood estimates of the probabilities of the dyads of Sampson's data
under `H`, and `π` those of the parameters, in the parameterization of p. 47: the estimate of `β₁` is
`-∞`, and the other estimates of the `β_j` sum to zero. The value of `π.β 0` plays no part. -/
structure IsSampsonFit (H : Set (Params 18)) (t : Tables 18) (π : Params 18) : Prop where
  isFit : IsFit H sampson t
  tendsto : TendsToTables (fun s : ℝ ↦ tables { π with β := Function.update π.β 0 s }) atBot t
  sum_α : ∑ i, π.α i = 0
  sum_β : ∑ j with j ≠ 0, π.β j = 0

/-- **p. 47** (`holland1981:table:7:exists`): the estimates exist under `H₃` and under `H₁`, with
`β̂₁ = -∞`, the value required for `p̂_{+1} = X_{+1} = 0`. -/
theorem exists_isSampsonFit : (∃ t π, IsSampsonFit (H₃ 18) t π) ∧ ∃ t π, IsSampsonFit (H₁ 18) t π := by
  sorry

/-- The estimates `α̂_i` of **Table 7** (`holland1981:table:7`), p. 47. -/
noncomputable def table7Alpha : Fin 18 → ℝ :=
  ![1.15, -0.73, -0.30, 0.22, -0.30, 0.22, 0.22, -0.73, -0.30, -0.73, 0.22, 0.22, -0.53, 0.49, 0.22,
    0.48, 0.22, -0.05]

/-- The estimates `β̂_j` of **Table 7** (`holland1981:table:7`), p. 47, for `j ≠ 1`. -/
noncomputable def table7Beta : Fin 18 → ℝ :=
  ![0, 1.25, 0.49, -0.62, 0.49, -0.62, -0.62, 1.25, 0.49, 1.25, -0.62, -0.62, 0.89, -1.53, -0.62,
    -0.25, -0.62, 0]

/-- **Table 7** (`holland1981:table:7:values`), p. 47. The estimates are `ρ̂ = 3.153`, printed 3.14
in the table and 3.10 on p. 45, and `θ̂ = -2.504`, printed -2.50. The printed `α̂_i` and `β̂_j`
are within .012 and .007 of the estimates. -/
theorem table7 {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π) :
    |π.ρ - 3.153| ≤ 0.0005 ∧ |π.θ - -2.504| ≤ 0.0005 ∧ (∀ i, |π.α i - table7Alpha i| ≤ 0.012) ∧
      ∀ j ≠ 0, |π.β j - table7Beta j| ≤ 0.007 := by
  sorry

/-- **p. 45** (`holland1981:table:7:odds-ratio`): a value of 3.10 for `ρ` means that the odds ratio
of Eq. (17) is 22.2. -/
theorem exp_table7 : |Real.exp 3.10 - 22.2| ≤ 0.05 := by
  sorry

/-- The odds ratio of Eq. (17) at the estimates (`holland1981:table:7:odds-ratio-exact`) is 23.4. -/
theorem odds_ratio_sampson {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π)
    {i j : Fin 18} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    |t.m i j * t.n i j / (t.a i j * t.a j i) - 23.4| ≤ 0.05 := by
  sorry

/-- **p. 47** (`holland1981:table:7:beta-monotone`): the estimates `β̂_j` are nearly a monotonic
function of the in-degrees `X_{+j}`. The exception is node 16: it receives as many choices as node
18, and has a smaller estimate. -/
theorem table7_beta_monotone {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π) :
    (∀ j ≠ 0, ∀ k ≠ 0, inDegree sampson j < inDegree sampson k → π.β j < π.β k) ∧
      (∀ j ≠ 0, ∀ k ≠ 0, j ≠ 15 → k ≠ 15 → inDegree sampson j = inDegree sampson k →
        π.β j = π.β k) ∧
      inDegree sampson 15 = inDegree sampson 17 ∧ π.β 15 < π.β 17 := by
  sorry

/-- **p. 47** (`holland1981:table:7:rho-zero`): under `ρ = 0` the estimates of the relative
attractiveness of nodes 16 and 18 differ little, by .026, and in the opposite direction: node 16 is
the more attractive one. The paper says that `ρ = 0` would imply no difference. -/
theorem table7_rho_zero {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₁ 18) t π) :
    |π.β 15 - π.β 17 - 0.026| ≤ 0.001 := by
  sorry

/-- **p. 47** (`holland1981:table:7:alpha-monotone`): the estimates `α̂_i` are not monotonically
related to the out-degrees `X_{i+}`. Node 14 has a smaller out-degree and a larger estimate than node
16. -/
theorem table7_alpha_not_monotone {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π) :
    outDegree sampson 13 < outDegree sampson 15 ∧ π.α 15 < π.α 13 := by
  sorry

/-! ### The fitted values and the residuals -/

/-- The entries of **Table 4** (`holland1981:table:4`), p. 45: `100 p̂_ij`. -/
def table4 : Matrix (Fin 18) (Fin 18) ℤ :=
  !![0, 47, 29, 12, 29, 12, 12, 47, 29, 47, 12, 12, 38, 5, 12, 16, 12, 20;
    0, 0, 23, 12, 23, 12, 12, 33, 23, 33, 12, 12, 28, 6, 12, 19, 12, 18;
    0, 33, 0, 12, 22, 12, 12, 33, 22, 33, 12, 12, 28, 6, 12, 18, 12, 17;
    0, 34, 22, 0, 22, 10, 10, 34, 22, 34, 10, 10, 28, 5, 10, 16, 10, 16;
    0, 33, 22, 12, 0, 12, 12, 33, 22, 33, 12, 12, 28, 6, 12, 18, 12, 17;
    0, 34, 22, 10, 22, 0, 10, 34, 22, 34, 10, 10, 28, 5, 10, 16, 10, 16;
    0, 34, 22, 10, 22, 10, 0, 34, 22, 34, 10, 10, 28, 5, 10, 16, 10, 16;
    0, 33, 23, 12, 23, 12, 12, 0, 23, 33, 12, 12, 28, 6, 12, 19, 12, 18;
    0, 33, 22, 12, 22, 12, 12, 33, 0, 33, 12, 12, 28, 6, 12, 18, 12, 17;
    0, 33, 23, 12, 23, 12, 12, 33, 23, 0, 12, 12, 28, 6, 12, 19, 12, 18;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 0, 10, 28, 5, 10, 16, 10, 16;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 10, 0, 28, 5, 10, 16, 10, 16;
    0, 33, 23, 12, 23, 12, 12, 33, 23, 33, 12, 12, 0, 6, 12, 19, 12, 18;
    0, 35, 21, 9, 21, 9, 9, 35, 21, 35, 9, 9, 28, 0, 9, 14, 9, 15;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 10, 10, 28, 5, 0, 16, 10, 16;
    0, 43, 30, 15, 30, 15, 15, 43, 30, 43, 15, 15, 36, 8, 15, 0, 15, 23;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 10, 10, 28, 5, 10, 16, 0, 16;
    0, 33, 22, 11, 22, 11, 11, 33, 22, 33, 11, 11, 27, 5, 11, 18, 11, 0]

/-- **Table 4, the values** (`holland1981:table:4:values`), p. 45: the printed entries are within one
unit of `100 p̂_ij`, where `p̂_ij = m̂_ij + â_ij`. Most of them are truncated, not rounded. -/
theorem table4_values {t : Tables 18} (h : IsFit (H₃ 18) sampson t) (i j : Fin 18) :
    |100 * (t.m i j + t.a i j) - table4 i j| ≤ 1 := by
  sorry

/-- **Table 4, the margins** (`holland1981:table:4:margins`), p. 45: `p̂_{i+} = X_{i+}` and
`p̂_{+j} = X_{+j}`. -/
theorem table4_margins {t : Tables 18} (h : IsFit (H₃ 18) sampson t) :
    (∀ i, ∑ j, (t.m i j + t.a i j) = outDegree sampson i) ∧
      ∀ j, ∑ i, (t.m i j + t.a i j) = inDegree sampson j := by
  sorry

/-- The entries of **Table 5** (`holland1981:table:5`), p. 46: `100 r_ij`, where
`r_ij = X_ij - p̂_ij`. -/
def table5 : Matrix (Fin 18) (Fin 18) ℤ :=
  !![0, 53, 71, -12, 71, -12, -12, -47, -29, -47, -12, -12, -38, -5, 88, -16, -12, -20;
    0, 0, 77, -12, 77, 88, -12, -33, -23, -33, -12, -12, -28, -6, -12, -19, -12, -18;
    0, 67, 0, -12, -22, -12, 88, 67, -22, -33, -12, -12, -28, -6, -12, -18, -12, -17;
    0, 66, 78, 0, 78, -10, -10, -34, -22, -34, -10, -10, -28, -5, -10, -16, -10, -16;
    0, 67, -22, 88, 0, 88, -12, -33, -22, -33, -12, -12, -28, -6, -12, -18, -12, -17;
    0, 66, -22, -10, -22, 0, 90, -34, -22, -34, 90, -10, -28, -5, -10, -16, -10, -16;
    0, -34, 78, 90, 78, -10, 0, -34, -22, -34, -10, -10, -28, -5, -10, -16, -10, -16;
    0, -33, -23, -12, -23, -12, -12, 0, 77, 67, -12, -12, 72, -6, -12, -19, -12, -18;
    0, -33, -22, -12, -22, -12, -12, 67, 0, -33, 88, -12, -28, -6, -12, 82, -12, -17;
    0, -33, -23, -12, -23, -12, -12, 67, 77, 0, -12, -12, 72, -6, -12, -19, -12, -18;
    0, -34, -22, -10, -22, -10, -10, 66, 78, -34, 0, 90, -28, -5, -10, -16, -10, -16;
    0, -34, -22, -10, -22, -10, -10, 66, -22, 66, -10, 0, 72, -5, -10, -16, -10, -16;
    0, -33, -23, -12, -23, -12, -12, 67, -23, 67, -12, -12, 0, 94, -12, -19, -12, -18;
    0, -35, -21, -9, -21, -9, -9, -35, -21, 65, -9, 91, 72, 0, -9, -14, -9, -15;
    0, 66, -22, -10, -22, -10, -10, -34, -22, -34, -10, -10, 72, -5, 0, -16, -10, 84;
    0, -43, -30, -15, -30, -15, -15, -43, 70, -43, -15, -15, -36, -8, 85, 0, 85, 77;
    0, -34, -22, -10, -22, -10, -10, -34, -22, 66, -10, -10, -28, -5, -10, 84, 0, 84;
    0, -33, -22, -11, -22, -11, -11, -33, -22, 67, -11, -11, -27, -5, -11, 82, 89, 0]

/-- **Table 5** (`holland1981:table:5:values`), p. 46: the residuals are computed from Figure 5 and
from the entries of Table 4. -/
theorem table5_eq (i j : Fin 18) : table5 i j = 100 * entry sampson i j - table4 i j := by
  sorry

/-- **Table 6** (`holland1981:table:6`), p. 46: the numbers of residuals of Table 5 with each tenths
digit, from 9 down to -4, with the digit 0 for the negative residuals only, and their percentages,
rounded, which add up to 101. -/
theorem table6 :
    (fun d : Fin 10 ↦ #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ 10 * (d : ℤ) ≤ table5 e.1 e.2 ∧
        table5 e.1 e.2 < 10 * d + 10 ∧ table5 e.1 e.2 ≠ 0}) = ![0, 0, 0, 0, 0, 1, 17, 18, 14, 6] ∧
      (fun d : Fin 5 ↦ #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ table5 e.1 e.2 ≤ -10 * (d : ℤ) ∧
        -10 * (d : ℤ) - 10 < table5 e.1 e.2 ∧ table5 e.1 e.2 ≠ 0}) = ![22, 126, 48, 32, 5] ∧
      #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ table5 e.1 e.2 ≠ 0} = 289 ∧
      (fun k ↦ round (100 * (![6, 14, 18, 17, 1, 22, 126, 48, 32, 5] : Fin 10 → ℚ) k / 289)) =
        ![2, 5, 6, 6, 0, 8, 44, 17, 11, 2] := by
  sorry


/-- The nodes `j` that **Figure 6** (`holland1981:fig:6`), p. 46, marks with `+` in the row of
`i`. -/
def figure6 : Fin 18 → List (Fin 18) :=
  ![[2, 4, 14], [2, 4, 5], [6], [2, 4], [3, 5], [6, 10], [2, 3, 4], [8, 12], [10, 15], [8, 12],
    [8, 11], [12], [13], [11, 12], [12, 17], [8, 14, 16, 17], [15, 17], [15, 16]]

/-- **Figure 6** (`holland1981:fig:6:codes`), p. 46: the coded residuals of Table 5. The residuals
that are .70 or larger are coded `+`, and none is -.70 or smaller. -/
theorem figure6_codes :
    (∀ i j, i ≠ j → (70 ≤ table5 i j ↔ j ∈ figure6 i)) ∧ ∀ i j, i ≠ j → -70 < table5 i j := by
  sorry

/-- The six most unexpected ties (p. 44): (6, 7), (6, 11), (7, 4), (11, 12), (13, 14) and
(14, 12). -/
def unexpectedTies : Finset (Fin 18 × Fin 18) :=
  {(5, 6), (5, 10), (6, 3), (10, 11), (12, 13), (13, 11)}

/-- **p. 44** (`holland1981:table:5:unexpected`): the residuals of Table 5 range from .94 down to
-.47, the bulk of them are negative, and six of them, those of the unexpected ties, are .90 or
larger. -/
theorem table5_unexpected :
    (∀ i j, i ≠ j → table5 i j ∈ Set.Icc (-47) 94) ∧ table5 12 13 = 94 ∧ table5 0 7 = -47 ∧
      289 < 2 * #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ table5 e.1 e.2 < 0} ∧
      ∀ i j, i ≠ j → (90 ≤ table5 i j ↔ (i, j) ∈ unexpectedTies) := by
  sorry

/-- The blocks of White, Boorman and Breiger, shown by the dashed lines of **Figure 5**
(`holland1981:fig:5:blocks`), p. 45. -/
def sampsonBlock (i : Fin 18) : Fin 3 := if i.1 < 7 then 0 else if i.1 < 14 then 1 else 2

/-- **p. 45** (`holland1981:table:5:blocks`): except for (6, 11), the six unexpected ties are within
the blocks, and except for (13, 14) they are not reciprocated. -/
theorem unexpectedTies_blocks (e : Fin 18 × Fin 18) (he : e ∈ unexpectedTies) :
    sampson.1 e.1 e.2 = true ∧ (sampsonBlock e.1 = sampsonBlock e.2 ↔ e ≠ (5, 10)) ∧
      (sampson.1 e.2 e.1 = true ↔ e = (12, 13)) := by
  sorry

/-- The residuals of the maximum likelihood estimates (`holland1981:table:5:exact`), without the
truncation of Table 4. The residuals of the six unexpected ties are the largest. Those of (13, 14)
and (14, 12) are above .90, and the other four are .893. The ties marked in Figure 6 are those with
a residual of at least .70, but for (16, 9), whose residual is .698. -/
theorem residuals_sampson {t : Tables 18} (h : IsFit (H₃ 18) sampson t) :
    (∀ i j, i ≠ j → (i, j) ∉ unexpectedTies → entry sampson i j - (t.m i j + t.a i j) < 0.89) ∧
      (∀ e ∈ unexpectedTies, 0.89 < entry sampson e.1 e.2 - (t.m e.1 e.2 + t.a e.1 e.2)) ∧
      (∀ e ∈ unexpectedTies, 0.9 ≤ entry sampson e.1 e.2 - (t.m e.1 e.2 + t.a e.1 e.2) ↔
        e = (12, 13) ∨ e = (13, 11)) ∧
      (∀ i j, i ≠ j → (0.7 ≤ entry sampson i j - (t.m i j + t.a i j) ↔
        j ∈ figure6 i ∧ (i, j) ≠ (15, 8))) ∧
      ∀ i j, i ≠ j → entry sampson i j - (t.m i j + t.a i j) ∈ Set.Icc (-0.477) 0.937 := by
  sorry

/-! ### Reciprocity -/

/-- **p. 47** (`holland1981:eq:66:sampson`): for Sampson's data the estimate of Eq. (66) is 2.30, and
the odds ratio is 9.94, printed 10.0. -/
theorem equation66_sampson :
    mutuals sampson = 15 ∧ asymmetrics sampson = 26 ∧ nulls sampson = 112 ∧
      |Real.log (4 * 15 * 112 / 26 ^ 2) - 2.30| ≤ 0.005 ∧
      |(4 * 15 * 112 / 26 ^ 2 : ℝ) - 9.94| ≤ 0.005 := by
  sorry

/-- **p. 47** (`holland1981:llr:sampson`): the value of the log-likelihood ratio statistic for the
test of `H₁` against `H₃` is 30.41. -/
theorem llr_sampson :
    |-2 * Real.log (likelihoodRatio (H₁ 18) (H₃ 18) sampson) - 30.41| ≤ 0.005 := by
  sorry

/-- **p. 47** (`holland1981:llr:sampson:significance`): referred to the chi-squared distribution with
one degree of freedom, this value is significant at the usual levels. -/
theorem chiSquared_one_llr : (chiSquared 1).real (Set.Ici 30.40) < 0.001 := by
  sorry

/-! ### The triad census -/

/-- **Table 8, the triad census** (`holland1981:table:8:census`), p. 47. -/
theorem triadCensus_sampson : triadCensus sampson =
    ![293, 257, 155, 7, 13, 20, 27, 13, 3, 1, 9, 7, 1, 3, 5, 2] := by
  sorry

/-- The expected values of **Table 8** (`holland1981:table:8:expected`), p. 47, from the method of
Holland and Leinhardt (1975). -/
def table8Expected : Fin 16 → ℚ :=
  ![307.82, 231.16, 140.53, 9.99, 17.35, 23.64, 38.71, 21.05, 2.66, 0.62, 14.42, 1.98, 1.00, 2.48,
    2.37, 0.23]

/-- **Table 8, the differences** (`holland1981:table:8:differences`), p. 47: the differences between
the observed and the expected triad counts. That of the triad 030C is .38, printed .36. -/
theorem table8_differences : (fun k ↦ triadCensus sampson k - table8Expected k) =
    ![-14.82, 25.84, 14.47, -2.99, -4.35, -3.64, -11.71, -8.05, 0.34, 0.38, -5.42, 5.02, 0, 0.52,
      2.63, 1.77] := by
  sorry

/-- **pp. 44 and 47** (`holland1981:table:8:tau`): from the values `τ(intran) = -4.92` and
`τ²(max) = 38.37` of Table 3, `τ²(intran)` is 24.21, the ratio of the two is .63, and `τ²(max)`
exceeds the .005 cut-off level of the chi-squared distribution with 10 degrees of freedom. -/
theorem table8_tau :
    |(-4.92 : ℝ) ^ 2 - 24.21| ≤ 0.005 ∧ |(-4.92 : ℝ) ^ 2 / 38.37 - 0.63| ≤ 0.005 ∧
      (chiSquared 10).real (Set.Ici 38.37) < 0.005 := by
  sorry

end Holland1981
