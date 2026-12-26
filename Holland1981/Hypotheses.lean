module

public import Holland1981.IterativeScaling
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance

/-! # Section 3.2: testing hypotheses within the `p₁` distribution

The hypotheses `H₀`, `H₁`, `H₂` and `H₃`, the numbers of their free parameters, the likelihood ratio
statistic of `H₁` against `H₃`, and the summaries of the pilot simulations in Table 2. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ}

/-- **p. 41** (`holland1981:hypotheses:nested`): `H₁` and `H₂` extend `H₀`, and `H₃` extends
both. -/
theorem hypotheses_nested (g : ℕ) : H₀ g = H₁ g ∩ H₂ g ∧ H₁ g ⊆ H₃ g ∧ H₂ g ⊆ H₃ g := by
  sorry

/-- The real vector space of the parameters `(ρ, θ, {α_i}, {β_j})`. -/
abbrev ParamSpace (g : ℕ) : Type := ℝ × ℝ × (Fin g → ℝ) × (Fin g → ℝ)

/-- **p. 39** (`holland1981:eq:26:dimension`): since `α_+ = β_+ = 0`, `π` ranges over a
`2g`-dimensional space. -/
theorem finrank_H₃ (hg : 1 ≤ g) : ∃ V : Submodule ℝ (ParamSpace g),
    (∀ π : Params g, (π.ρ, π.θ, π.α, π.β) ∈ V ↔ π ∈ H₃ g) ∧ Module.finrank ℝ V = 2 * g := by
  sorry

/-- **p. 41** (`holland1981:hypotheses:nuisance`): under `H₁` there are `2g - 1` parameters, so that
the test of `H₁` against `H₃` has one degree of freedom. -/
theorem finrank_H₁ (hg : 1 ≤ g) : ∃ V : Submodule ℝ (ParamSpace g),
    (∀ π : Params g, (π.ρ, π.θ, π.α, π.β) ∈ V ↔ π ∈ H₁ g) ∧ Module.finrank ℝ V = 2 * g - 1 := by
  sorry

/-- **p. 42** (`holland1981:hypotheses:H2-H3`): the test of `H₂` against `H₃` has `g - 1` degrees of
freedom, the difference between the `2g` parameters of `H₃` and the `g + 1` parameters of `H₂`. -/
theorem finrank_H₂ (hg : 1 ≤ g) : (∃ V : Submodule ℝ (ParamSpace g),
    (∀ π : Params g, (π.ρ, π.θ, π.α, π.β) ∈ V ↔ π ∈ H₂ g) ∧ Module.finrank ℝ V = g + 1) ∧
      2 * g - (g + 1) = g - 1 := by
  sorry

/-- `λ`, the likelihood ratio of the hypotheses `H` and `H'` (p. 41): the ratio of the least upper
bounds of the likelihood. -/
noncomputable def likelihoodRatio (H H' : Set (Params g)) (x : AdjMatrix g) : ℝ :=
  sSup ((fun π ↦ p1 π x) '' H) / sSup ((fun π ↦ p1 π x) '' H')

/-- **Eqs. (59) and (60)** (`holland1981:eq:59`), p. 41: the log-likelihood ratio statistic, from the
estimates `t̂ = (m̂_ij, â_ij, n̂_ij)` under `H₃` and `t* = (m*_ij, a*_ij, n*_ij)` under `H₁`. -/
theorem equation59 (x : AdjMatrix g) {t t' : Tables g} (h : IsFit (H₃ g) x t)
    (h' : IsFit (H₁ g) x t') :
    -2 * Real.log (likelihoodRatio (H₁ g) (H₃ g) x) =
      2 * ∑ i, ∑ j with i < j, (entry x i j : ℝ) * entry x j i * Real.log (t.m i j / t'.m i j) +
        2 * ∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) * (1 - entry x j i) *
          Real.log (t.a i j / t'.a i j) +
        2 * ∑ i, ∑ j with i < j, (1 - (entry x i j : ℝ)) * (1 - entry x j i) *
          Real.log (t.n i j / t'.n i j) := by
  sorry

/-! ### Table 2 -/

/-- The chi-squared distribution with `k` degrees of freedom. -/
noncomputable def chiSquared (k : ℕ) : Measure ℝ := gammaMeasure (k / 2) (1 / 2)

/-- **Table 2b, the first row** (`holland1981:table:2:chi-squared`), p. 42: the mean, the variance,
the median and the two percentages of the chi-squared distribution with one degree of freedom. -/
theorem chiSquared_one :
    ∫ u, u ∂chiSquared 1 = 1 ∧ variance id (chiSquared 1) = 2 ∧
      (chiSquared 1).real (Set.Iic 0.45) < 1 / 2 ∧ 1 / 2 < (chiSquared 1).real (Set.Iic 0.46) ∧
      |(chiSquared 1).real (Set.Ici 3.84) - 0.05| ≤ 0.0005 ∧
      |(chiSquared 1).real (Set.Ici 2.71) - 0.1| ≤ 0.0005 := by
  sorry

/-- The body of **Table 2b** (`holland1981:table:2:b`), p. 42. The rows are the cases A-10, A-20,
A-30, A-40, B-10, B-20, B-30 and B-40. The columns are the mean, the variance, the median, and the
percentages of values at least 3.84 and at least 2.71. -/
def table2 : Matrix (Fin 8) (Fin 5) ℚ :=
  !![1.26, 3.06, 0.57, 10, 14; 1.15, 2.42, 0.59, 6, 11; 1.14, 2.78, 0.51, 7, 12;
    1.04, 2.17, 0.45, 6, 11; 1.39, 4.65, 0.56, 11, 16; 1.21, 3.01, 0.51, 8, 14;
    1.16, 2.69, 0.53, 6, 12; 1.01, 2.14, 0.45, 4, 10]

/-- **Table 2b, the averages** (`holland1981:table:2:averages`), p. 42: the averages over the eight
cases, over the A cases, over the B cases, and over the two cases with the same `g`, to the printed
accuracy. -/
theorem table2_averages :
    (∀ c, |(∑ r, table2 r c) / 8 - ![1.17, 2.87, 0.52, 7.25, 12.5] c| ≤ 0.005) ∧
      (∀ c, |(∑ r with r < 4, table2 r c) / 4 - ![1.15, 2.61, 0.53, 7.25, 12] c| ≤ 0.005) ∧
      (∀ c, |(∑ r with 4 ≤ r, table2 r c) / 4 - ![1.19, 3.12, 0.51, 7.25, 13] c| ≤ 0.005) ∧
      ∀ (k : Fin 4) (c : Fin 5), |(table2 (k.castLE (by decide)) c + table2 (k.natAdd 4) c) / 2 -
        (!![1.33, 3.86, 0.57, 10.5, 15; 1.18, 2.72, 0.55, 7, 12.5; 1.15, 2.74, 0.52, 6.5, 12;
          1.03, 2.16, 0.45, 5, 10.5] : Matrix (Fin 4) (Fin 5) ℚ) k c| ≤ 0.005 := by
  sorry

/-- **p. 42** (`holland1981:table:2:bias`): in all the cases the mean exceeds one, the variance
exceeds two and the median is at least .45, and fifteen of the sixteen percentages are at least
those of the chi-squared distribution. The averages of the means decrease as `g` increases. -/
theorem table2_bias :
    (∀ r, 1 < table2 r 0 ∧ 2 < table2 r 1 ∧ 0.45 ≤ table2 r 2) ∧
      #{e : Fin 8 × Fin 2 | (![5, 10] : Fin 2 → ℚ) e.2 ≤ table2 e.1 (e.2.natAdd 3)} = 15 ∧
      StrictAnti fun k : Fin 4 ↦ table2 (k.castLE (by decide)) 0 + table2 (k.natAdd 4) 0 := by
  sorry

end Holland1981
