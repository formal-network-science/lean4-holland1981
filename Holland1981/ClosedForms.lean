module

public import Holland1981.LikelihoodEquations

/-! # Sections 3.1 and 4: the estimates in closed form

The submodels of `p₁` whose maximum likelihood estimates need no iterative method: `ρ = 0` with
`α_i = 0` or `β_j = 0`, Eq. (54), and `α_i = β_j = 0`, Eqs. (65) and (66). -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ}

/-- **Eq. (54)** (`holland1981:eq:54`), p. 41: if `ρ = 0` and `β_j = 0`, the maximum likelihood
estimate of `p_i = P(X_ij = 1)` is `X_{i+} / (g - 1)`. -/
theorem equation54 (hg : 2 ≤ g) (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₀ g) x π ↔ π ∈ H₀ g ∧
      ∀ i, Real.exp (π.θ + π.α i) / (1 + Real.exp (π.θ + π.α i)) = outDegree x i / (g - 1) := by
  sorry

/-- The estimates of Eq. (54) are the probabilities of a distribution with finite parameters if and
only if `0 < X_{i+} < g - 1` for all `i` (`holland1981:eq:54:exists`). -/
theorem exists_isMLE_H₀_iff (hg : 2 ≤ g) (x : AdjMatrix g) :
    (∃ π, IsMLE (H₀ g) x π) ↔ ∀ i, 0 < outDegree x i ∧ outDegree x i < g - 1 := by
  sorry

/-- **p. 41, after Eq. (54)** (`holland1981:eq:54:tables`): under this model `m̂_ij`, `â_ij` and
`n̂_ij` may be computed directly from Eq. (54). -/
theorem tables_of_isMLE_H₀ (hg : 2 ≤ g) {x : AdjMatrix g} {π : Params g} (h : IsMLE (H₀ g) x π)
    {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j = outDegree x i / (g - 1) * (outDegree x j / (g - 1)) ∧
      (tables π).a i j = outDegree x i / (g - 1) * (1 - outDegree x j / (g - 1)) ∧
      (tables π).n i j = (1 - outDegree x i / (g - 1)) * (1 - outDegree x j / (g - 1)) := by
  sorry

/-- **p. 41, before Eq. (54)** (`holland1981:eq:54:columns`): the other submodel, `ρ = 0` and
`α_i = 0`, has the maximum likelihood estimates `p̂_j = X_{+j} / (g - 1)`. -/
theorem isMLE_columns_iff (hg : 2 ≤ g) (x : AdjMatrix g) (π : Params g) :
    IsMLE {π | π ∈ H₁ g ∧ ∀ i, π.α i = 0} x π ↔ (π ∈ H₁ g ∧ ∀ i, π.α i = 0) ∧
      ∀ j, Real.exp (π.θ + π.β j) / (1 + Real.exp (π.θ + π.β j)) = inDegree x j / (g - 1) := by
  sorry

/-- `A`, the number of nonreciprocated pairs (p. 46). -/
def asymmetrics (x : AdjMatrix g) : ℕ := #{e : Fin g × Fin g | e.1 < e.2 ∧ x.1 e.1 e.2 ≠ x.1 e.2 e.1}

/-- `N`, the number of null pairs (p. 46). -/
def nulls (x : AdjMatrix g) : ℕ :=
  #{e : Fin g × Fin g | e.1 < e.2 ∧ x.1 e.1 e.2 = false ∧ x.1 e.2 e.1 = false}

/-- **p. 46, after Eq. (65)** (`holland1981:eq:65:null`): `N = (g choose 2) - M - A`. -/
theorem mutuals_add_asymmetrics_add_nulls (x : AdjMatrix g) :
    mutuals x + asymmetrics x + nulls x = g.choose 2 := by
  sorry

/-- **Eq. (65)** (`holland1981:eq:65`), p. 46: the 2-by-2 table of the frequencies of the pairs
`(X_ij, X_ji)`, `i ≠ j`, with its margins. -/
theorem equation65 (x : AdjMatrix g) :
    #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = true ∧ x.1 e.2 e.1 = true} = 2 * mutuals x ∧
      #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = true ∧ x.1 e.2 e.1 = false} = asymmetrics x ∧
      #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = false ∧ x.1 e.2 e.1 = true} = asymmetrics x ∧
      #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = false ∧ x.1 e.2 e.1 = false} = 2 * nulls x ∧
      2 * mutuals x + asymmetrics x = edges x ∧
      asymmetrics x + 2 * nulls x + edges x = g * (g - 1) := by
  sorry

/-- **Eq. (66)** (`holland1981:eq:66`), p. 46: under the submodel of `p₁` with `α_i = β_j = 0`,
`log_e (4 M N / A²)` is the maximum likelihood estimate of `ρ`. -/
theorem equation66 (x : AdjMatrix g) (hM : 0 < mutuals x) (hA : 0 < asymmetrics x)
    (hN : 0 < nulls x) (π : Params g) :
    IsMLE {π | π.α = 0 ∧ π.β = 0} x π ↔
      π = ⟨Real.log (4 * mutuals x * nulls x / asymmetrics x ^ 2),
        Real.log (asymmetrics x / (2 * nulls x)), 0, 0⟩ := by
  sorry

end Holland1981
