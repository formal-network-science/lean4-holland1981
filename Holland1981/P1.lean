module

public import Holland1981.DyadModel

/-! # Section 2.1: the `p₁` distribution

The derivation of the `p₁` distribution from the distributions with independent dyads by the
restrictions of Eqs. (19) and (20), the formula for its normalizing constant, and its parameters. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Ω → AdjMatrix g} {P : Measure Ω} {t : Tables g}

/-- The restrictions of Eqs. (19) and (20) (`holland1981:eq:19`), p. 37: `ρ_ij = ρ` for `i < j`,
and `θ_ij = θ + α_i + β_j` for `i ≠ j`. -/
structure Tables.IsRestricted (t : Tables g) (π : Params g) : Prop where
  rho : ∀ i j, i < j → rhoOf t i j = π.ρ
  theta : ∀ i j, i ≠ j → thetaOf t i j = π.θ + π.α i + π.β j

/-- **Eq. (21)** (`holland1981:eq:21`), p. 37: under the restrictions of Eqs. (19) and (20) the
distribution of Eq. (14) is `p₁`, with the normalizing constant `∏_{i < j} n_ij`. -/
theorem equation21 (ht : IsDyadLaw t) (hpos : t.IsPositive) {π : Params g}
    (h : t.IsRestricted π) (x : AdjMatrix g) :
    dyadProb t x = weight π x * ∏ i, ∏ j with i < j, t.n i j ∧ dyadProb t x = p1 π x := by
  sorry

/-- **p. 37, on Eq. (20)** (`holland1981:odds-factors`): the odds of Eq. (18) are the product of a
factor for node `i` and another factor for node `j`. -/
theorem exp_thetaOf_eq_mul {π : Params g} (h : t.IsRestricted π) :
    ∃ u v : Fin g → ℝ, (∀ i, 0 < u i ∧ 0 < v i) ∧
      ∀ i j, i ≠ j → Real.exp (thetaOf t i j) = u i * v j := by
  sorry

/-- **Eqs. (22)–(25)** (`holland1981:eq:22:solve`), p. 37: the restrictions of Eqs. (19) and (20)
solved for `m_ij`, `a_ij` and `n_ij`. -/
theorem equation22 (ht : IsDyadLaw t) (hpos : t.IsPositive) (π : Params g) :
    t.IsRestricted π ↔ t = tables π := by
  sorry

/-- **p. 37, after Eq. (25)** (`holland1981:normalizer`): the formula for the normalizing constant
`K` of Eq. (8). -/
theorem normalizer_eq (π : Params g) :
    normalizer π = ∏ i, ∏ j with i < j, (tables π).n i j ∧
      normalizer π = ∏ i, ∏ j with i < j, (kappa π i j)⁻¹ := by
  sorry

/-- **p. 36** (`holland1981:p1-dyads`): a random adjacency matrix has the distribution `p₁` if and
only if its dyads are independent with the probabilities of Eqs. (22)–(24). -/
theorem p1_iff_hasDyads [IsProbabilityMeasure P] (hX : Measurable X) (π : Params g) :
    (∀ x, P.real {ω | X ω = x} = p1 π x) ↔ HasDyads X P (tables π) := by
  sorry

/-- **p. 37, on Eq. (14)** (`holland1981:more-general`): the distributions of Eq. (14) are a more
general family than those of Eq. (8). With at least three nodes, some distributions with independent
dyads are not `p₁` distributions; `p1_iff_hasDyads` is the inclusion. -/
theorem exists_not_p1 (hg : 3 ≤ g) :
    ∃ t : Tables g, IsDyadLaw t ∧ t.IsPositive ∧ ∀ π, dyadProb t ≠ p1 π := by
  sorry

/-- **p. 36, after Eq. (8)** (`holland1981:constraint`): the constraint `α_+ = β_+ = 0` excludes no
distribution. -/
theorem exists_mem_H₃ (hg : 0 < g) (π : Params g) : ∃ π' ∈ H₃ g, π'.ρ = π.ρ ∧ p1 π' = p1 π := by
  sorry

/-- **p. 36, after Eq. (8)** (`holland1981:identifying`): the constraint `α_+ = β_+ = 0` identifies
the parameters, for digraphs with at least three nodes. -/
theorem p1_injOn (hg : 3 ≤ g) : Set.InjOn p1 (H₃ g) := by
  sorry

/-- With two nodes the constraint `α_+ = β_+ = 0` does not identify the parameters: only
`α_1 - β_1` is determined. -/
theorem not_injOn_p1_two : ¬ Set.InjOn p1 (H₃ 2) := by
  sorry

end Holland1981
