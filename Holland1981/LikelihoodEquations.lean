module

public import Holland1981.P1

/-! # Section 3: maximum likelihood estimation

The likelihood equations of the `p₁` distribution and of its submodels, Eqs. (27)–(30), (45) and
(46), and the estimates that are infinite. -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ}

/-- **Eq. (27)** (`holland1981:eq:27`), p. 39: the likelihood function, with
`c_ij = (1 + e^(θ + α_i + β_j) + e^(θ + α_j + β_i) + e^(ρ + 2 θ + α_i + α_j + β_i + β_j))⁻¹`. -/
theorem equation27 (π : Params g) (x : AdjMatrix g) :
    p1 π x = Real.exp (π.ρ * mutuals x + π.θ * edges x + ∑ i, π.α i * outDegree x i +
      ∑ j, π.β j * inDegree x j) * ∏ i, ∏ j with i < j, (1 + Real.exp (π.θ + π.α i + π.β j) +
        Real.exp (π.θ + π.α j + π.β i) +
          Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j))⁻¹ := by
  sorry

/-- **Eq. (28), the expected value** (`holland1981:eq:28:mean`), p. 39:
`E_π(M) = ∑_{i < j} m_ij`. -/
theorem expect_mutuals (π : Params g) :
    expect π (fun x ↦ (mutuals x : ℝ)) = ∑ i, ∑ j with i < j, (tables π).m i j := by
  sorry

/-- **Eq. (29), the expected value** (`holland1981:eq:29:mean`), p. 39:
`E_π(X_{i+}) = ∑_j (m_ij + a_ij)`. -/
theorem expect_outDegree (π : Params g) (i : Fin g) :
    expect π (fun x ↦ (outDegree x i : ℝ)) = ∑ j, ((tables π).m i j + (tables π).a i j) := by
  sorry

/-- **Eq. (30), the expected value** (`holland1981:eq:30:mean`), p. 39:
`E_π(X_{+j}) = ∑_i (m_ij + a_ij)`. -/
theorem expect_inDegree (π : Params g) (j : Fin g) :
    expect π (fun x ↦ (inDegree x j : ℝ)) = ∑ i, ((tables π).m i j + (tables π).a i j) := by
  sorry

/-- **Eqs. (28)–(30)** (`holland1981:eq:28`), p. 39: the maximum likelihood estimates are the
solutions of the likelihood equations, in which the sufficient statistics equal their expected
values. -/
theorem isMLE_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₃ g) x π ↔ π ∈ H₃ g ∧ mutuals x = expect π (fun y ↦ (mutuals y : ℝ)) ∧
      (∀ i, outDegree x i = expect π fun y ↦ (outDegree y i : ℝ)) ∧
      ∀ j, inDegree x j = expect π fun y ↦ (inDegree y j : ℝ) := by
  sorry

/-- **Eqs. (45) and (46)** (`holland1981:eq:45`), p. 40: the likelihood equations of the submodel
with `ρ = 0`, in terms of `p_ij = m_ij + a_ij`. -/
theorem isMLE_H₁_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₁ g) x π ↔ π ∈ H₁ g ∧
      (∀ i, outDegree x i = ∑ j, ((tables π).m i j + (tables π).a i j)) ∧
      ∀ j, inDegree x j = ∑ i, ((tables π).m i j + (tables π).a i j) := by
  sorry

/-- The likelihood equations of the submodel with `β_j = 0` (`holland1981:eq:28:H2`). -/
theorem isMLE_H₂_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₂ g) x π ↔ π ∈ H₂ g ∧ mutuals x = ∑ i, ∑ j with i < j, (tables π).m i j ∧
      ∀ i, outDegree x i = ∑ j, ((tables π).m i j + (tables π).a i j) := by
  sorry

/-- The likelihood equations of the submodel with `ρ = 0` and `β_j = 0`
(`holland1981:eq:28:H0`). -/
theorem isMLE_H₀_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₀ g) x π ↔ π ∈ H₀ g ∧
      ∀ i, outDegree x i = ∑ j, ((tables π).m i j + (tables π).a i j) := by
  sorry

/-- **p. 39** (`holland1981:mle-unique`): the likelihood equations have at most one solution, for
digraphs with at least three nodes. -/
theorem isMLE_unique (hg : 3 ≤ g) {x : AdjMatrix g} {π π' : Params g} (h : IsMLE (H₃ g) x π)
    (h' : IsMLE (H₃ g) x π') : π = π' := by
  sorry

/-- **p. 39** (`holland1981:beta-minus-infinity`): if `X_{+j} = 0`, the likelihood increases as `β_j`
decreases. -/
theorem p1_lt_of_inDegree_eq_zero (hg : 2 ≤ g) {x : AdjMatrix g} {j : Fin g} (hj : inDegree x j = 0)
    (π : Params g) :
    StrictAnti fun s ↦ p1 { π with β := Function.update π.β j s } x := by
  sorry

/-- **p. 39** (`holland1981:beta-minus-infinity:no-mle`): if `X_{+j} = 0`, no finite value of the
parameters maximizes the likelihood: `β̂_j = -∞`. -/
theorem not_isMLE_of_inDegree_eq_zero (hg : 2 ≤ g) {x : AdjMatrix g} {j : Fin g}
    (hj : inDegree x j = 0) (π : Params g) : ¬ IsMLE (H₃ g) x π := by
  sorry

end Holland1981
