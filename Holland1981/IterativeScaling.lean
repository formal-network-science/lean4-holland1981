module

public import Holland1981.LikelihoodEquations
public import Mathlib.Topology.Instances.Matrix

/-! # Section 3.1: an iterative scaling algorithm

The two algorithms of Section 3.1 converge to the maximum likelihood estimates of the
probabilities of the dyads, also when some of the estimates of the parameters are infinite. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology

variable {g : ℕ}

/-- The arrays `T k` converge to `t` along the filter `l`, entry by entry. -/
def TendsToTables {κ : Type*} (T : κ → Tables g) (l : Filter κ) (t : Tables g) : Prop :=
  ∀ i j, Tendsto (fun k ↦ (T k).m i j) l (𝓝 (t.m i j)) ∧
    Tendsto (fun k ↦ (T k).a i j) l (𝓝 (t.a i j)) ∧
    Tendsto (fun k ↦ (T k).n i j) l (𝓝 (t.n i j))

/-- `t` holds the maximum likelihood estimates `m̂_ij`, `â_ij` and `n̂_ij` under the hypothesis
`H`: `t` is a limit of the arrays of members of `H`, and gives the observed `x` the least upper bound
of the likelihood. The estimates of the parameters may be infinite, and some of the entries of `t`
are then zero (p. 39). -/
structure IsFit (H : Set (Params g)) (x : AdjMatrix g) (t : Tables g) : Prop where
  isDyadLaw : IsDyadLaw t
  exists_tendsto : ∃ π : ℕ → Params g, (∀ k, π k ∈ H) ∧ TendsToTables (fun k ↦ tables (π k)) atTop t
  isLUB : IsLUB ((fun π ↦ p1 π x) '' H) (dyadProb t x)

/-- The estimates of the probabilities of the dyads are unique. -/
theorem IsFit.unique {H : Set (Params g)} (hH : H ∈ ({H₀ g, H₁ g, H₂ g, H₃ g} : Set (Set (Params g))))
    {x : AdjMatrix g} {t t' : Tables g} (h : IsFit H x t) (h' : IsFit H x t') : t = t' := by
  sorry

/-- If the parameters have a maximum likelihood estimate `π̂`, then `m̂_ij`, `â_ij` and `n̂_ij` are
given by Eqs. (22)–(24) with `π̂` in place of `π` (p. 39). -/
theorem IsMLE.isFit {H : Set (Params g)} {x : AdjMatrix g} {π : Params g} (h : IsMLE H x π) :
    IsFit H x (tables π) := by
  sorry

/-! ### The algorithm for the full `p₁` distribution -/

/-- **p. 40** (`holland1981:scaling:start`): the initial values `m_ij = a_ij = n_ij = .25` satisfy
Eqs. (22)–(24) with all the parameters zero. -/
theorem tables_zero (g : ℕ) : tables (⟨0, 0, 0, 0⟩ : Params g) =
    ⟨fun i j ↦ if i = j then 0 else 0.25, fun i j ↦ if i = j then 0 else 0.25,
      fun i j ↦ if i = j then 0 else 0.25⟩ := by
  sorry

/-- **p. 40** (`holland1981:scaling`): the algorithm of Eqs. (31)–(41) converges to the maximum
likelihood estimates, from every start that satisfies Eqs. (22)–(24). The limits satisfy the
likelihood equations (28)–(30). -/
theorem cycle_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₃ g) x t ∧
    (mutuals x = ∑ i, ∑ j with i < j, t.m i j ∧ (∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)) ∧
      ∀ j, inDegree x j = ∑ i, (t.m i j + t.a i j)) ∧
    ∀ π₀ : Params g, TendsToTables (fun k ↦ (cycle x)^[k] (tables π₀)) atTop t := by
  sorry

/-- **p. 39** (`holland1981:scaling:zeros`): when `X_{+j} = 0`, so that `β̂_j = -∞`, the entries
`m_ij` and `a_ij` are zero from the first cycle on: iterative scaling adjusts for this. -/
theorem cycle_eq_zero_of_inDegree {x : AdjMatrix g} {j : Fin g} (hj : inDegree x j = 0)
    (t : Tables g) (i : Fin g) : (cycle x t).m i j = 0 ∧ (cycle x t).a i j = 0 := by
  sorry

/-- **p. 39** (`holland1981:scaling:zeros:fit`): when `X_{+j} = 0`, the estimates `m̂_ij` and `â_ij`
are zero. -/
theorem IsFit.eq_zero_of_inDegree {x : AdjMatrix g} {t : Tables g} (h : IsFit (H₃ g) x t)
    {j : Fin g} (hj : inDegree x j = 0) (i : Fin g) : t.m i j = 0 ∧ t.a i j = 0 := by
  sorry

/-! ### The algorithms for the submodels -/

/-- **p. 40** (`holland1981:scaling:H1`): without the mutual step, the algorithm converges to the
maximum likelihood estimates for the submodel `ρ = 0`, from every start in the submodel. -/
theorem cycle_H₁_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₁ g) x t ∧
    ((∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)) ∧
      ∀ j, inDegree x j = ∑ i, (t.m i j + t.a i j)) ∧
    ∀ π₀ : Params g, π₀.ρ = 0 → TendsToTables
      (fun k ↦ (fun t ↦ normalizingStep (columnStep x (rowStep x t)))^[k] (tables π₀)) atTop t := by
  sorry

/-- **p. 41** (`holland1981:scaling:H2`): without the column step, the algorithm converges to the
maximum likelihood estimates for the submodel `β_j = 0`, from every start in the submodel, the
values `m_ij = a_ij = n_ij = .25` among them. -/
theorem cycle_H₂_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₂ g) x t ∧
    (mutuals x = ∑ i, ∑ j with i < j, t.m i j ∧ ∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)) ∧
    ∀ π₀ : Params g, π₀.β = 0 → TendsToTables
      (fun k ↦ (fun t ↦ normalizingStep (mutualStep x (rowStep x t)))^[k] (tables π₀)) atTop t := by
  sorry

/-- `p_ij = m_ij + a_ij = P(X_ij = 1)` and `q_ij = 1 - p_ij = P(X_ij = 0)`, Eqs. (42) and (43)
(`holland1981:eq:42`), with zero diagonals. -/
def tiesOf (t : Tables g) : TieTables g where
  p i j := t.m i j + t.a i j
  q i j := t.n i j + t.a j i

/-- **Eqs. (42) and (43)** (`holland1981:eq:43`), p. 40: `q_ij = 1 - p_ij`. -/
theorem tiesOf_q {t : Tables g} (ht : IsDyadLaw t) {i j : Fin g} (hij : i ≠ j) :
    (tiesOf t).q i j = 1 - (tiesOf t).p i j := by
  sorry

/-- **Eq. (44)** (`holland1981:eq:44`), p. 40: when `ρ = 0`, `log (p_ij / q_ij) = θ + α_i + β_j`. -/
theorem equation44 {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    Real.log ((tiesOf (tables π)).p i j / (tiesOf (tables π)).q i j) = π.θ + π.α i + π.β j := by
  sorry

/-- **p. 40** (`holland1981:eq:44:indep`): when `ρ = 0`, the entries `X_ij` are independent. -/
theorem p1_eq_prod_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) (x : AdjMatrix g) :
    p1 π x = ∏ i, ∏ j with j ≠ i,
      if x.1 i j then (tiesOf (tables π)).p i j else (tiesOf (tables π)).q i j := by
  sorry

/-- The probability of `x` in terms of the estimates `p̂_ij` and `q̂_ij = 1 - p̂_ij` of the submodel
`ρ = 0`. -/
theorem dyadProb_eq_prod_ties {x : AdjMatrix g} {t : Tables g} (h : IsFit (H₁ g) x t) :
    dyadProb t x = ∏ i, ∏ j with j ≠ i,
      if x.1 i j then (tiesOf t).p i j else 1 - (tiesOf t).p i j := by
  sorry

/-- **p. 41** (`holland1981:scaling:ties:start`): the initial values `p_ij = q_ij = .50` are those of
the parameters zero. -/
theorem tiesOf_tables_zero (g : ℕ) : tiesOf (tables (⟨0, 0, 0, 0⟩ : Params g)) =
    ⟨fun i j ↦ if i = j then 0 else 0.5, fun i j ↦ if i = j then 0 else 0.5⟩ := by
  sorry

/-- **p. 40** (`holland1981:scaling:ties`): the algorithm of Eqs. (47)–(53) converges to the
estimates `p̂_ij` and `q̂_ij` of the submodel `ρ = 0`, from every start in the submodel. -/
theorem tieCycle_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₁ g) x t ∧
    ∀ π₀ : Params g, π₀.ρ = 0 → ∀ i j,
      Tendsto (fun k ↦ ((tieCycle x)^[k] (tiesOf (tables π₀))).p i j) atTop
        (𝓝 ((tiesOf t).p i j)) ∧
      Tendsto (fun k ↦ ((tieCycle x)^[k] (tiesOf (tables π₀))).q i j) atTop
        (𝓝 ((tiesOf t).q i j)) := by
  sorry

end Holland1981
