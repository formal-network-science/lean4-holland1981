module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators

/-! # Lehmann (1959): uniformly most powerful unbiased tests

E. L. Lehmann, *Testing Statistical Hypotheses*, Wiley, New York, 1959, Chapter 4, Theorem 3
(p. 134): the uniformly most powerful unbiased tests of one parameter of a multiparameter exponential
family are conditional tests. This is its case of a point null hypothesis, on a finite sample
space, when the parameters range over the whole space. -/

@[expose] public section

namespace External.Lehmann1959

open Finset

variable {X κ : Type*} [Fintype X] [Fintype κ]

/-- The exponential family with the density `C(θ, ξ) exp (θ U(x) + ∑ j, ξ_j T_j(x))` with respect to
the measure `μ`. -/
noncomputable def density (μ U : X → ℝ) (T : X → κ → ℝ) (ϑ : ℝ × (κ → ℝ)) (x : X) : ℝ :=
  μ x * Real.exp (ϑ.1 * U x + ∑ j, ϑ.2 j * T x j) /
    ∑ y, μ y * Real.exp (ϑ.1 * U y + ∑ j, ϑ.2 j * T y j)

/-- `φ` is an unbiased test of `θ = θ₀` against `θ ≠ θ₀` at level `a`: `φ x` is the probability of
rejection for the data `x`. -/
structure IsUnbiased (μ U : X → ℝ) (T : X → κ → ℝ) (θ₀ a : ℝ) (φ : X → ℝ) : Prop where
  mem_Icc : ∀ x, φ x ∈ Set.Icc 0 1
  level : ∀ ξ, ∑ x, density μ U T (θ₀, ξ) x * φ x ≤ a
  power : ∀ θ ≠ θ₀, ∀ ξ, a ≤ ∑ x, density μ U T (θ, ξ) x * φ x

/-- The conditional two-sided test of level `a`: given `T = t` it rejects when `U` is outside
`[C₁ t, C₂ t]` and accepts when `U` is inside, with randomization at the two ends only. Its
conditional size at `θ₀` is `a`, and `E[U φ | T = t] = a E[U | T = t]`. -/
structure IsConditional (μ U : X → ℝ) (T : X → κ → ℝ) (θ₀ a : ℝ) (φ : X → ℝ) : Prop where
  mem_Icc : ∀ x, φ x ∈ Set.Icc 0 1
  exists_bounds : ∃ C₁ C₂ γ₁ γ₂ : (κ → ℝ) → ℝ, ∀ x,
    (U x < C₁ (T x) ∨ C₂ (T x) < U x → φ x = 1) ∧ (C₁ (T x) < U x ∧ U x < C₂ (T x) → φ x = 0) ∧
      (U x = C₁ (T x) → φ x = γ₁ (T x)) ∧ (U x = C₂ (T x) → φ x = γ₂ (T x))
  size : ∀ t, (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * φ x else 0) =
    a * ∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) else 0
  covariance : ∀ t, (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (U x * φ x) else 0) =
    a * ∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * U x else 0

/-- **Lehmann (1959), Chapter 4, Theorem 3, the existence** (`lehmann1959:theorem:4:3:exists`): there
is a conditional two-sided test of every level. -/
theorem exists_isConditional {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (U : X → ℝ) (T : X → κ → ℝ) (θ₀ : ℝ) {a : ℝ}
    (ha : a ∈ Set.Ioo 0 1) : ∃ φ, IsConditional μ U T θ₀ a φ := by
  sorry

/-- **Lehmann (1959), Chapter 4, Theorem 3** (`lehmann1959:theorem:4:3`): the conditional two-sided
test is uniformly most powerful unbiased for `θ = θ₀` against `θ ≠ θ₀`. -/
theorem theorem3 [Nonempty X] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {U : X → ℝ} {T : X → κ → ℝ} {θ₀ a : ℝ}
    (ha : a ∈ Set.Ioo 0 1) {φ : X → ℝ} (hφ : IsConditional μ U T θ₀ a φ) :
    IsUnbiased μ U T θ₀ a φ ∧ ∀ ψ, IsUnbiased μ U T θ₀ a ψ → ∀ θ ≠ θ₀, ∀ ξ,
      ∑ x, density μ U T (θ, ξ) x * ψ x ≤ ∑ x, density μ U T (θ, ξ) x * φ x := by
  sorry

end External.Lehmann1959
