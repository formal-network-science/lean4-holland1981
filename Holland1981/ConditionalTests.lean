module

public import Holland1981.Hypotheses
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Sections 3.2 and 3.3: conditional tests

The uniformly most powerful unbiased tests of `H₀` against `H₂`, and of `δ = 0` in the family `p₂`
that extends `p₁` by a statistic `Z`. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ}

/-- **p. 41** (`holland1981:umpu:reciprocity`): the uniformly most powerful unbiased test of `H₀`
against `H₂` is based on the conditional distribution of `M` given `{X_{i+}}` under `H₀`, in which
the digraphs with the same out-degrees are equally likely. -/
theorem isUMPUnbiasedTest_mutuals {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∃ φ, IsConditionalTest (fun x : AdjMatrix g ↦ (mutuals x : ℝ)) outDegree a φ) ∧
      ∀ φ, IsConditionalTest (fun x : AdjMatrix g ↦ (mutuals x : ℝ)) outDegree a φ →
        IsUMPUnbiasedTest p1 (H₀ g) (H₂ g \ H₀ g) a φ := by
  sorry

/-- **p. 41** (`holland1981:null-conditional`): under `H₀`, given the out-degrees, the adjacency
matrices are equally likely. -/
theorem p1_eq_of_outDegree_eq {π : Params g} (hπ : π ∈ H₀ g) {x y : AdjMatrix g}
    (h : outDegree x = outDegree y) : p1 π x = p1 π y := by
  sorry

/-- **p. 43** (`holland1981:eq:61:p1`): the `p₂` distribution contains the `p₁` distribution as the
special case `δ = 0`. -/
theorem p2_zero (Z : AdjMatrix g → ℝ) (π : Params g) : p2 Z 0 π = p1 π := by
  sorry

/-- **p. 43** (`holland1981:eq:61:linear`): if `Z(x)` is a linear combination of `m`, `{x_{i+}}` and
`{x_{+j}}`, the family `p₂` is identical to `p₁`. -/
theorem range_p2_eq (c : ℝ) (u v : Fin g → ℝ) :
    {f | ∃ δ, ∃ π ∈ H₃ g, f = p2 (fun x ↦ c * mutuals x + ∑ i, u i * outDegree x i +
      ∑ j, v j * inDegree x j) δ π} = {f | ∃ π ∈ H₃ g, f = p1 π} := by
  sorry

/-- **p. 43** (`holland1981:umpu:fit`): whatever the statistic `Z(x)`, the uniformly most powerful
unbiased test of `δ = 0` against `δ ≠ 0` is based on the conditional distribution of `Z(x)` given
`M`, `{X_{i+}}` and `{X_{+j}}`, under the uniform distribution over `G`. -/
theorem isUMPUnbiasedTest_p2 (Z : AdjMatrix g → ℝ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∃ φ, IsConditionalTest Z (fun x ↦ (mutuals x, outDegree x, inDegree x)) a φ) ∧
      ∀ φ, IsConditionalTest Z (fun x ↦ (mutuals x, outDegree x, inDegree x)) a φ →
        IsUMPUnbiasedTest (fun (ϑ : ℝ × Params g) ↦ p2 Z ϑ.1 ϑ.2)
          {ϑ | ϑ.1 = 0 ∧ ϑ.2 ∈ H₃ g} {ϑ | ϑ.1 ≠ 0 ∧ ϑ.2 ∈ H₃ g} a φ := by
  sorry

/-- **Eq. (62)** (`holland1981:eq:62`), p. 43: if the conditional distribution of the statistic is
normal with mean `e` and standard deviation `s`, the two-sided test that rejects outside
`[C₁, C₂]`, with size `a` and with the covariance condition of the unbiased tests, rejects when
`τ = (Z(x) - e) / s` is extreme: when `|τ| > z`, where `z` is the two-sided normal cut-off of level
`a`. -/
theorem equation62 {e s a C₁ C₂ : ℝ} (hs : 0 < s) (ha : a ∈ Set.Ioo 0 1) (hC : C₁ ≤ C₂)
    (size : (gaussianReal e (s ^ 2).toNNReal).real (Set.Icc C₁ C₂)ᶜ = a)
    (covariance : ∫ u in (Set.Icc C₁ C₂)ᶜ, u ∂gaussianReal e (s ^ 2).toNNReal = a * e) :
    ∃ z, 0 < z ∧ (gaussianReal 0 1).real {u | z < |u|} = a ∧
      ∀ Z : ℝ, Z ∉ Set.Icc C₁ C₂ ↔ z < |(Z - e) / s| := by
  sorry

end Holland1981
