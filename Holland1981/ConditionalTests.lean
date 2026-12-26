module

public import Holland1981.Hypotheses
public import Mathlib.Probability.Distributions.Gaussian.Real
import Holland1981.Dyads
import Holland1981.External.Lehmann1959.UnbiasedTests

/-! # Sections 3.2 and 3.3: conditional tests

The uniformly most powerful unbiased tests of `H₀` against `H₂`, and of `δ = 0` in the family `p₂`
that extends `p₁` by a statistic `Z`. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ}

/-! ### From Lehmann's theorem to the tests of the paper -/

open External.Lehmann1959 in
/-- The conditional tests of the paper, given a statistic `T`, are those of Lehmann's theorem for
equally likely points, given an injective image of `T` in a real coordinate space. -/
private theorem isConditional_iff {τ κ : Type*} [DecidableEq τ] [Fintype κ] {e : τ → κ → ℝ}
    (he : Function.Injective e) (U : AdjMatrix g → ℝ) (T : AdjMatrix g → τ) (a : ℝ)
    (φ : AdjMatrix g → ℝ) :
    IsConditional (fun _ ↦ 1) U (fun x ↦ e (T x)) 0 a φ ↔ IsConditionalTest U T a φ := by
  constructor
  · rintro ⟨h01, ⟨C₁, C₂, γ₁, γ₂, hC⟩, hs, hc⟩
    refine ⟨h01, ⟨C₁ ∘ e, C₂ ∘ e, γ₁ ∘ e, γ₂ ∘ e, hC⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simpa [← sum_filter, he.eq_iff] using hs (e t)
    · simpa [← sum_filter, he.eq_iff] using hc (e t)
  · rintro ⟨h01, ⟨C₁, C₂, γ₁, γ₂, hC⟩, hs, hc⟩
    refine ⟨h01, ⟨Function.extend e C₁ 0, Function.extend e C₂ 0, Function.extend e γ₁ 0,
      Function.extend e γ₂ 0, fun x ↦ by simpa only [he.extend_apply] using hC x⟩,
      fun t ↦ ?_, fun t ↦ ?_⟩
    all_goals
      by_cases ht : ∃ s, e s = t
      · obtain ⟨s, rfl⟩ := ht
        have h1 := hs s
        have h2 := hc s
        simpa [← sum_filter, he.eq_iff]
      · have : ∀ x, e (T x) ≠ t := fun x hx ↦ ht ⟨_, hx⟩
        simp [this]

open External.Lehmann1959 in
/-- Lehmann's theorem for a family of distributions on the adjacency matrices that is, up to its
parameters, an exponential family in `U` and an injective image of `T` with equally likely points:
the hypothesis is that the parameter of `U` is 0, and the other parameters are arbitrary. -/
private theorem isUMPUnbiasedTest_of_density {Θ τ κ : Type*} [DecidableEq τ] [Fintype κ]
    {e : τ → κ → ℝ} (he : Function.Injective e) {U : AdjMatrix g → ℝ} {T : AdjMatrix g → τ}
    {f : Θ → AdjMatrix g → ℝ} {H H' : Set Θ}
    (hH : ∀ ϑ ∈ H, ∃ ξ, f ϑ = density (fun _ ↦ 1) U (fun x ↦ e (T x)) (0, ξ))
    (hH' : ∀ ϑ ∈ H', ∃ c ≠ 0, ∃ ξ, f ϑ = density (fun _ ↦ 1) U (fun x ↦ e (T x)) (c, ξ))
    (hs : ∀ ξ, ∃ ϑ ∈ H, f ϑ = density (fun _ ↦ 1) U (fun x ↦ e (T x)) (0, ξ))
    (hs' : ∀ c ≠ 0, ∀ ξ, ∃ ϑ ∈ H', f ϑ = density (fun _ ↦ 1) U (fun x ↦ e (T x)) (c, ξ))
    {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∃ φ, IsConditionalTest U T a φ) ∧
      ∀ φ, IsConditionalTest U T a φ → IsUMPUnbiasedTest f H H' a φ := by
  have : Nonempty (AdjMatrix g) := ⟨⟨fun _ _ ↦ false, fun _ ↦ rfl⟩⟩
  have hunb : ∀ ψ, IsUnbiased (fun _ ↦ 1) U (fun x ↦ e (T x)) 0 a ψ ↔
      IsUnbiasedTest f H H' a ψ := by
    refine fun ψ ↦ ⟨fun h ↦ ⟨h.mem_Icc, fun ϑ hϑ ↦ ?_, fun ϑ hϑ ↦ ?_⟩, fun h ↦ ⟨h.mem_Icc,
      fun ξ ↦ ?_, fun c hc ξ ↦ ?_⟩⟩
    · obtain ⟨ξ, hξ⟩ := hH ϑ hϑ
      exact hξ ▸ h.level ξ
    · obtain ⟨c, hc, ξ, hξ⟩ := hH' ϑ hϑ
      exact hξ ▸ h.power c hc ξ
    · obtain ⟨ϑ, hϑ, h1⟩ := hs ξ
      exact h1 ▸ h.level ϑ hϑ
    · obtain ⟨ϑ, hϑ, h1⟩ := hs' c hc ξ
      exact h1 ▸ h.power ϑ hϑ
  constructor
  · obtain ⟨φ, hφ⟩ := exists_isConditional (μ := fun _ : AdjMatrix g ↦ 1) (fun _ ↦ one_pos) U
      (fun x ↦ e (T x)) 0 ha
    exact ⟨φ, (isConditional_iff he U T a φ).1 hφ⟩
  · intro φ hφ
    obtain ⟨h1, h2⟩ := theorem3 (fun _ ↦ one_pos) ha ((isConditional_iff he U T a φ).2 hφ)
    refine ⟨(hunb φ).1 h1, fun ψ hψ ϑ hϑ ↦ ?_⟩
    obtain ⟨c, hc, ξ, hξ⟩ := hH' ϑ hϑ
    exact hξ ▸ h2 ψ ((hunb ψ).2 hψ) c hc ξ

/-- `X_{++}` is the sum of the out-degrees and the sum of the in-degrees. -/
private theorem sum_degrees (x : AdjMatrix g) :
    ∑ i, (outDegree x i : ℝ) = edges x ∧ ∑ j, (inDegree x j : ℝ) = edges x := by
  constructor
  · simp [outDegree, edges]
  · simp only [inDegree, edges, Nat.cast_sum]
    exact sum_comm

/-- The exponent of Eq. (8), with `θ` added to the parameters of the out-degrees. -/
private theorem weight_eq_exp (π : Params g) (x : AdjMatrix g) :
    weight π x = Real.exp (π.ρ * mutuals x + (∑ i, (π.θ + π.α i) * outDegree x i +
      ∑ j, π.β j * inDegree x j)) := by
  simp only [weight, add_mul, sum_add_distrib, ← mul_sum, (sum_degrees x).1, add_assoc]

/-- The constraint `α_+ = β_+ = 0` excludes no distribution: subtract from `α` and from `β` their
means, and add these to `θ`. The exponent of Eq. (8) does not change. -/
private theorem exists_mem_H₃_weight (π : Params g) :
    ∃ π' ∈ H₃ g, π'.ρ = π.ρ ∧ weight π' = weight π ∧
      ((∀ j, π.β j = 0) → ∀ j, π'.β j = 0) := by
  have hmean : ∀ v : Fin g → ℝ, ∑ i, (v i - (∑ i, v i) / g) = 0 := by
    intro v
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · have : (g : ℝ) ≠ 0 := by positivity
      simp [sum_sub_distrib, mul_div_cancel₀, this]
  refine ⟨⟨π.ρ, π.θ + (∑ i, π.α i) / g + (∑ j, π.β j) / g, fun i ↦ π.α i - (∑ i, π.α i) / g,
    fun j ↦ π.β j - (∑ j, π.β j) / g⟩, ⟨hmean _, hmean _⟩, rfl, ?_, fun h j ↦ by simp [h]⟩
  funext x
  simp only [weight, sub_mul, sum_sub_distrib, ← mul_sum, sum_degrees]
  congr 1
  ring

/-- Two parameters with the same weights give the same `p₁` distribution. -/
private theorem p1_congr {π π' : Params g} (h : weight π = weight π') : p1 π = p1 π' := by
  funext x
  simp only [p1, normalizer, h]

/-! ### Section 3.2 -/

/-- **p. 41** (`holland1981:umpu:reciprocity`): the uniformly most powerful unbiased test of `H₀`
against `H₂` is based on the conditional distribution of `M` given `{X_{i+}}` under `H₀`, in which
the digraphs with the same out-degrees are equally likely. There is a two-sided conditional test of
size `a`, and every such test is uniformly most powerful unbiased against `ρ ≠ 0`. -/
theorem isUMPUnbiasedTest_mutuals {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∃ φ, IsConditionalTest (fun x : AdjMatrix g ↦ (mutuals x : ℝ)) outDegree a φ) ∧
      ∀ φ, IsConditionalTest (fun x : AdjMatrix g ↦ (mutuals x : ℝ)) outDegree a φ →
        IsUMPUnbiasedTest p1 (H₀ g) (H₂ g \ H₀ g) a φ := by
  have he : Function.Injective fun (t : Fin g → ℕ) i ↦ (t i : ℝ) := fun s t h ↦
    funext fun i ↦ Nat.cast_injective (congrFun h i)
  have hdens : ∀ π : Params g, (∀ j, π.β j = 0) → p1 π =
      External.Lehmann1959.density (fun _ ↦ 1) (fun x : AdjMatrix g ↦ (mutuals x : ℝ))
        (fun x i ↦ (outDegree x i : ℝ)) (π.ρ, fun i ↦ π.θ + π.α i) := by
    intro π hβ
    funext x
    simp [p1, normalizer, weight_eq_exp, External.Lehmann1959.density, hβ, div_eq_mul_inv]
  have hsurj : ∀ (c : ℝ) (ξ : Fin g → ℝ), ∃ π ∈ H₂ g, π.ρ = c ∧ p1 π =
      External.Lehmann1959.density (fun _ ↦ 1) (fun x : AdjMatrix g ↦ (mutuals x : ℝ))
        (fun x i ↦ (outDegree x i : ℝ)) (c, ξ) := by
    intro c ξ
    obtain ⟨π, hπ, hρ, hw, hβ⟩ := exists_mem_H₃_weight (g := g) ⟨c, 0, ξ, 0⟩
    refine ⟨π, ⟨hπ, hβ fun _ ↦ rfl⟩, hρ, ?_⟩
    simpa using (p1_congr hw).trans (hdens ⟨c, 0, ξ, 0⟩ fun _ ↦ rfl)
  refine isUMPUnbiasedTest_of_density he ?_ ?_ (fun ξ ↦ ?_) (fun c hc ξ ↦ ?_) ha
  · rintro π ⟨-, hρ, hβ⟩
    exact ⟨_, hρ ▸ hdens π hβ⟩
  · rintro π ⟨⟨hπ, hβ⟩, h0⟩
    exact ⟨π.ρ, fun hρ ↦ h0 ⟨hπ, hρ, hβ⟩, _, hdens π hβ⟩
  · obtain ⟨π, hπ, hρ, h⟩ := hsurj 0 ξ
    exact ⟨π, ⟨hπ.1, hρ, hπ.2⟩, h⟩
  · obtain ⟨π, hπ, hρ, h⟩ := hsurj c ξ
    exact ⟨π, ⟨hπ, fun h0 ↦ hc (hρ ▸ h0.2.1)⟩, h⟩

/-- **p. 41** (`holland1981:null-conditional`): under `H₀`, given the out-degrees, the adjacency
matrices are equally likely. -/
theorem p1_eq_of_outDegree_eq {π : Params g} (hπ : π ∈ H₀ g) {x y : AdjMatrix g}
    (h : outDegree x = outDegree y) : p1 π x = p1 π y := by
  have h' : weight π x = weight π y := by simp [weight_eq_exp, hπ.2.1, hπ.2.2, h]
  rw [p1, p1, h']

/-! ### Section 3.3 -/

/-- **p. 43** (`holland1981:p1-conditional`): under the `p₁` distribution, given `M`, the out-degrees
and the in-degrees, the adjacency matrices are equally likely. -/
theorem p1_eq_of_statistics_eq (π : Params g) {x y : AdjMatrix g} (hM : mutuals x = mutuals y)
    (ho : outDegree x = outDegree y) (hi : inDegree x = inDegree y) : p1 π x = p1 π y := by
  have he : edges x = edges y := by
    change ∑ i, outDegree x i = ∑ i, outDegree y i
    rw [ho]
  simp only [p1, weight, hM, ho, hi, he]

/-- **p. 43** (`holland1981:eq:61:p1`): the `p₂` distribution contains the `p₁` distribution as the
special case `δ = 0`. -/
theorem p2_zero (Z : AdjMatrix g → ℝ) (π : Params g) : p2 Z 0 π = p1 π := by
  funext x
  simp [p2, p1, normalizer, div_eq_mul_inv]

/-- **p. 43** (`holland1981:eq:61:linear`): if `Z(x)` is a linear combination of `m`, `{x_{i+}}` and
`{x_{+j}}`, the family `p₂` is identical to `p₁`. -/
theorem range_p2_eq (c : ℝ) (u v : Fin g → ℝ) :
    {f | ∃ δ, ∃ π ∈ H₃ g, f = p2 (fun x ↦ c * mutuals x + ∑ i, u i * outDegree x i +
      ∑ j, v j * inDegree x j) δ π} = {f | ∃ π ∈ H₃ g, f = p1 π} := by
  ext f
  constructor
  · rintro ⟨δ, π, -, rfl⟩
    obtain ⟨π', hπ', -, hw, -⟩ := exists_mem_H₃_weight (g := g)
      ⟨π.ρ + δ * c, π.θ, fun i ↦ π.α i + δ * u i, fun j ↦ π.β j + δ * v j⟩
    refine ⟨π', hπ', (p1_congr hw).symm ▸ ?_⟩
    have h : ∀ x : AdjMatrix g, Real.exp (δ * (c * mutuals x + ∑ i, u i * outDegree x i +
        ∑ j, v j * inDegree x j)) * weight π x =
        weight ⟨π.ρ + δ * c, π.θ, fun i ↦ π.α i + δ * u i, fun j ↦ π.β j + δ * v j⟩ x := by
      intro x
      rw [weight, weight, ← Real.exp_add]
      simp only [add_mul, mul_add, mul_sum, sum_add_distrib, mul_assoc]
      congr 1
      ring
    funext x
    simp only [p2, h, p1, normalizer, div_eq_mul_inv]
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨0, π, hπ, (p2_zero _ π).symm⟩

/-- **p. 43** (`holland1981:umpu:fit`): whatever the statistic `Z(x)`, the uniformly most powerful
unbiased test of `δ = 0` against `δ ≠ 0` is based on the conditional distribution of `Z(x)` given
`M`, `{X_{i+}}` and `{X_{+j}}`, under the uniform distribution over `G`. There is a two-sided
conditional test of size `a`, and every such test is uniformly most powerful unbiased. -/
theorem isUMPUnbiasedTest_p2 (Z : AdjMatrix g → ℝ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∃ φ, IsConditionalTest Z (fun x ↦ (mutuals x, outDegree x, inDegree x)) a φ) ∧
      ∀ φ, IsConditionalTest Z (fun x ↦ (mutuals x, outDegree x, inDegree x)) a φ →
        IsUMPUnbiasedTest (fun (ϑ : ℝ × Params g) ↦ p2 Z ϑ.1 ϑ.2)
          {ϑ | ϑ.1 = 0 ∧ ϑ.2 ∈ H₃ g} {ϑ | ϑ.1 ≠ 0 ∧ ϑ.2 ∈ H₃ g} a φ := by
  let e : ℕ × (Fin g → ℕ) × (Fin g → ℕ) → Unit ⊕ Fin g ⊕ Fin g → ℝ := fun t ↦
    Sum.elim (fun _ ↦ (t.1 : ℝ)) (Sum.elim (fun i ↦ (t.2.1 i : ℝ)) fun j ↦ (t.2.2 j : ℝ))
  have he : Function.Injective e := by
    rintro ⟨m, o, i⟩ ⟨m', o', i'⟩ h
    have h1 := congrFun h (.inl ())
    have h2 := fun k ↦ congrFun h (.inr (.inl k))
    have h3 := fun k ↦ congrFun h (.inr (.inr k))
    simp only [e, Sum.elim_inl, Sum.elim_inr, Nat.cast_inj] at h1 h2 h3
    rw [h1, funext h2, funext h3]
  have hdens : ∀ (δ : ℝ) (π : Params g), p2 Z δ π =
      External.Lehmann1959.density (fun _ ↦ 1) Z (fun x ↦ e (mutuals x, outDegree x, inDegree x))
        (δ, Sum.elim (fun _ ↦ π.ρ) (Sum.elim (fun i ↦ π.θ + π.α i) π.β)) := by
    intro δ π
    funext x
    simp [p2, weight_eq_exp, External.Lehmann1959.density, e, ← Real.exp_add]
  have hsurj : ∀ (δ : ℝ) (ξ : Unit ⊕ Fin g ⊕ Fin g → ℝ), ∃ π ∈ H₃ g, p2 Z δ π =
      External.Lehmann1959.density (fun _ ↦ 1) Z (fun x ↦ e (mutuals x, outDegree x, inDegree x))
        (δ, ξ) := by
    intro δ ξ
    obtain ⟨π, hπ, -, hw, -⟩ := exists_mem_H₃_weight (g := g)
      ⟨ξ (.inl ()), 0, fun i ↦ ξ (.inr (.inl i)), fun j ↦ ξ (.inr (.inr j))⟩
    refine ⟨π, hπ, ?_⟩
    have h : p2 Z δ π = p2 Z δ
        ⟨ξ (.inl ()), 0, fun i ↦ ξ (.inr (.inl i)), fun j ↦ ξ (.inr (.inr j))⟩ := by
      funext x
      simp only [p2, hw]
    rw [h, hdens]
    congr 2
    funext k
    rcases k with k | k | k <;> simp
  refine isUMPUnbiasedTest_of_density he ?_ ?_ (fun ξ ↦ ?_) (fun c hc ξ ↦ ?_) ha
  · rintro ⟨_, π⟩ ⟨rfl, -⟩
    exact ⟨_, hdens 0 π⟩
  · rintro ⟨δ, π⟩ ⟨hδ, -⟩
    exact ⟨δ, hδ, _, hdens δ π⟩
  · obtain ⟨π, hπ, h⟩ := hsurj 0 ξ
    exact ⟨(0, π), ⟨rfl, hπ⟩, h⟩
  · obtain ⟨π, hπ, h⟩ := hsurj c ξ
    exact ⟨(c, π), ⟨hc, hπ⟩, h⟩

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
  have hv : (s ^ 2).toNNReal ≠ 0 := by simpa using hs.ne'
  have hv' : ((s ^ 2).toNNReal : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)
  set v := (s ^ 2).toNNReal
  have hA : MeasurableSet (Set.Icc C₁ C₂) := measurableSet_Icc
  have hint : Integrable (fun u : ℝ ↦ u) (gaussianReal e v) :=
    memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)
  -- the size and the covariance conditions give `∫ (u - e) = 0` over `[C₁, C₂]`
  have h1 : ∫ u in Set.Icc C₁ C₂, (u - e) ∂gaussianReal e v = 0 := by
    have h2 := integral_add_compl hA hint
    have h3 := prob_add_prob_compl (μ := gaussianReal e v) hA
    have h4 := probReal_compl_eq_one_sub (μ := gaussianReal e v) hA
    rw [integral_id_gaussianReal, covariance] at h2
    rw [integral_sub hint.integrableOn (integrable_const e).integrableOn, setIntegral_const,
      smul_eq_mul]
    rw [size] at h4
    linear_combination h2 - e * h4
  -- the density has the derivative `-(u - e) / s²` times itself, so it is equal at the two ends
  have hderiv : ∀ u, HasDerivAt (fun u ↦ -s ^ 2 * gaussianPDFReal e v u)
      (gaussianPDFReal e v u * (u - e)) u := by
    intro u
    have h := ((((hasDerivAt_id u).sub_const e).pow 2).neg.div_const (2 * s ^ 2)).exp.const_mul
      (√(2 * Real.pi * s ^ 2))⁻¹ |>.const_mul (-s ^ 2)
    simp only [gaussianPDFReal_def, hv']
    refine h.congr_deriv ?_
    have := hs.ne'
    simp
    field_simp
  have hpdf : gaussianPDFReal e v C₁ = gaussianPDFReal e v C₂ := by
    rw [gaussianReal_of_var_ne_zero e hv, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (measurable_gaussianPDF e v) (.of_forall fun _ ↦ gaussianPDF_lt_top) _ hA,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hC] at h1
    simp only [toReal_gaussianPDF, smul_eq_mul] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
      (Continuous.intervalIntegrable (by simp only [gaussianPDFReal_def]; fun_prop) _ _)] at h1
    have := pow_pos hs 2
    nlinarith
  have hsq : (C₁ - e) ^ 2 = (C₂ - e) ^ 2 := by
    simp only [gaussianPDFReal_def, hv'] at hpdf
    have h2 := Real.exp_injective (mul_left_cancel₀ (by positivity) hpdf)
    have := hs.ne'
    field_simp at h2
    linarith
  have hlt : C₁ < C₂ := by
    refine hC.lt_of_ne fun h ↦ ha.2.ne ?_
    have := nullSingletonClass_gaussianReal (μ := e) hv
    rw [← size, ← h, Set.Icc_self, probReal_compl_eq_one_sub (measurableSet_singleton _)]
    simp [measureReal_def]
  have hsum : C₂ - e = e - C₁ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h <;> linarith
  have hz : ∀ Z : ℝ, Z ∉ Set.Icc C₁ C₂ ↔ (C₂ - e) / s < |(Z - e) / s| := by
    intro Z
    rw [abs_div, abs_of_pos hs, div_lt_div_iff_of_pos_right hs, lt_abs, Set.mem_Icc, not_and_or,
      not_le, not_le]
    constructor
    · rintro (h | h)
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    · rintro (h | h)
      · exact .inr (by linarith)
      · exact .inl (by linarith)
  refine ⟨(C₂ - e) / s, div_pos (by linarith) hs, ?_, hz⟩
  have hmap : gaussianReal 0 1 = (gaussianReal e v).map fun u ↦ (u - e) / s := by
    have : (fun u ↦ (u - e) / s) = (fun u ↦ u / s) ∘ fun u ↦ u - e := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
      gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      simp [hv', hs.ne']
  rw [hmap, map_measureReal_apply (by fun_prop)
    (measurableSet_lt measurable_const (by fun_prop)), ← size]
  congr 1
  ext Z
  exact (hz Z).symm

end Holland1981
