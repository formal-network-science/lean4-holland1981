module

public import NetworkScience.ForMathlib.Probability.ChiSquared
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The chi-squared law of a standard Gaussian vector

The squared norm of the orthogonal projection of a standard Gaussian vector to a subspace of
dimension `n` has the chi-squared law with `n` degrees of freedom, the gamma law of shape `n / 2`
and rate `1 / 2`, which is the law of the sum of the squares of `n` independent standard normal
variables (`ProbabilityTheory.pi_gaussianReal_map_sum_sq`).

## Main statements

* `ProbabilityTheory.stdGaussian_map_orthogonalProjectionOnto`: the orthogonal projection of a
  standard Gaussian vector to a subspace is a standard Gaussian vector of the subspace.
* `ProbabilityTheory.stdGaussian_map_norm_sq_starProjection`: the law of its squared norm.
* `ProbabilityTheory.multivariateGaussian_map_iSup_sq_div`: the law of the maximum of the squares of
  the standardized linear combinations of the coordinates of a multivariate normal vector. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Projections of standard Gaussian vectors -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The squared norm of a standard Gaussian vector in a space of positive dimension `n` has the
chi-squared law with `n` degrees of freedom. -/
theorem stdGaussian_map_norm_sq (h : 0 < Module.finrank ℝ E) :
    (stdGaussian E).map (fun x ↦ ‖x‖ ^ 2) = gammaMeasure (Module.finrank ℝ E / 2) (1 / 2) := by
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, h⟩⟩
  have h1 := pi_gaussianReal_map_sum_sq (ι := Fin (Module.finrank ℝ E))
  rw [Fintype.card_fin] at h1
  rw [← h1, stdGaussian, Measure.map_map (by fun_prop) (Finset.measurable_sum _ (by fun_prop))]
  congr 1
  ext x
  have := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (∑ i, x i • stdOrthonormalBasis ℝ E i)
  simp only [Function.comp_apply, ← this, norm_eq_abs, sq_abs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(stdOrthonormalBasis ℝ E).orthonormal.inner_right_fintype]

/-- The orthogonal projection of a standard Gaussian vector to a subspace is a standard Gaussian
vector of the subspace. -/
theorem stdGaussian_map_orthogonalProjectionOnto (K : Submodule ℝ E) :
    (stdGaussian E).map K.orthogonalProjectionOnto = stdGaussian K := by
  refine Measure.ext_of_charFun ?_
  ext t
  have h (x : E) : ⟪K.orthogonalProjectionOnto x, t⟫ = ⟪x, (t : E)⟫ :=
    K.inner_orthogonalProjectionOnto_eq_of_mem_right t x
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp only [h]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, Submodule.norm_coe]

/-- The squared norm of the orthogonal projection of a standard Gaussian vector to a subspace of
positive dimension `n` has the chi-squared law with `n` degrees of freedom. -/
theorem stdGaussian_map_norm_sq_starProjection (K : Submodule ℝ E) (h : 0 < Module.finrank ℝ K) :
    (stdGaussian E).map (fun x ↦ ‖K.starProjection x‖ ^ 2) =
      gammaMeasure (Module.finrank ℝ K / 2) (1 / 2) := by
  rw [← stdGaussian_map_norm_sq h, ← stdGaussian_map_orthogonalProjectionOnto,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-! ### The maximum statistic of a multivariate normal vector -/

section Maximum

open Matrix WithLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- For the square root `L` of a positive semidefinite matrix `S`, the maximum over `w` of
`(w'(L x))² / (w'Sw)` is the squared norm of the projection of `x` to the range of `L`. -/
private lemma iSup_sq_div_sqrt (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ⨆ w : ι → ℝ, (w ⬝ᵥ ofLp (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) / √(w ⬝ᵥ S *ᵥ w)) ^ 2 =
      ‖(toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).range.starProjection x‖ ^ 2 := by
  set L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hL
  set P := L.range.starProjection with hP
  have hsymm (y z : EuclideanSpace ℝ ι) : ⟪L y, z⟫ = ⟪y, L z⟫ := by
    have h : IsSelfAdjoint L := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
    rw [← ContinuousLinearMap.adjoint_inner_right, h.adjoint_eq]
  have h1 (w : ι → ℝ) : w ⬝ᵥ ofLp (L x) = ⟪L (toLp 2 w), P x⟫ := by
    have hw : L (toLp 2 w) ∈ L.range := ⟨toLp 2 w, rfl⟩
    rw [hP, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hw, hsymm]
    simp [L, PiLp.inner_apply, dotProduct, mul_comm]
  have h2 (w : ι → ℝ) : w ⬝ᵥ S *ᵥ w = ‖L (toLp 2 w)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hsymm, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, hL, ← map_mul, CFC.sqrt_mul_sqrt_self _ hS.nonneg,
      inner_toEuclideanCLM]
  simp only [h1, h2, sqrt_sq (norm_nonneg _)]
  have hle (w : ι → ℝ) : (⟪L (toLp 2 w), P x⟫ / ‖L (toLp 2 w)‖) ^ 2 ≤ ‖P x‖ ^ 2 := by
    rw [sq_le_sq, abs_div, abs_norm, abs_norm]
    exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
      ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _))
  refine le_antisymm (ciSup_le hle) ?_
  obtain ⟨w, hw⟩ : P x ∈ L.range := Submodule.starProjection_apply_mem _ x
  refine le_ciSup_of_le ⟨_, forall_mem_range.2 hle⟩ (ofLp w) ?_
  have hw' : L (toLp 2 (ofLp w)) = P x := hw
  rw [hw', real_inner_self_eq_norm_mul_norm, mul_self_div_self]

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- If `T` is normal with mean `μ` and covariance matrix `S` of positive rank `n`, the maximum over
the vectors `w` of the squares of the standardized variables `(w'T - w'μ) / √(w'Sw)` has the
chi-squared law with `n` degrees of freedom. -/
theorem multivariateGaussian_map_iSup_sq_div (hS : S.PosSemidef) (hr : 0 < S.rank)
    (μ : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S).map
        (fun T : EuclideanSpace ℝ ι ↦ ⨆ w : ι → ℝ, ((w ⬝ᵥ T - w ⬝ᵥ μ) / √(w ⬝ᵥ S *ᵥ w)) ^ 2) =
      gammaMeasure (S.rank / 2) (1 / 2) := by
  set L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hL
  set F := fun T : EuclideanSpace ℝ ι ↦ ⨆ w : ι → ℝ, ((w ⬝ᵥ T - w ⬝ᵥ μ) / √(w ⬝ᵥ S *ᵥ w)) ^ 2
    with hF
  have hself : IsSelfAdjoint (CFC.sqrt S) := (CFC.sqrt_nonneg S).isSelfAdjoint
  have hrank : Module.finrank ℝ L.range = S.rank := by
    have h1 : (CFC.sqrt S).rank = S.rank := by
      have h : CFC.sqrt S * (CFC.sqrt S)ᴴ = S := by
        rw [← star_eq_conjTranspose, hself.star_eq, CFC.sqrt_mul_sqrt_self _ hS.nonneg]
      rw [← rank_self_mul_conjTranspose, h]
    rw [← h1, rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis]
    rfl
  have hFL (x : EuclideanSpace ℝ ι) : F (μ + L x) = ‖L.range.starProjection x‖ ^ 2 := by
    rw [← iSup_sq_div_sqrt hS x, ← hL]
    simp only [hF, ofLp_add, dotProduct_add, add_sub_cancel_left]
  -- the statistic agrees on the range of `x ↦ μ + L x` with a continuous function
  obtain ⟨Q, hQ⟩ : ∃ Q : EuclideanSpace ℝ ι →ₗ[ℝ] L.range,
      ∀ x, (Q (L x) : EuclideanSpace ℝ ι) = L.range.starProjection x := by
    have hker (x) : x ∈ L.rangeᗮ ↔ L x = 0 := by
      have h : L.adjoint = L := (hself.map (toEuclideanCLM (𝕜 := ℝ))).adjoint_eq
      rw [ContinuousLinearMap.orthogonal_range, h]
      rfl
    obtain ⟨Q, hQ⟩ := (L.toLinearMap ∘ₗ L.range.subtype).exists_leftInverse_of_injective <| by
      refine LinearMap.ker_eq_bot'.2 fun k hk ↦ ?_
      exact Subtype.ext (inner_self_eq_zero.1 ((hker k).2 hk _ k.2))
    refine ⟨Q, fun x ↦ ?_⟩
    have h1 : L x = L (L.range.starProjection x) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (hker _).1 (Submodule.sub_starProjection_mem_orthogonal x)
    have h2 := LinearMap.congr_fun hQ (L.range.orthogonalProjectionOnto x)
    rw [h1]
    exact congrArg Subtype.val h2
  have hae : F =ᵐ[multivariateGaussian μ S] fun T ↦ ‖Q (T - μ)‖ ^ 2 := by
    have hrange : range (fun x ↦ μ + L x) = (fun T ↦ T - μ) ⁻¹' (L.range : Set _) := by
      ext T
      simp [sub_eq_iff_eq_add', eq_comm]
    have hmeas : MeasurableSet (range fun x ↦ μ + L x) := by
      rw [hrange]
      exact (Submodule.isClosed_of_finiteDimensional L.range).measurableSet.preimage (by fun_prop)
    filter_upwards [ae_map_mem_range hmeas (by fun_prop)] with T hT
    obtain ⟨x, rfl⟩ := hT
    simp only [hFL, add_sub_cancel_left, ← hQ, Submodule.norm_coe]
  have hQm : Measurable fun T ↦ ‖Q (T - μ)‖ ^ 2 := by
    have : Continuous Q := Q.continuous_of_finiteDimensional
    fun_prop
  rw [Measure.map_congr hae, multivariateGaussian, Measure.map_map hQm (by fun_prop), ← hrank,
    ← stdGaussian_map_norm_sq_starProjection L.range (hrank ▸ hr)]
  congr 1
  ext x
  simp only [Function.comp_apply, add_sub_cancel_left, ← hQ, Submodule.norm_coe, ← hL]

end Maximum

end ProbabilityTheory
