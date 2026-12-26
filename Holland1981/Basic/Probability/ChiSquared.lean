module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.ComplexMGF

/-! # The chi-squared law

The sum of the squares of `n` independent standard normal variables has the gamma law of shape
`n / 2` and rate `1 / 2`, the chi-squared law with `n` degrees of freedom. More generally, that is
the law of the squared norm of the orthogonal projection of a standard Gaussian vector to a subspace
of dimension `n`.

## Main statements

* `MeasureTheory.Measure.ext_of_mgf_id_eq`: a law on the real line with a moment-generating function
  that is finite near 0 is determined by it.
* `ProbabilityTheory.mgf_id_gammaMeasure`: the moment-generating function of a gamma law.
* `ProbabilityTheory.pi_gaussianReal_map_sum_sq`: the sum of the squares of independent standard
  normal variables.
* `ProbabilityTheory.stdGaussian_map_orthogonalProjectionOnto`: the orthogonal projection of a
  standard Gaussian vector to a subspace is a standard Gaussian vector of the subspace.
* `ProbabilityTheory.stdGaussian_map_norm_sq_starProjection`: the law of its squared norm.
* `ProbabilityTheory.multivariateGaussian_map_iSup_sq_div`: the law of the maximum of the squares of
  the standardized linear combinations of the coordinates of a multivariate normal vector. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

/-- Two finite measures on the real line with the same moment-generating function are equal, if the
function is finite in a neighborhood of 0. -/
theorem MeasureTheory.Measure.ext_of_mgf_id_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsFiniteMeasure ν] (h0 : 0 ∈ interior (integrableExpSet id μ)) (h : mgf id μ = mgf id ν) :
    μ = ν := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact eqOn_complexMGF_of_mgf h (by simpa using h0)

namespace ProbabilityTheory

/-! ### The moment-generating function of a gamma law -/

section Gamma

variable {a r : ℝ}

/-- The integral of a function for a gamma law, as an integral over the positive half-line. -/
private lemma integral_gammaMeasure (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂gammaMeasure a r =
      ∫ x in Ioi 0, r ^ a / Gamma a * (x ^ (a - 1) * exp (-(r * x)) * f x) := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (by unfold gammaPDF; fun_prop)
    (by simp [gammaPDF]), ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), gammaPDFReal, smul_eq_mul]
  rcases lt_or_gt_of_ne hx with h | h
  · simp [h.not_ge, h.not_gt]
  · simp only [h.le, ite_true, indicator_of_mem (mem_Ioi.2 h)]
    ring

/-- The moment-generating function of the gamma law of shape `a` and rate `r` is `(r / (r - t)) ^ a`
for `t < r`. -/
theorem mgf_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : t < r) :
    mgf id (gammaMeasure a r) t = (r / (r - t)) ^ a := by
  have hrt : 0 < r - t := sub_pos.2 ht
  have h (x : ℝ) : x ^ (a - 1) * exp (-(r * x)) * exp (t * id x) =
      x ^ (a - 1) * exp (-((r - t) * x)) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    simp only [id]
    ring
  rw [mgf, integral_gammaMeasure ha hr]
  simp only [h]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi ha hrt, div_rpow hr.le hrt.le,
    one_div, inv_rpow hrt.le]
  have := (Gamma_pos_of_pos ha).ne'
  field_simp

/-- The moment-generating function of the gamma law of rate `r` is infinite at `t ≥ r`, where its
value is 0 by convention. -/
theorem mgf_id_gammaMeasure_of_le (ha : 0 < a) (hr : 0 < r) {t : ℝ} (ht : r ≤ t) :
    mgf id (gammaMeasure a r) t = 0 := by
  rw [mgf, integral_gammaMeasure ha hr, integral_const_mul]
  refine mul_eq_zero_of_right _ (integral_undef fun h ↦ not_integrableOn_Ioi_rpow (a - 1) ?_)
  refine Integrable.mono' h (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  rw [norm_of_nonneg (by positivity), mul_assoc, ← exp_add]
  refine le_mul_of_one_le_right (by positivity) (one_le_exp ?_)
  simp only [id]
  nlinarith

end Gamma

/-! ### Sums of squares of independent standard normal variables -/

/-- The moment-generating function of the square of a standard normal variable is
`(1 - 2 t) ^ (- 1 / 2)` for `t < 1 / 2`. Otherwise it is infinite, and its value is 0 by convention,
as is that of the square root. -/
theorem integral_exp_mul_sq_gaussianReal (t : ℝ) :
    ∫ x, exp (t * x ^ 2) ∂gaussianReal 0 1 = √(1 / 2 / (1 / 2 - t)) := by
  have h (x : ℝ) : gaussianPDFReal 0 1 x • exp (t * x ^ 2) =
      (√(2 * π))⁻¹ * exp (-(1 / 2 - t) * x ^ 2) := by
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [h]
  rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_mul (by positivity)]
  congr 1
  field_simp

variable {ι : Type*} [Fintype ι]

/-- **The chi-squared law**: the sum of the squares of `n` independent standard normal variables,
`n` positive, has the gamma law of shape `n / 2` and rate `1 / 2`. -/
theorem pi_gaussianReal_map_sum_sq [Nonempty ι] :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, x i ^ 2) =
      gammaMeasure (Fintype.card ι / 2) (1 / 2) := by
  have ha : (0 : ℝ) < Fintype.card ι / 2 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    positivity
  have := isProbabilityMeasure_gammaMeasure ha one_half_pos
  have hm : Measurable fun x : ι → ℝ ↦ ∑ i, x i ^ 2 := Finset.measurable_sum _ (by fun_prop)
  have hmgf : mgf id (gammaMeasure (Fintype.card ι / 2) (1 / 2)) =
      mgf id ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, x i ^ 2)) := by
    ext t
    rw [mgf_id_map hm.aemeasurable]
    unfold mgf
    simp only [Finset.mul_sum, exp_sum]
    rw [← mgf, integral_fintype_prod_eq_pow (fun x : ℝ ↦ exp (t * x ^ 2)),
      integral_exp_mul_sq_gaussianReal]
    rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [mgf_id_gammaMeasure ha one_half_pos ht, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul]
      · congr 1
        ring
      · have := sub_pos.2 ht
        positivity
    · rw [mgf_id_gammaMeasure_of_le ha one_half_pos ht, sqrt_eq_zero_of_nonpos, zero_pow]
      · exact Fintype.card_ne_zero
      · exact div_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.2 ht)
  refine (Measure.ext_of_mgf_id_eq ?_ hmgf).symm
  rw [mem_interior]
  refine ⟨Iio (1 / 2), fun t ht ↦ ?_, isOpen_Iio, by norm_num⟩
  by_contra h
  have h1 := integral_undef h
  have h2 := mgf_id_gammaMeasure ha one_half_pos ht
  rw [mgf, h1] at h2
  have : 0 < 1 / 2 - t := sub_pos.2 ht
  have : 0 < (1 / 2 / (1 / 2 - t)) ^ ((Fintype.card ι : ℝ) / 2) := by positivity
  exact this.ne h2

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
