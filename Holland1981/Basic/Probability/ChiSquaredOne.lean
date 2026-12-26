module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
import NetworkScience.ForMathlib.Probability.ChiSquared
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The chi-squared law with one degree of freedom

The moments of a gamma law, and bounds for the distribution function of the chi-squared law with one
degree of freedom, the gamma law of shape `1 / 2` and rate `1 / 2`.

## Main statements

* `ProbabilityTheory.integral_pow_gammaMeasure`: the moments of a gamma law, with its mean
  `integral_id_gammaMeasure` and its variance `variance_id_gammaMeasure`.
* `ProbabilityTheory.gammaMeasure_half_Iic_sq`: its distribution function, as an integral.
* `ProbabilityTheory.gammaMeasure_half_Iic_sq_le` and `le_gammaMeasure_half_Iic_sq`: bounds for the
  distribution function by the partial sums of its power series, which alternates.
* `ProbabilityTheory.gammaMeasure_half_Ici_le`: an exponential bound for the tail. -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Finset Real

/-! ### The moments of a gamma law -/

section Gamma

variable {a r : ℝ}

/-- The moments of the gamma law of shape `a` and rate `r`. -/
theorem integral_pow_gammaMeasure (ha : 0 < a) (hr : 0 < r) (n : ℕ) :
    ∫ x, x ^ n ∂gammaMeasure a r = Gamma (a + n) / (Gamma a * r ^ n) := by
  have hΓ := Gamma_pos_of_pos ha
  have h : ∀ x ∈ Ioi (0 : ℝ), gammaPDFReal a r x * x ^ n =
      r ^ a / Gamma a * (x ^ (a + n - 1) * exp (-(r * x))) := by
    intro x hx
    have hx : 0 < x := hx
    rw [gammaPDFReal, ite_eq_left hx.le, add_sub_right_comm, rpow_add_natCast hx.ne']
    ring
  have h' : ∀ x ∈ (Ioi (0 : ℝ))ᶜ, gammaPDFReal a r x * x ^ n = 0 ∨ x = 0 := by
    intro x hx
    rcases (not_lt.1 hx).lt_or_eq with h0 | h0
    · exact .inl (by simp [gammaPDFReal, h0.not_ge])
    · exact .inr h0
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (by unfold gammaPDF; fun_prop)
    (by simp [gammaPDF])]
  have h2 : ∫ x, (gammaPDF a r x).toReal • x ^ n = ∫ x in Ioi 0, gammaPDFReal a r x * x ^ n := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 0] with x hx
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x), smul_eq_mul]
    by_cases hx' : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx']
    · rw [indicator_of_notMem hx']
      exact (h' x hx').resolve_right hx
  rw [h2, setIntegral_congr_fun measurableSet_Ioi h, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr, one_div, inv_rpow hr.le,
    rpow_add_natCast hr.ne']
  have := rpow_pos_of_pos hr a
  field_simp

/-- The mean of the gamma law of shape `a` and rate `r` is `a / r`. -/
theorem integral_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) : ∫ x, x ∂gammaMeasure a r = a / r := by
  have h := integral_pow_gammaMeasure ha hr 1
  have := Gamma_pos_of_pos ha
  simp only [pow_one, Nat.cast_one, Gamma_add_one ha.ne'] at h
  rw [h]
  field_simp

/-- The variance of the gamma law of shape `a` and rate `r` is `a / r ^ 2`. -/
theorem variance_id_gammaMeasure (ha : 0 < a) (hr : 0 < r) :
    variance id (gammaMeasure a r) = a / r ^ 2 := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hΓ := Gamma_pos_of_pos ha
  have h2 : ∫ x, x ^ 2 ∂gammaMeasure a r = a * (a + 1) / r ^ 2 := by
    rw [integral_pow_gammaMeasure ha hr, Nat.cast_two, ← one_add_one_eq_two, ← add_assoc,
      Gamma_add_one (by positivity), Gamma_add_one ha.ne']
    field_simp
  have hL : MemLp id 2 (gammaMeasure a r) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    refine Integrable.of_integral_ne_zero ?_
    simp only [id, h2]
    positivity
  rw [variance_eq_sub hL]
  simp only [Pi.pow_apply, id, h2, integral_id_gammaMeasure ha hr]
  field_simp
  ring

end Gamma

/-! ### The distribution function -/

/-- The distribution function of the chi-squared law with one degree of freedom. -/
theorem gammaMeasure_half_Iic_sq {c : ℝ} (hc : 0 ≤ c) :
    (gammaMeasure (1 / 2) (1 / 2)).real (Iic (c ^ 2)) =
      √(2 / π) * ∫ u in (0 : ℝ)..c, exp (-(u ^ 2 / 2)) := by
  have hpre : (fun x : ℝ ↦ x ^ 2) ⁻¹' Iic (c ^ 2) = Icc (-c) c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Icc]
    rw [sq_le_sq, abs_of_nonneg hc, abs_le]
  have hcont : Continuous fun u : ℝ ↦ exp (-(u ^ 2 / 2)) := by fun_prop
  have heven : ∫ u in -c..0, exp (-(u ^ 2 / 2)) = ∫ u in (0 : ℝ)..c, exp (-(u ^ 2 / 2)) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := c) fun u : ℝ ↦ exp (-(u ^ 2 / 2))
    simp only [neg_sq, neg_zero] at this
    exact this.symm
  have hpdf : ∀ u, gaussianPDFReal 0 1 u = (√(2 * π))⁻¹ * exp (-(u ^ 2 / 2)) := fun u ↦ by
    simp [gaussianPDFReal, neg_div]
  have hconst : (√(2 * π))⁻¹ * 2 = √(2 / π) := by
    rw [sqrt_div zero_le_two, sqrt_mul zero_le_two]
    have := Real.sqrt_pos.2 pi_pos
    have h2 := Real.mul_self_sqrt zero_le_two
    field_simp
    linarith
  rw [← gaussianReal_map_sq, map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre,
    measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  simp only [hpdf]
  rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable _ 0) (hcont.intervalIntegrable 0 _), heven, ← hconst]
  ring

/-! ### Numerical bounds -/

/-- The partial sums of the exponential series at `-v`, `v ≥ 0`, are alternately above and below
`exp (-v)`. -/
theorem neg_one_pow_mul_exp_neg_sub_nonneg (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ (-1) ^ n * (exp (-v) - ∑ k ∈ range n, (-v) ^ k / k.factorial) := by
  induction n generalizing v with
  | zero => simpa using (exp_pos _).le
  | succ n ih =>
    let f : ℝ → ℝ := fun v ↦
      (-1) ^ (n + 1) * (exp (-v) - ∑ k ∈ range (n + 1), (-v) ^ k / k.factorial)
    have hd : ∀ v, HasDerivAt f
        ((-1) ^ n * (exp (-v) - ∑ k ∈ range n, (-v) ^ k / k.factorial)) v := by
      intro v
      have h1 : HasDerivAt (fun v ↦ ∑ k ∈ range (n + 1), (-v) ^ k / (k.factorial : ℝ))
          (∑ k ∈ range (n + 1), (k * (-v) ^ (k - 1) * (-1)) / (k.factorial : ℝ)) v :=
        HasDerivAt.fun_sum fun k _ ↦ (((hasDerivAt_neg v).pow k).div_const _)
      have h2 := (((hasDerivAt_neg v).exp).sub h1).const_mul ((-1) ^ (n + 1))
      refine h2.congr_deriv ?_
      rw [sum_range_succ']
      have h3 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (-v) ^ (k + 1 - 1) * (-1) / (k + 1).factorial =
          -((-v) ^ k / k.factorial) := by
        intro k
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
        have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      simp only [h3, sum_neg_distrib, Nat.cast_zero, zero_mul, zero_div, add_zero]
      ring
    have hmono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun v _ ↦ (hd v).continuousAt.continuousWithinAt)
        (fun v _ ↦ (hd v).differentiableAt.differentiableWithinAt) fun v hv ↦ by
          rw [(hd v).deriv]
          exact ih (interior_subset hv)
    have h0 : f 0 = 0 := by simp [f, sum_range_succ']
    exact h0.symm.trans_le (hmono self_mem_Ici hv hv)

/-- The partial sums of the power series of `∫_0^c exp (-u ^ 2 / 2) du`. -/
noncomputable def halfNormalSum (n : ℕ) (c : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1) ^ k * c ^ (2 * k + 1) / (2 ^ k * k.factorial * (2 * k + 1))

/-- The partial sums of the power series of `∫_0^c exp (-u ^ 2 / 2) du` are alternately above and
below the integral. -/
theorem neg_one_pow_mul_integral_sub_nonneg (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ (-1) ^ n * ((∫ u in (0 : ℝ)..c, exp (-(u ^ 2 / 2))) - halfNormalSum n c) := by
  have h1 : halfNormalSum n c =
      ∫ u in (0 : ℝ)..c, ∑ k ∈ range n, (-(u ^ 2 / 2)) ^ k / k.factorial := by
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ by
      apply Continuous.intervalIntegrable; fun_prop]
    refine sum_congr rfl fun k _ ↦ ?_
    have h2 : ∀ u : ℝ, (-(u ^ 2 / 2)) ^ k / k.factorial =
        (-1) ^ k / (2 ^ k * k.factorial) * u ^ (2 * k) := fun u ↦ by
      rw [neg_pow, div_pow, ← pow_mul]
      field_simp
    simp only [h2]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    field_simp
    simp
  rw [h1, ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_nonneg hc fun u _ ↦
    neg_one_pow_mul_exp_neg_sub_nonneg n (by positivity)

/-- An upper bound for the distribution function of the chi-squared law with one degree of freedom:
a partial sum of its power series with an odd number of terms. -/
theorem gammaMeasure_half_Iic_sq_le {n : ℕ} (hn : Odd n) {c : ℝ} (hc : 0 ≤ c) :
    (gammaMeasure (1 / 2) (1 / 2)).real (Iic (c ^ 2)) ≤ √(2 / π) * halfNormalSum n c := by
  have h := neg_one_pow_mul_integral_sub_nonneg n hc
  rw [hn.neg_one_pow] at h
  rw [gammaMeasure_half_Iic_sq hc]
  exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)

/-- A lower bound for the distribution function of the chi-squared law with one degree of freedom:
a partial sum of its power series with an even number of terms. -/
theorem le_gammaMeasure_half_Iic_sq {n : ℕ} (hn : Even n) {c : ℝ} (hc : 0 ≤ c) :
    √(2 / π) * halfNormalSum n c ≤ (gammaMeasure (1 / 2) (1 / 2)).real (Iic (c ^ 2)) := by
  have h := neg_one_pow_mul_integral_sub_nonneg n hc
  rw [hn.neg_one_pow] at h
  rw [gammaMeasure_half_Iic_sq hc]
  exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)

/-- `√(2 / π) = 0.79788…` -/
theorem sqrt_two_div_pi_bounds : 0.79788 < √(2 / π) ∧ √(2 / π) < 0.79789 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  refine ⟨lt_sqrt_of_sq_lt ?_, (sqrt_lt' (by norm_num)).2 ?_⟩
  · rw [lt_div_iff₀ pi_pos]
    nlinarith
  · rw [div_lt_iff₀ pi_pos]
    nlinarith

/-- The tail of the chi-squared law with one degree of freedom is at most that of the measure with
the density `e^(-x/2)`, on the values that are at least 1. -/
theorem gammaMeasure_half_Ici_le {c : ℝ} (hc : 1 ≤ c) :
    (gammaMeasure (1 / 2) (1 / 2)).real (Ici c) ≤ 2 * exp (-(c / 2)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ exp (-(1 / 2) * x)) (Ioi c) :=
    integrableOn_exp_mul_Ioi (by norm_num) _
  have h1 : gammaMeasure (1 / 2) (1 / 2) (Ici c) ≤
      ENNReal.ofReal (∫ x in Ioi c, exp (-(1 / 2) * x)) := by
    rw [gammaMeasure, withDensity_apply _ measurableSet_Ici,
      setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (exp_pos _).le)]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have hx1 : 1 ≤ x := hc.trans (Set.mem_Ioi.1 hx).le
    rw [gammaPDFReal, ite_eq_left (zero_le_one.trans hx1), Real.Gamma_one_half_eq]
    have h2 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) ≤ 1 :=
      rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h3 : x ^ ((1 : ℝ) / 2 - 1) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have h4 : 1 ≤ √π := one_le_sqrt.2 (by linarith [pi_gt_three])
    have h5 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) / √π ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h2.trans h4
    rw [neg_mul]
    refine mul_le_of_le_one_left (exp_pos _).le
      ((mul_le_of_le_one_left (by positivity) h5).trans h3)
  have h3 : ∫ x in Ioi c, exp (-(1 / 2) * x) = 2 * exp (-(c / 2)) := by
    rw [integral_exp_mul_Ioi (by norm_num)]
    norm_num
    ring_nf
  rw [h3] at h1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

end ProbabilityTheory
