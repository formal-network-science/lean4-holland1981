module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Finite exponential families with linear constraints

The probability functions `exp (L η x) / ∑_y exp (L η y)` on a finite set, where `L η x` is linear
in the parameter `η`. When the parameters range over a linear subspace `V`, the maximum likelihood
estimates in `V` are the solutions of the likelihood equations: for each direction `ζ` of `V`, the
statistic `L ζ` equals its expected value. -/

@[expose] public section

namespace FiniteExpFamily

open Finset

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- The probability function of the exponential family with the logarithmic weights `L η x`. -/
noncomputable def prob (L : E →ₗ[ℝ] ι → ℝ) (η : E) (x : ι) : ℝ :=
  Real.exp (L η x) / ∑ y, Real.exp (L η y)

/-- The expected value of a statistic. -/
noncomputable def mean (L : E →ₗ[ℝ] ι → ℝ) (η : E) (S : ι → ℝ) : ℝ := ∑ x, prob L η x * S x

variable (L : E →ₗ[ℝ] ι → ℝ)

/-- The values of the exponential family are positive. -/
theorem prob_pos (η : E) (x : ι) : 0 < prob L η x :=
  div_pos (Real.exp_pos _) (sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨x, mem_univ x⟩)

/-- The values of the exponential family add up to 1. -/
theorem sum_prob [Nonempty ι] (η : E) : ∑ x, prob L η x = 1 := by
  have h : 0 < ∑ y, Real.exp (L η y) := sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  simp only [prob, ← sum_div]
  exact div_self h.ne'

/-- The reciprocal of the likelihood of `x` is `∑_y exp (L η y - L η x)`. -/
theorem inv_prob (η : E) (x : ι) : (prob L η x)⁻¹ = ∑ y, Real.exp (L η y - L η x) := by
  simp only [prob, inv_div, sum_div, ← Real.exp_sub]

/-- The probability of `y` in terms of that of `x`. -/
theorem prob_eq_mul_exp (η : E) (x y : ι) :
    prob L η y = prob L η x * Real.exp (L η y - L η x) := by
  simp only [prob, Real.exp_sub]
  field_simp

/-- A statistic equals its expected value at `x` if and only if its differences from its value at
`x` have mean zero. -/
theorem eq_mean_iff (η : E) (x : ι) (S : ι → ℝ) :
    S x = mean L η S ↔ ∑ y, prob L η y * (S y - S x) = 0 := by
  have : Nonempty ι := ⟨x⟩
  simp only [mean, mul_sub, sum_sub_distrib, ← sum_mul, sum_prob, one_mul, sub_eq_zero]
  exact eq_comm

/-- The likelihood equations are necessary: the derivative of the likelihood in a direction `ζ`
vanishes at a maximum over the line `η + t ζ`. -/
theorem eq_mean_of_forall_prob_le {η ζ : E} {x : ι}
    (h : ∀ t : ℝ, prob L (η + t • ζ) x ≤ prob L η x) : L ζ x = mean L η (L ζ) := by
  rw [eq_mean_iff]
  have hd : HasDerivAt (fun t : ℝ ↦ ∑ y, Real.exp ((L η y - L η x) + t * (L ζ y - L ζ x)))
      (∑ y, Real.exp ((L η y - L η x) + 0 * (L ζ y - L ζ x)) * (1 * (L ζ y - L ζ x))) 0 :=
    HasDerivAt.fun_sum fun y _ ↦
      (((hasDerivAt_id (0 : ℝ)).mul_const (L ζ y - L ζ x)).const_add _).exp
  have hmin : IsLocalMin
      (fun t : ℝ ↦ ∑ y, Real.exp ((L η y - L η x) + t * (L ζ y - L ζ x))) 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have h1 := (inv_le_inv₀ (prob_pos L η x) (prob_pos L (η + t • ζ) x)).2 (h t)
    rw [inv_prob, inv_prob] at h1
    simp only [zero_mul, add_zero]
    refine h1.trans_eq (sum_congr rfl fun y _ ↦ ?_)
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
  have h0 := hmin.hasDerivAt_eq_zero hd
  simp only [zero_mul, add_zero, one_mul] at h0
  rw [← mul_zero (prob L η x), ← h0, mul_sum]
  exact sum_congr rfl fun y _ ↦ by rw [prob_eq_mul_exp L η x y, mul_assoc]

/-- The likelihood equations are sufficient: by the convexity of the exponential, the likelihood of
`η'` is at most that of `η` when the statistic of the direction `η' - η` equals its expected
value under `η`. -/
theorem prob_le_of_eq_mean {η η' : E} {x : ι} (h : L (η' - η) x = mean L η (L (η' - η))) :
    prob L η' x ≤ prob L η x := by
  have : Nonempty ι := ⟨x⟩
  rw [eq_mean_iff] at h
  have hJ := convexOn_exp.map_sum_le (t := univ) (w := prob L η)
    (p := fun y ↦ L (η' - η) y - L (η' - η) x) (fun y _ ↦ (prob_pos L η y).le) (sum_prob L η)
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, h, Real.exp_zero] at hJ
  rw [← inv_le_inv₀ (prob_pos L η x) (prob_pos L η' x), inv_prob L η' x,
    inv_le_iff_one_le_mul₀ (prob_pos L η x), sum_mul]
  refine hJ.trans_eq (sum_congr rfl fun y _ ↦ ?_)
  rw [prob_eq_mul_exp L η x y, mul_assoc, ← Real.exp_add, mul_comm]
  congr 2
  simp only [map_sub, Pi.sub_apply]
  ring

/-- **The likelihood equations.** A parameter `η` of the linear subspace `V` maximizes the
likelihood of `x` over `V` if and only if the statistic of each direction of `V` equals its
expected value. -/
theorem forall_prob_le_iff (V : Submodule ℝ E) {η : E} (hη : η ∈ V) (x : ι) :
    (∀ η' ∈ V, prob L η' x ≤ prob L η x) ↔ ∀ ζ ∈ V, L ζ x = mean L η (L ζ) :=
  ⟨fun h _ hζ ↦ eq_mean_of_forall_prob_le L fun t ↦ h _ (V.add_mem hη (V.smul_mem t hζ)),
    fun h _ hη' ↦ prob_le_of_eq_mean L (h _ (V.sub_mem hη' hη))⟩

/-- Two members of an exponential family are equal if the statistic of the difference of their
parameters has the same mean under both. -/
theorem prob_eq_of_mean_eq {η η' : E} (h : mean L η (L (η' - η)) = mean L η' (L (η' - η))) :
    prob L η = prob L η' := by
  funext x
  have : Nonempty ι := ⟨x⟩
  have hZ : ∀ ζ : E, 0 < ∑ y, Real.exp (L ζ y) := fun ζ ↦
    sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty
  have hlog : ∀ (ζ : E) (y : ι),
      Real.log (prob L ζ y) = L ζ y - Real.log (∑ z, Real.exp (L ζ z)) := fun ζ y ↦ by
    rw [prob, Real.log_div (Real.exp_pos _).ne' (hZ ζ).ne', Real.log_exp]
  -- the symmetrized Kullback-Leibler divergence of the two distributions
  have hsum : ∑ y, (prob L η' y - prob L η y) *
      (Real.log (prob L η' y) - Real.log (prob L η y)) = 0 := by
    have h1 : ∑ y, (prob L η' y - prob L η y) * L (η' - η) y = 0 := by
      simp only [sub_mul, sum_sub_distrib]
      exact sub_eq_zero.2 h.symm
    have h2 : ∑ y, (prob L η' y - prob L η y) = 0 := by
      rw [sum_sub_distrib, sum_prob, sum_prob, sub_self]
    have h3 : ∀ y, (prob L η' y - prob L η y) *
        (Real.log (prob L η' y) - Real.log (prob L η y)) =
        (prob L η' y - prob L η y) * L (η' - η) y - (prob L η' y - prob L η y) *
          (Real.log (∑ z, Real.exp (L η' z)) - Real.log (∑ z, Real.exp (L η z))) := by
      intro y
      rw [hlog, hlog, map_sub, Pi.sub_apply]
      ring
    simp only [h3, sum_sub_distrib (f := fun y ↦ (prob L η' y - prob L η y) * L (η' - η) y),
      h1, ← sum_mul, h2, zero_mul, sub_zero]
  have hnn : ∀ y ∈ univ, 0 ≤ (prob L η' y - prob L η y) *
      (Real.log (prob L η' y) - Real.log (prob L η y)) := by
    intro y _
    rcases le_total (prob L η' y) (prob L η y) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hle)
        (sub_nonpos.2 (Real.log_le_log (prob_pos L η' y) hle))
    · exact mul_nonneg (sub_nonneg.2 hle)
        (sub_nonneg.2 (Real.log_le_log (prob_pos L η y) hle))
  rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 hsum x (mem_univ x)) with h0 | h0
  · exact (sub_eq_zero.1 h0).symm
  · exact Real.log_injOn_pos (prob_pos L η x) (prob_pos L η' x) (sub_eq_zero.1 h0).symm

/-- The maximum likelihood estimates in a linear subspace `V` give one probability function. -/
theorem prob_eq_of_forall_prob_le (V : Submodule ℝ E) {η η' : E} (hη : η ∈ V) (hη' : η' ∈ V) {x : ι}
    (h : ∀ ζ ∈ V, prob L ζ x ≤ prob L η x) (h' : ∀ ζ ∈ V, prob L ζ x ≤ prob L η' x) :
    prob L η = prob L η' :=
  prob_eq_of_mean_eq L <| by
    rw [← (forall_prob_le_iff L V hη x).1 h _ (V.sub_mem hη' hη),
      ← (forall_prob_le_iff L V hη' x).1 h' _ (V.sub_mem hη' hη)]

end FiniteExpFamily
