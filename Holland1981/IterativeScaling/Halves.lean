module

public import Holland1981.Basic.Analysis.GeneralizedIterativeScaling
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Iterative scaling with the coefficients 1/2

The steps of Section 3.1 are steps of generalized iterative scaling in which every cell belongs with
weight 1/2 to one constraint and with weight 1/2 to another, or with weight 1 to a single one. The
factor of a cell is then the geometric mean of the two ratios. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology GeneralizedIterativeScaling

variable {ι κ K : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {k : ℕ}

/-- The coefficients of the constraints in which the cell `i` has weight 1/2 in the constraint
`(f i).1` and weight 1/2 in the constraint `(f i).2`. -/
noncomputable def halfCoef (f : ι → κ × κ) (r : κ) (i : ι) : ℝ :=
  ((if r = (f i).1 then 1 else 0) + if r = (f i).2 then 1 else 0) / 2

omit [Fintype ι] [Fintype κ] in
/-- The coefficients are nonnegative. -/
theorem halfCoef_nonneg (f : ι → κ × κ) (r : κ) (i : ι) : 0 ≤ halfCoef f r i := by
  unfold halfCoef
  positivity

omit [Fintype ι] in
/-- The sum of the values `C r`, weighted by the coefficients of a cell. -/
theorem sum_mul_halfCoef (f : ι → κ × κ) (C : κ → ℝ) (i : ι) :
    ∑ r, C r * halfCoef f r i = (C (f i).1 + C (f i).2) / 2 := by
  simp only [halfCoef, mul_div_assoc', ← sum_div, mul_add, sum_add_distrib, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true]

omit [Fintype ι] in
/-- The coefficients of a cell add up to 1. -/
theorem sum_halfCoef (f : ι → κ × κ) (i : ι) : ∑ r, halfCoef f r i = 1 := by
  simpa using sum_mul_halfCoef f (fun _ ↦ 1) i

omit [Fintype ι] in
/-- The factor of a cell is the geometric mean of the two ratios. -/
theorem prod_rpow_halfCoef (f : ι → κ × κ) {b : κ → ℝ} {i : ι} (h₁ : 0 ≤ b (f i).1)
    (h₂ : 0 ≤ b (f i).2) : ∏ r, b r ^ halfCoef f r i = √(b (f i).1 * b (f i).2) := by
  have h : ∀ (a : κ), ∏ r, b r ^ (if r = a then (1 / 2 : ℝ) else 0) = b a ^ (1 / 2 : ℝ) := by
    intro a
    rw [Fintype.prod_eq_single a fun r hr ↦ by simp [hr], ite_eq_left rfl]
  rw [Real.sqrt_eq_rpow, Real.mul_rpow h₁ h₂, ← h, ← h, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ ↦ ?_
  unfold halfCoef
  by_cases hr₁ : r = (f i).1 <;> by_cases hr₂ : r = (f i).2
  · rw [ite_eq_left hr₁, ite_eq_left hr₂, ite_eq_left hr₁, ite_eq_left hr₂,
      ← Real.rpow_add_of_nonneg (hr₁ ▸ h₁) (by norm_num) (by norm_num)]
    norm_num
  · rw [ite_eq_left hr₁, ite_eq_right hr₂, ite_eq_left hr₁, ite_eq_right hr₂]
    simp
  · rw [ite_eq_right hr₁, ite_eq_left hr₂, ite_eq_right hr₁, ite_eq_left hr₂]
    simp
  · rw [ite_eq_right hr₁, ite_eq_right hr₂, ite_eq_right hr₁, ite_eq_right hr₂]
    simp

omit [Fintype ι] in
/-- The factor of a cell with weight 1 in a single constraint is the ratio of this constraint. -/
theorem prod_rpow_halfCoef_self (f : ι → κ × κ) (b : κ → ℝ) {i : ι} (h : (f i).2 = (f i).1) :
    ∏ r, b r ^ halfCoef f r i = b (f i).1 := by
  rw [Fintype.prod_eq_single (f i).1 fun r hr ↦ by simp [halfCoef, h, hr]]
  simp [halfCoef, h]

/-- A vector that is orthogonal to every `w` that the rows of `A` annihilate is a combination of the
rows of `A`. -/
theorem exists_eq_sum_of_orthogonal {ν : Type*} [Fintype ν] (A : ν → ι → ℝ) (v : ι → ℝ)
    (h : ∀ w : ι → ℝ, (∀ r, ∑ i, A r i * w i = 0) → ∑ i, w i * v i = 0) :
    ∃ c : ν → ℝ, ∀ i, v i = ∑ r, c r * A r i := by
  classical
  have h1 := mem_span_of_iInf_ker_le_ker (𝕜 := ℝ) (E := ι → ℝ)
    (L := fun r ↦ Fintype.linearCombination ℝ (A r)) (K := Fintype.linearCombination ℝ v) (by
      intro w hw
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Fintype.linearCombination_apply,
        smul_eq_mul] at hw ⊢
      exact h w fun r ↦ by simpa only [mul_comm] using hw r)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  refine ⟨c, fun i ↦ ?_⟩
  have h2 := LinearMap.congr_fun hc (Pi.single i 1)
  simpa [LinearMap.sum_apply, Fintype.linearCombination_apply, Pi.single_apply] using h2.symm

/-- Generalized iterative scaling for constraints with the coefficients 1/2. The steps are `f (s
m)`, and `f (s m₀)` normalizes. The limit `u` of the iterates satisfies the constraints and is a
limit of members `p n` of the log-linear family of the start: `log (p n / q₀)` is the sum over the
sets of constraints of the means of two parameters. -/
theorem exists_tendsto_halfCoef [Fintype K] [DecidableEq K] (f : K → ι → κ × κ) (s : Fin k → K)
    {d : K → (ι → ℝ) → κ → ℝ} {y : ι → ℝ} {m₀ : Fin k}
    (h : IsScheme (fun m ↦ halfCoef (f (s m))) (fun m ↦ d (s m)) y m₀) {q₀ : ι → ℝ}
    (hq₀ : ∀ i, 0 < q₀ i) (hsum : ∑ i, q₀ i ≤ ∑ i, y i)
    (h₀ : ∀ r, ∑ i, halfCoef (f (s m₀)) r i * q₀ i = ∑ i, halfCoef (f (s m₀)) r i * y i) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧
      (∀ m r, ∑ i, halfCoef (f (s m)) r i * u i = ∑ i, halfCoef (f (s m)) r i * y i) ∧
      Tendsto (fun n ↦ (cycle (fun m ↦ halfCoef (f (s m))) (fun m ↦ d (s m)) y)^[n] q₀) atTop
        (𝓝 u) ∧
      ∃ p : ℕ → ι → ℝ, (∀ n i, 0 < p n i) ∧ Tendsto p atTop (𝓝 u) ∧
        (∀ n r, ∑ i, halfCoef (f (s m₀)) r i * p n i = ∑ i, halfCoef (f (s m₀)) r i * y i) ∧
        ∀ n, ∃ C : K → κ → ℝ, (∀ a ∉ Set.range s, C a = 0) ∧
          ∀ i, p n i = q₀ i * Real.exp (∑ a, (C a (f a i).1 + C a (f a i).2) / 2) := by
  obtain ⟨u, hu, hrow, hlim, p, hp, hpu, hw, hnorm⟩ := exists_tendsto h hq₀ hsum
  refine ⟨u, hu, hrow, hlim, p, hp, hpu, hnorm h₀, fun n ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_eq_sum_of_orthogonal
    (fun (r : Fin k × κ) ↦ halfCoef (f (s r.1)) r.2)
    (fun i ↦ Real.log (p n i) - Real.log (q₀ i)) fun w hw' ↦ hw n w fun m r ↦ hw' (m, r)
  refine ⟨fun a r ↦ ∑ m, if a = s m then c (m, r) else 0, fun a ha ↦ ?_, fun i ↦ ?_⟩
  · funext r
    exact sum_eq_zero fun m _ ↦ ite_eq_right fun h1 ↦ ha ⟨m, h1.symm⟩
  · have h1 : Real.log (p n i) - Real.log (q₀ i) = ∑ a, ((∑ m, if a = s m then
        c (m, (f a i).1) else 0) + ∑ m, if a = s m then c (m, (f a i).2) else 0) / 2 := by
      have h2 : ∀ e : K → κ, ∑ a, ∑ m, (if a = s m then c (m, e a) else 0) =
          ∑ m, c (m, e (s m)) := fun e ↦ by
        rw [sum_comm]
        simp only [sum_ite_eq', mem_univ, ite_true]
      rw [hc i, Fintype.sum_prod_type, ← sum_div, sum_add_distrib, h2 fun a ↦ (f a i).1,
        h2 fun a ↦ (f a i).2, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun m _ ↦ sum_mul_halfCoef (f (s m)) (fun r ↦ c (m, r)) i
    rw [← h1, Real.exp_sub, Real.exp_log (hp n i), Real.exp_log (hq₀ i)]
    field_simp [(hq₀ i).ne']

end Holland1981
