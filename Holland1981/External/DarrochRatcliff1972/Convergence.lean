module

public import Holland1981.Basic.Analysis.GeneralizedIterativeScaling
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Darroch and Ratcliff (1972): generalized iterative scaling

J. N. Darroch and D. Ratcliff, *Generalized iterative scaling for log-linear models*, Annals of
Mathematical Statistics 43 (1972), 1470–1480, <https://doi.org/10.1214/aoms/1177692379>.

The convergence is `GeneralizedIterativeScaling.exists_tendsto_of_step`, with the current values of
the constraints as the denominators and a positive solution of the constraints. The multipliers `l`
exist because the logarithm of `p / π` is orthogonal to every vector that the constraints
annihilate, so it is a linear combination of their rows. -/

@[expose] public section

namespace External.DarrochRatcliff1972

open Finset Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One step of generalized iterative scaling: `p_i` is multiplied by
`∏ r, (h_r / ∑ j, a_rj p_j) ^ a_ri`. -/
noncomputable def step (a : κ → ι → ℝ) (h : κ → ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ p i * ∏ r, (h r / ∑ j, a r j * p j) ^ a r i

section Cyclic

variable {k : ℕ} {a : Fin k → κ → ι → ℝ} {π p : ι → ℝ}

/-- Constraints with nonnegative coefficients whose columns add up to 1, with their current values
as the denominators, satisfy the hypotheses of generalized iterative scaling. -/
private theorem isScheme (ha : ∀ m r i, 0 ≤ a m r i) (ha1 : ∀ m i, ∑ r, a m r i = 1) {y : ι → ℝ}
    (hy : ∀ i, 0 < y i) (m₀ : Fin k) :
    GeneralizedIterativeScaling.IsScheme a (fun m q r ↦ ∑ i, a m r i * q i) y m₀ where
  nonneg := ha
  sum_eq_one := ha1
  solution_nonneg i := (hy i).le
  le_denominator _ _ _ _ _ := le_rfl
  sum_denominator_le m q _ hq := by
    rw [sum_comm]
    simpa only [← sum_mul, ha1, one_mul] using hq
  denominator_eq _ _ := rfl

/-- A positive `p` with `log (p / π)` orthogonal to the vectors that the constraints annihilate has
the form `π_i ∏ m, ∏ r, l_mr ^ a_mri`: `log (p / π)` is a linear combination of the rows of the
constraints, and the multipliers are the exponentials of its coefficients. -/
private theorem exists_multipliers (hπ : ∀ i, 0 < π i) (hp : ∀ i, 0 < p i)
    (h : ∀ w : ι → ℝ, (∀ m r, ∑ i, a m r i * w i = 0) →
      ∑ i, w i * (Real.log (p i) - Real.log (π i)) = 0) :
    ∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧
      ∀ i, p i = π i * ∏ m, ∏ r, l m r ^ a m r i := by
  classical
  let L : Fin k × κ → (ι → ℝ) →ₗ[ℝ] ℝ := fun x ↦ ∑ i, a x.1 x.2 i • LinearMap.proj i
  let K : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, (Real.log (p i) - Real.log (π i)) • LinearMap.proj i
  have hK : K ∈ Submodule.span ℝ (Set.range L) := by
    refine mem_span_of_iInf_ker_le_ker fun w hw ↦ ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hw ⊢
    have h1 := h w fun m r ↦ by simpa [L] using hw (m, r)
    simpa [K, mul_comm] using h1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hK
  refine ⟨fun m r ↦ Real.exp (c (m, r)), fun _ _ ↦ Real.exp_pos _, fun i ↦ ?_⟩
  have h1 : ∑ m, ∑ r, c (m, r) * a m r i = Real.log (p i) - Real.log (π i) := by
    simpa [L, K, Pi.single_apply, Fintype.sum_prod_type] using
      LinearMap.congr_fun hc (Pi.single i 1)
  simp only [← Real.exp_mul, ← Real.exp_sum]
  rw [h1, Real.exp_sub, Real.exp_log (hp i), Real.exp_log (hπ i), mul_div_cancel₀ _ (hπ i).ne']

/-- The converse: when `p` has this form, `log (p / π)` is orthogonal to the vectors that the
constraints annihilate. -/
private theorem sum_mul_log_sub_eq_zero (hπ : ∀ i, 0 < π i) {l : Fin k → κ → ℝ}
    (hl : ∀ m r, 0 < l m r) (hp : ∀ i, p i = π i * ∏ m, ∏ r, l m r ^ a m r i) {w : ι → ℝ}
    (hw : ∀ m r, ∑ i, a m r i * w i = 0) :
    ∑ i, w i * (Real.log (p i) - Real.log (π i)) = 0 := by
  have h1 : ∀ i, w i * (Real.log (p i) - Real.log (π i)) =
      ∑ m, ∑ r, a m r i * w i * Real.log (l m r) := by
    intro i
    have h2 : ∀ m r, 0 < l m r ^ a m r i := fun m r ↦ Real.rpow_pos_of_pos (hl m r) _
    rw [hp, Real.log_mul (hπ i).ne' (prod_pos fun m _ ↦ prod_pos fun r _ ↦ h2 m r).ne',
      add_sub_cancel_left, Real.log_prod fun m _ ↦ (prod_pos fun r _ ↦ h2 m r).ne', mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Real.log_prod fun r _ ↦ (h2 m r).ne', mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Real.log_rpow (hl m r)]
    ring
  rw [sum_congr rfl fun i _ ↦ h1 i, sum_comm]
  refine sum_eq_zero fun m _ ↦ ?_
  rw [sum_comm]
  exact sum_eq_zero fun r _ ↦ by rw [← sum_mul, hw, zero_mul]

/-- The convergence for several sets of constraints, whose steps are applied cyclically. The limit
does not depend on the sequence, by the uniqueness of the solution with multipliers
(`GeneralizedIterativeScaling.eq_of_tendsto` for constant sequences). -/
private theorem cyclic [NeZero k] {h : Fin k → κ → ℝ} (hπ : ∀ i, 0 < π i)
    (hπ1 : ∑ i, π i ≤ 1) (ha : ∀ m r i, 0 ≤ a m r i)
    (ha1 : ∀ m i, ∑ r, a m r i = 1) (hh1 : ∀ m, ∑ r, h m r = 1)
    (consistent : ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ m r, ∑ i, a m r i * q i = h m r) :
    ∃ p : ι → ℝ, ((∀ i, 0 < p i) ∧ (∀ m r, ∑ i, a m r i * p i = h m r) ∧
        ∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧ ∀ i, p i = π i * ∏ m, ∏ r, l m r ^ a m r i) ∧
      (∀ p' : ι → ℝ, (∀ i, 0 < p' i) → (∀ m r, ∑ i, a m r i * p' i = h m r) →
        (∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧ ∀ i, p' i = π i * ∏ m, ∏ r, l m r ^ a m r i) →
          p' = p) ∧
      ∀ q : ℕ → ι → ℝ, q 0 = π →
        (∀ n, q (n + 1) = step (a (Fin.ofNat k n)) (h (Fin.ofNat k n)) (q n)) →
        Tendsto q atTop (𝓝 p) := by
  obtain ⟨y, hy, hyh⟩ := consistent
  have hrows : ∀ (m : Fin k) (z : ι → ℝ), ∑ r, ∑ i, a m r i * z i = ∑ i, z i := by
    intro m z
    rw [sum_comm]
    simp only [← sum_mul, ha1, one_mul]
  have hy1 : ∑ i, y i = 1 := by
    rw [← hrows 0 y, sum_congr rfl fun r _ ↦ hyh 0 r, hh1]
  have hstep : ∀ m q, step (a m) (h m) q =
      GeneralizedIterativeScaling.step (a m) (fun q r ↦ ∑ i, a m r i * q i) y q := by
    intro m q
    funext i
    simp only [step, GeneralizedIterativeScaling.step, hyh]
  -- The limit of a sequence of steps, with its multipliers.
  have hlim : ∀ q : ℕ → ι → ℝ, q 0 = π →
      (∀ n, q (n + 1) = step (a (Fin.ofNat k n)) (h (Fin.ofNat k n)) (q n)) →
      ∃ p : ι → ℝ, (∀ i, 0 < p i) ∧ (∀ m r, ∑ i, a m r i * p i = h m r) ∧
        (∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧
          ∀ i, p i = π i * ∏ m, ∏ r, l m r ^ a m r i) ∧ Tendsto q atTop (𝓝 p) := by
    intro q hq₀ hq
    obtain ⟨p, -, h1, h2, h3⟩ := GeneralizedIterativeScaling.exists_tendsto_of_step
      (isScheme ha ha1 hy 0) GeneralizedIterativeScaling.exists_ofNat_add_eq
      (Q := q) (by rwa [hq₀]) (by rwa [hq₀, hy1]) fun n ↦ (hq n).trans (hstep _ _)
    obtain ⟨h4, h5⟩ := h3 hy
    rw [hq₀] at h5
    exact ⟨p, h4, fun m r ↦ (h1 m r).trans (hyh m r), exists_multipliers hπ h4 h5, h2⟩
  -- Two solutions with multipliers are equal.
  have huniq : ∀ p p' : ι → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < p' i) →
      (∀ m r, ∑ i, a m r i * p i = h m r) → (∀ m r, ∑ i, a m r i * p' i = h m r) →
      (∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧
        ∀ i, p i = π i * ∏ m, ∏ r, l m r ^ a m r i) →
      (∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧
        ∀ i, p' i = π i * ∏ m, ∏ r, l m r ^ a m r i) → p' = p := by
    rintro p p' hp hp' hph hph' ⟨l, hl, hpl⟩ ⟨l', hl', hpl'⟩
    have hw : ∀ m r, ∑ i, a m r i * (p' i - p i) = 0 := fun m r ↦ by
      simp only [mul_sub, sum_sub_distrib, hph, hph', sub_self]
    refine GeneralizedIterativeScaling.eq_of_tendsto (q₀ := π) ?_ (fun _ ↦ hp') (fun _ ↦ hp)
      tendsto_const_nhds tendsto_const_nhds
      (fun _ ↦ sum_mul_log_sub_eq_zero hπ hl' hpl' hw)
      fun _ ↦ sum_mul_log_sub_eq_zero hπ hl hpl hw
    rw [← hrows 0 p', ← hrows 0 p]
    simp only [hph, hph']
  obtain ⟨p, hp, hph, hpl, -⟩ := hlim
    (fun n ↦ n.rec π fun n q ↦ step (a (Fin.ofNat k n)) (h (Fin.ofNat k n)) q) rfl fun _ ↦ rfl
  refine ⟨p, ⟨hp, hph, hpl⟩, fun p' hp' hph' hpl' ↦ huniq p p' hp hp' hph hph' hpl hpl',
    fun q hq₀ hq ↦ ?_⟩
  obtain ⟨p', hp', hph', hpl', hqp⟩ := hlim q hq₀ hq
  rwa [huniq p p' hp hp' hph hph' hpl hpl'] at hqp

end Cyclic

set_option linter.unusedVariables false in
/-- **Darroch and Ratcliff (1972), Theorem 1** (`darroch1972:theorem:1`). The constraints
`∑ i, a_ri p_i = h_r` are consistent: they have a positive solution. Then the iterates of the
algorithm from a positive sub-probability function `π` converge to the unique positive solution of
the constraints of the form `p_i = π_i ∏ r, l_r ^ a_ri`. The proof does not use that the `h_r` are
positive. -/
theorem theorem1 {a : κ → ι → ℝ} {h : κ → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1)
    (ha : ∀ r i, 0 ≤ a r i) (ha1 : ∀ i, ∑ r, a r i = 1) (hh : ∀ r, 0 < h r) (hh1 : ∑ r, h r = 1)
    (consistent : ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ r, ∑ i, a r i * q i = h r) :
    ∃ p : ι → ℝ, ((∀ i, 0 < p i) ∧ (∀ r, ∑ i, a r i * p i = h r) ∧
        ∃ l : κ → ℝ, (∀ r, 0 < l r) ∧ ∀ i, p i = π i * ∏ r, l r ^ a r i) ∧
      (∀ p' : ι → ℝ, (∀ i, 0 < p' i) → (∀ r, ∑ i, a r i * p' i = h r) →
        (∃ l : κ → ℝ, (∀ r, 0 < l r) ∧ ∀ i, p' i = π i * ∏ r, l r ^ a r i) → p' = p) ∧
      Tendsto (fun n ↦ (step a h)^[n] π) atTop (𝓝 p) := by
  obtain ⟨p, ⟨hp, hph, l, hl, hpl⟩, huniq, hlim⟩ := cyclic (k := 1) (a := fun _ ↦ a)
    (h := fun _ ↦ h) hπ hπ1 (fun _ ↦ ha) (fun _ ↦ ha1) (fun _ ↦ hh1)
    (consistent.imp fun q hq ↦ ⟨hq.1, fun _ ↦ hq.2⟩)
  refine ⟨p, ⟨hp, hph 0, l 0, hl 0, by simpa using hpl⟩, fun p' hp' hph' ⟨l', hl', hpl'⟩ ↦ ?_, ?_⟩
  · exact huniq p' hp' (fun _ ↦ hph') ⟨fun _ ↦ l', fun _ ↦ hl', by simpa using hpl'⟩
  · exact hlim _ rfl fun n ↦ Function.iterate_succ_apply' _ _ _

set_option linter.unusedVariables false in
/-- **Darroch and Ratcliff (1972), Corollary 2** (`darroch1972:corollary:2`). The same for several
sets of constraints that have a common positive solution, whose steps are applied cyclically. The
proof does not use that the `h_mr` are positive. -/
theorem corollary2 {k : ℕ} [NeZero k] {a : Fin k → κ → ι → ℝ} {h : Fin k → κ → ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1) (ha : ∀ m r i, 0 ≤ a m r i)
    (ha1 : ∀ m i, ∑ r, a m r i = 1) (hh : ∀ m r, 0 < h m r) (hh1 : ∀ m, ∑ r, h m r = 1)
    (consistent : ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ m r, ∑ i, a m r i * q i = h m r) :
    ∃ p : ι → ℝ, ((∀ i, 0 < p i) ∧ (∀ m r, ∑ i, a m r i * p i = h m r) ∧
        ∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧ ∀ i, p i = π i * ∏ m, ∏ r, l m r ^ a m r i) ∧
      (∀ p' : ι → ℝ, (∀ i, 0 < p' i) → (∀ m r, ∑ i, a m r i * p' i = h m r) →
        (∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧ ∀ i, p' i = π i * ∏ m, ∏ r, l m r ^ a m r i) →
          p' = p) ∧
      ∀ q : ℕ → ι → ℝ, q 0 = π →
        (∀ n, q (n + 1) = step (a (Fin.ofNat k n)) (h (Fin.ofNat k n)) (q n)) →
        Tendsto q atTop (𝓝 p) :=
  cyclic hπ hπ1 ha ha1 hh1 consistent

end External.DarrochRatcliff1972
