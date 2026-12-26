module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Order.Compact

/-! # Lehmann (1959): uniformly most powerful unbiased tests

E. L. Lehmann, *Testing Statistical Hypotheses*, Wiley, New York, 1959, Chapter 4, Theorem 3
(p. 134): the uniformly most powerful unbiased tests of one parameter of a multiparameter
exponential family are conditional tests. This is its case of a point null hypothesis, on a finite
sample space, when the parameters range over the whole space. -/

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

/-! ### The existence -/

/-- The generalized fundamental lemma of Neyman and Pearson, for two side conditions on a finite
space: some function `h` with values in `[0, 1]` has `∑ m h = a ∑ m` and `∑ m v h = a ∑ m v`, is 1
where `v` is outside an interval and 0 where `v` is inside. It maximizes `∑ m v² h` under the two
conditions: if `h < 1` at two points and `h > 0` at a point between them, moving mass from the
middle point to the outer ones keeps the conditions and increases the sum. -/
private theorem exists_two_sided {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i) (v : ι → ℝ)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    ∃ h : ι → ℝ, (∀ i, h i ∈ Set.Icc 0 1) ∧ ∑ i, m i * h i = a * ∑ i, m i ∧
      ∑ i, m i * (v i * h i) = a * ∑ i, m i * v i ∧
      ∃ c₁ c₂, ∀ i, (v i < c₁ ∨ c₂ < v i → h i = 1) ∧ (c₁ < v i ∧ v i < c₂ → h i = 0) := by
  classical
  let K : Set (ι → ℝ) := Set.univ.pi (fun _ ↦ Set.Icc 0 1) ∩
    ({h | ∑ i, m i * h i = a * ∑ i, m i} ∩ {h | ∑ i, m i * (v i * h i) = a * ∑ i, m i * v i})
  have hK : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have hne : K.Nonempty := by
    refine ⟨fun _ ↦ a, fun _ _ ↦ ⟨ha.1.le, ha.2.le⟩, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, sum_mul, mul_comm a]
    · simp only [Set.mem_ofPred_eq, mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
  obtain ⟨h, ⟨h01, hsize, hcov⟩, hmax⟩ := hK.exists_isMaxOn hne
    (f := fun h ↦ ∑ i, m i * (v i ^ 2 * h i)) (by fun_prop)
  replace h01 : ∀ i, h i ∈ Set.Icc 0 1 := fun i ↦ h01 i trivial
  replace hsize : ∑ i, m i * h i = a * ∑ i, m i := hsize
  replace hcov : ∑ i, m i * (v i * h i) = a * ∑ i, m i * v i := hcov
  have key : ∀ i j k, v i < v j → v j < v k → h i < 1 → h k < 1 → h j = 0 := by
    intro i j k hij hjk hi hk
    by_contra hj
    have hj : 0 < h j := (h01 j).1.lt_of_ne' hj
    have hij' : i ≠ j := fun e ↦ hij.ne (e ▸ rfl)
    have hjk' : j ≠ k := fun e ↦ hjk.ne (e ▸ rfl)
    have hik' : i ≠ k := fun e ↦ (hij.trans hjk).ne (e ▸ rfl)
    have d1 : 0 < (v k - v j) / m i := div_pos (by linarith) (hm i)
    have d2 : 0 < (v k - v i) / m j := div_pos (by linarith) (hm j)
    have d3 : 0 < (v j - v i) / m k := div_pos (by linarith) (hm k)
    obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε, 0 < ε ∧ ε * ((v k - v j) / m i) ≤ 1 - h i ∧
        ε * ((v k - v i) / m j) ≤ h j ∧ ε * ((v j - v i) / m k) ≤ 1 - h k := by
      refine ⟨min ((1 - h i) / ((v k - v j) / m i)) (min (h j / ((v k - v i) / m j))
        ((1 - h k) / ((v j - v i) / m k))), ?_, ?_, ?_, ?_⟩
      · exact lt_min (div_pos (by linarith) d1) (lt_min (div_pos hj d2) (div_pos (by linarith) d3))
      · exact (le_div_iff₀ d1).1 (min_le_left _ _)
      · exact (le_div_iff₀ d2).1 ((min_le_right _ _).trans (min_le_left _ _))
      · exact (le_div_iff₀ d3).1 ((min_le_right _ _).trans (min_le_right _ _))
    let h' : ι → ℝ := fun l ↦ h l + ((if l = i then ε * ((v k - v j) / m i) else 0) -
      (if l = j then ε * ((v k - v i) / m j) else 0) +
      if l = k then ε * ((v j - v i) / m k) else 0)
    have hsum : ∀ f : ι → ℝ, ∑ l, m l * (f l * h' l) = ∑ l, m l * (f l * h l) +
        ε * (f i * (v k - v j) - f j * (v k - v i) + f k * (v j - v i)) := by
      intro f
      simp only [h', mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
      have := (hm i).ne'
      have := (hm j).ne'
      have := (hm k).ne'
      field_simp
    have hh' : h' ∈ K := by
      refine ⟨fun l _ ↦ ?_, ?_, ?_⟩
      · have := h01 l
        simp only [h']
        rcases eq_or_ne l i with rfl | hli
        · simp only [hij', hik', ite_true, ite_false]
          constructor <;> nlinarith [this.1, this.2, mul_pos hε d1]
        rcases eq_or_ne l j with rfl | hlj
        · simp only [hij'.symm, hjk', ite_true, ite_false]
          constructor <;> nlinarith [this.1, this.2, mul_pos hε d2]
        rcases eq_or_ne l k with rfl | hlk
        · simp only [hik'.symm, hjk'.symm, ite_true, ite_false]
          constructor <;> nlinarith [this.1, this.2, mul_pos hε d3]
        · simpa [hli, hlj, hlk] using this
      · have := hsum fun _ ↦ 1
        simp only [one_mul] at this
        simp only [Set.mem_ofPred_eq, this, hsize]
        ring
      · simp only [Set.mem_ofPred_eq, hsum, hcov]
        ring
    have hle := hmax hh'
    simp only [Set.mem_ofPred_eq, hsum fun l ↦ v l ^ 2] at hle
    have : 0 < ε * ((v j - v i) * (v k - v i) * (v k - v j)) :=
      mul_pos hε (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
    nlinarith
  refine ⟨h, h01, hsize, hcov, ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, 0, fun i ↦ (hι.false i).elim⟩
  have hA : (univ.filter fun i ↦ h i < 1).Nonempty := by
    by_contra hA
    have h1 : ∀ i, h i = 1 := fun i ↦ le_antisymm (h01 i).2
      (not_lt.1 fun hi ↦ hA ⟨i, by simpa using hi⟩)
    simp only [h1, mul_one] at hsize
    nlinarith [sum_pos (fun i _ ↦ hm i) (univ_nonempty (α := ι)), ha.2]
  obtain ⟨i, hi, hi'⟩ := exists_min_image _ v hA
  obtain ⟨k, hk, hk'⟩ := exists_max_image _ v hA
  simp only [mem_filter_univ] at hi hi' hk hk'
  refine ⟨v i, v k, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ key i j k hj.1 hj.2 hi hk⟩⟩
  by_contra hj1
  have hj1 := (h01 j).2.lt_of_ne hj1
  exact hj.elim (fun hj ↦ hj.not_ge (hi' j hj1)) fun hj ↦ hj.not_ge (hk' j hj1)

/-- **Lehmann (1959), Chapter 4, Theorem 3, the existence** (`lehmann1959:theorem:4:3:exists`):
there is a conditional two-sided test of every level. -/
theorem exists_isConditional {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (U : X → ℝ) (T : X → κ → ℝ) (θ₀ : ℝ)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 1) : ∃ φ, IsConditional μ U T θ₀ a φ := by
  classical
  let w : X → ℝ := fun x ↦ μ x * Real.exp (θ₀ * U x)
  have hw : ∀ x, 0 < w x := fun x ↦ mul_pos (hμ x) (Real.exp_pos _)
  let V : (κ → ℝ) → Finset ℝ := fun t ↦ ({x | T x = t} : Finset X).image U
  let m : ∀ t, V t → ℝ := fun t v ↦ ∑ x with T x = t ∧ U x = v, w x
  have hm : ∀ t v, 0 < m t v := by
    rintro t ⟨v, hv⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    exact sum_pos (fun x _ ↦ hw x) ⟨x, by simpa using hx⟩
  choose h h01 hsize hcov C₁ C₂ hC using fun t ↦
    exists_two_sided (hm t) (fun v : V t ↦ (v : ℝ)) ha
  let H : (κ → ℝ) → ℝ → ℝ := fun t u ↦ if hu : u ∈ V t then h t ⟨u, hu⟩ else 0
  have hH : ∀ t (v : V t), H t v = h t v := fun t v ↦ by simp [H]
  have hsum : ∀ t (f : ℝ → ℝ), (∑ x, if T x = t then w x * f (U x) else 0) =
      ∑ v : V t, m t v * f v := by
    intro t f
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (t := V t) fun x hx ↦ mem_image_of_mem U hx,
      ← sum_coe_sort]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [m, sum_mul, filter_filter]
    exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2.2]
  have hV : ∀ x, U x ∈ V (T x) := fun x ↦ mem_image_of_mem U (by simp)
  refine ⟨fun x ↦ H (T x) (U x), fun x ↦ ?_, ⟨C₁, C₂, fun t ↦ H t (C₁ t), fun t ↦ H t (C₂ t),
    fun x ↦ ⟨?_, ?_, fun h ↦ by rw [h], fun h ↦ by rw [h]⟩⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact hH _ ⟨_, hV x⟩ ▸ h01 _ _
  · exact hH _ ⟨_, hV x⟩ ▸ (hC (T x) ⟨_, hV x⟩).1
  · exact hH _ ⟨_, hV x⟩ ▸ (hC (T x) ⟨_, hV x⟩).2
  · have h1 := hsum t (H t)
    have h2 := hsum t fun _ ↦ 1
    simp only [hH, mul_one, hsize] at h1 h2
    rw [h2, ← h1]
    exact sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [w, hx]
  · have h1 := hsum t fun u ↦ u * H t u
    have h2 := hsum t fun u ↦ u
    simp only [hH, hcov] at h1 h2
    rw [h2, ← h1]
    exact sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [w, hx]

/-! ### The optimality -/

/-- The convex function `u ↦ exp (b u)` is above some affine function outside `[c₁, c₂]`, below it
inside, and equal to it at the two ends: the secant if `c₁ < c₂`, and the tangent if `c₁ = c₂`. -/
private theorem exists_affine (b : ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    ∃ p q : ℝ, (∀ u, u < c₁ ∨ c₂ < u → p + q * u ≤ Real.exp (b * u)) ∧
      (∀ u, c₁ < u ∧ u < c₂ → Real.exp (b * u) ≤ p + q * u) ∧
      Real.exp (b * c₁) = p + q * c₁ ∧ Real.exp (b * c₂) = p + q * c₂ := by
  rcases hc.eq_or_lt with rfl | hc
  · refine ⟨Real.exp (b * c₁) * (1 - b * c₁), Real.exp (b * c₁) * b, fun u _ ↦ ?_,
      fun u hu ↦ (hu.1.trans hu.2).false.elim, by ring, by ring⟩
    have h : Real.exp (b * u) = Real.exp (b * c₁) * Real.exp (b * u - b * c₁) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h]
    nlinarith [Real.add_one_le_exp (b * u - b * c₁), Real.exp_pos (b * c₁)]
  · have hconv : ConvexOn ℝ Set.univ fun u ↦ Real.exp (b * u) :=
      convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ b)
    have hslope : ∀ x y z : ℝ, x < y → y < z →
        (Real.exp (b * y) - Real.exp (b * x)) * (z - y) ≤
          (Real.exp (b * z) - Real.exp (b * y)) * (y - x) := fun x y z hxy hyz ↦
      (div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)).1
        (hconv.slope_mono_adjacent trivial trivial hxy hyz)
    have hd : 0 < c₂ - c₁ := sub_pos.2 hc
    obtain ⟨q, hq⟩ : ∃ q, q * (c₂ - c₁) = Real.exp (b * c₂) - Real.exp (b * c₁) :=
      ⟨_, div_mul_cancel₀ _ hd.ne'⟩
    refine ⟨Real.exp (b * c₁) - q * c₁, q, fun u hu ↦ ?_, fun u hu ↦ ?_, by ring, by linarith⟩
    · refine le_of_mul_le_mul_right ?_ hd
      rcases hu with hu | hu
      · have := hslope u c₁ c₂ hu hc
        rw [← hq] at this
        linear_combination this
      · have := hslope c₁ c₂ u hc hu
        rw [← hq] at this
        linear_combination this + (c₂ - c₁) * hq
    · refine le_of_mul_le_mul_right ?_ hd
      linear_combination hslope c₁ u c₂ hu.1 hu.2 - (u - c₁) * hq

/-- The sum over the sample space of a function of `x` times a function of `T x`, fiber by fiber. -/
private theorem sum_mul_comp_eq (T : X → κ → ℝ) (f : X → ℝ) (F : (κ → ℝ) → ℝ) :
    ∑ x, f x * F (T x) = ∑ t ∈ univ.image T, (∑ x, if T x = t then f x else 0) * F t := by
  rw [← sum_fiberwise_of_maps_to (t := univ.image T) fun x _ ↦ mem_image_of_mem T (mem_univ x)]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← sum_filter, sum_mul]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]

/-- The completeness of `T`: if `∑ x, f x exp (∑ j, ξ_j T_j x) = 0` for every `ξ`, the sum of `f`
over each fiber of `T` is 0, since distinct exponential functions of `ξ` are linearly
independent. -/
private theorem sum_fiber_eq_zero {T : X → κ → ℝ} {f : X → ℝ}
    (h : ∀ ξ : κ → ℝ, ∑ x, f x * Real.exp (∑ j, ξ j * T x j) = 0) (t : κ → ℝ) :
    (∑ x, if T x = t then f x else 0) = 0 := by
  classical
  let χ : (κ → ℝ) → Multiplicative (κ → ℝ) →* ℝ := fun t ↦
    { toFun := fun ξ ↦ Real.exp (∑ j, ξ.toAdd j * t j)
      map_one' := by simp
      map_mul' := fun ξ η ↦ by simp [add_mul, sum_add_distrib, Real.exp_add] }
  have hχ : Function.Injective χ := fun s t hst ↦ by
    funext j
    simpa [χ, Pi.single_apply] using
      DFunLike.congr_fun hst (Multiplicative.ofAdd (Pi.single j (1 : ℝ)))
  by_cases ht : t ∈ univ.image T
  · refine linearIndependent_iff'.1 ((linearIndependent_monoidHom _ ℝ).comp χ hχ) (univ.image T)
      (fun t ↦ ∑ x, if T x = t then f x else 0) ?_ t ht
    funext ξ
    simpa [χ, Finset.sum_apply] using (sum_mul_comp_eq T f fun t ↦
      Real.exp (∑ j, ξ.toAdd j * t j)).symm.trans (h ξ.toAdd)
  · refine sum_eq_zero fun x _ ↦ ite_eq_right fun hx ↦ ht ?_
    exact hx ▸ mem_image_of_mem T (mem_univ x)

/-- Two tests compared by their powers: the normalizing constant cancels. -/
private theorem sum_density_le_iff [Nonempty X] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (U : X → ℝ)
    (T : X → κ → ℝ) (ϑ : ℝ × (κ → ℝ)) (ψ φ : X → ℝ) :
    ∑ x, density μ U T ϑ x * ψ x ≤ ∑ x, density μ U T ϑ x * φ x ↔
      0 ≤ ∑ x, μ x * Real.exp (ϑ.1 * U x + ∑ j, ϑ.2 j * T x j) * (φ x - ψ x) := by
  have hN : 0 < ∑ y, μ y * Real.exp (ϑ.1 * U y + ∑ j, ϑ.2 j * T y j) :=
    sum_pos (fun y _ ↦ mul_pos (hμ y) (Real.exp_pos _)) univ_nonempty
  simp only [density, div_mul_eq_mul_div, ← sum_div]
  rw [div_le_div_iff_of_pos_right hN, ← sub_nonneg, ← sum_sub_distrib]
  simp only [mul_sub]

/-- The constant test `a` has power `a`. -/
private theorem sum_density_mul_const [Nonempty X] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (U : X → ℝ)
    (T : X → κ → ℝ) (ϑ : ℝ × (κ → ℝ)) (a : ℝ) : ∑ x, density μ U T ϑ x * a = a := by
  have hN : 0 < ∑ y, μ y * Real.exp (ϑ.1 * U y + ∑ j, ϑ.2 j * T y j) :=
    sum_pos (fun y _ ↦ mul_pos (hμ y) (Real.exp_pos _)) univ_nonempty
  simp only [← sum_mul, density, ← sum_div, div_self hN.ne', one_mul]

/-- An unbiased test has conditional size `a` at `θ₀`, and `E[U ψ | T = t] = a E[U | T = t]`: its
power is continuous in `θ`, so it is `a` at `θ₀`, where it has a minimum, and its derivative
vanishes there. Both conditions hold for all `ξ`, so they hold on each fiber of `T`. -/
private theorem IsUnbiased.fiber [Nonempty X] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {U : X → ℝ}
    {T : X → κ → ℝ} {θ₀ a : ℝ} {ψ : X → ℝ} (hψ : IsUnbiased μ U T θ₀ a ψ) (t : κ → ℝ) :
    (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (ψ x - a) else 0) = 0 ∧
      (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (U x * (ψ x - a)) else 0) = 0 := by
  let G : (κ → ℝ) → ℝ → ℝ := fun ξ θ ↦
    ∑ x, μ x * Real.exp (θ * U x + ∑ j, ξ j * T x j) * (ψ x - a)
  have hG : ∀ ξ, ∀ θ ≠ θ₀, 0 ≤ G ξ θ := fun ξ θ hθ ↦
    (sum_density_le_iff hμ U T (θ, ξ) (fun _ ↦ a) ψ).1
      ((sum_density_mul_const hμ U T (θ, ξ) a).trans_le (hψ.power θ hθ ξ))
  have hG₀ : ∀ ξ, G ξ θ₀ = 0 := by
    intro ξ
    have hcont : Continuous (G ξ) := by fun_prop
    refine le_antisymm ?_ (ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := {θ₀}ᶜ) fun θ hθ ↦ hG ξ θ hθ))
    have := (sum_density_le_iff hμ U T (θ₀, ξ) ψ fun _ ↦ a).1
      ((hψ.level ξ).trans_eq (sum_density_mul_const hμ U T (θ₀, ξ) a).symm)
    rw [← neg_nonneg, ← sum_neg_distrib]
    exact this.trans_eq (sum_congr rfl fun x _ ↦ by ring)
  have hG₁ : ∀ ξ : κ → ℝ,
      ∑ x, μ x * (Real.exp (θ₀ * U x + ∑ j, ξ j * T x j) * U x) * (ψ x - a) = 0 := by
    intro ξ
    refine IsLocalMin.hasDerivAt_eq_zero (f := G ξ) (a := θ₀) (.of_forall fun θ ↦ ?_) ?_
    · rcases eq_or_ne θ θ₀ with rfl | hθ
      · exact le_rfl
      · exact (hG₀ ξ).trans_le (hG ξ θ hθ)
    · refine HasDerivAt.fun_sum fun x _ ↦ ((HasDerivAt.exp ?_).const_mul _).mul_const _
      simpa using ((hasDerivAt_id θ₀).mul_const (U x)).add_const (∑ j, ξ j * T x j)
  constructor
  · refine sum_fiber_eq_zero (fun ξ ↦ (sum_congr rfl fun x _ ↦ ?_).trans (hG₀ ξ)) t
    rw [Real.exp_add]
    ring
  · refine sum_fiber_eq_zero (fun ξ ↦ (sum_congr rfl fun x _ ↦ ?_).trans (hG₁ ξ)) t
    rw [Real.exp_add]
    ring

/-- The optimality on one fiber of `T`: among the tests with the conditional size and the
conditional covariance of `φ`, the conditional test `φ` has the greatest conditional power at
every `θ₀ + b`. -/
private theorem IsConditional.fiber_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {U : X → ℝ}
    {T : X → κ → ℝ} {θ₀ a : ℝ} (ha : a < 1) {φ : X → ℝ} (hφ : IsConditional μ U T θ₀ a φ)
    {ψ : X → ℝ} (h01 : ∀ x, ψ x ∈ Set.Icc 0 1) {t : κ → ℝ}
    (hsize : (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (ψ x - a) else 0) = 0)
    (hcov : (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (U x * (ψ x - a)) else 0) = 0)
    (b : ℝ) :
    0 ≤ ∑ x, if T x = t then
      μ x * Real.exp (θ₀ * U x) * Real.exp (b * U x) * (φ x - ψ x) else 0 := by
  obtain ⟨C₁, C₂, γ₁, γ₂, hC⟩ := hφ.exists_bounds
  have hs := hφ.size t
  have hc := hφ.covariance t
  simp only [← sum_filter] at hs hc hsize hcov ⊢
  have hw : ∀ x, 0 < μ x * Real.exp (θ₀ * U x) := fun x ↦ mul_pos (hμ x) (Real.exp_pos _)
  rcases (univ.filter fun x ↦ T x = t).eq_empty_or_nonempty with he | hne
  · simp [he]
  have hle : C₁ t ≤ C₂ t := by
    by_contra! hlt
    have h1 : ∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * φ x =
        ∑ x with T x = t, μ x * Real.exp (θ₀ * U x) := sum_congr rfl fun x hx ↦ by
      have hx : T x = t := by simpa using hx
      have := (hC x).1 (hx ▸ (lt_or_ge (U x) (C₁ t)).imp_right hlt.trans_le)
      rw [this, mul_one]
    nlinarith [sum_pos (fun x _ ↦ hw x) hne]
  obtain ⟨p, q, hout, hin, h₁, h₂⟩ := exists_affine b hle
  have hzero : ∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * (p + q * U x) * (φ x - ψ x) = 0 := by
    have h : ∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * (p + q * U x) * (φ x - ψ x) =
        p * (∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * φ x -
            a * ∑ x with T x = t, μ x * Real.exp (θ₀ * U x)) +
          q * (∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * (U x * φ x) -
            a * ∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * U x) -
          p * (∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * (ψ x - a)) -
          q * ∑ x with T x = t, μ x * Real.exp (θ₀ * U x) * (U x * (ψ x - a)) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [h, hs, hc, hsize, hcov]
    ring
  rw [← hzero, ← sub_nonneg, ← sum_sub_distrib]
  refine sum_nonneg fun x hx ↦ ?_
  have hx : T x = t := by simpa using hx
  have hx01 := h01 x
  obtain ⟨hC1, hC0, -, -⟩ := hx ▸ hC x
  have key : 0 ≤ (Real.exp (b * U x) - (p + q * U x)) * (φ x - ψ x) := by
    rcases lt_trichotomy (U x) (C₁ t) with hu | hu | hu
    · rw [hC1 (.inl hu)]
      exact mul_nonneg (sub_nonneg.2 (hout _ (.inl hu))) (sub_nonneg.2 hx01.2)
    · rw [hu, h₁, sub_self, zero_mul]
    rcases lt_trichotomy (U x) (C₂ t) with hu' | hu' | hu'
    · rw [hC0 ⟨hu, hu'⟩]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hin _ ⟨hu, hu'⟩))
        (sub_nonpos.2 hx01.1)
    · rw [hu', h₂, sub_self, zero_mul]
    · rw [hC1 (.inr hu')]
      exact mul_nonneg (sub_nonneg.2 (hout _ (.inr hu'))) (sub_nonneg.2 hx01.2)
  calc (0 : ℝ) ≤ μ x * Real.exp (θ₀ * U x) *
        ((Real.exp (b * U x) - (p + q * U x)) * (φ x - ψ x)) := mul_nonneg (hw x).le key
    _ = _ := by ring

/-- The optimality on the whole sample space: the conditional test `φ` is at least as powerful as
every test with its conditional size and its conditional covariance. -/
private theorem IsConditional.sum_density_le [Nonempty X] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {U : X → ℝ} {T : X → κ → ℝ} {θ₀ a : ℝ} (ha : a < 1) {φ : X → ℝ}
    (hφ : IsConditional μ U T θ₀ a φ)
    {ψ : X → ℝ} (h01 : ∀ x, ψ x ∈ Set.Icc 0 1)
    (hψ : ∀ t, (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (ψ x - a) else 0) = 0 ∧
      (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (U x * (ψ x - a)) else 0) = 0)
    (ϑ : ℝ × (κ → ℝ)) :
    ∑ x, density μ U T ϑ x * ψ x ≤ ∑ x, density μ U T ϑ x * φ x := by
  rw [sum_density_le_iff hμ]
  have h := sum_mul_comp_eq T (fun x ↦ μ x * Real.exp (θ₀ * U x) *
    Real.exp ((ϑ.1 - θ₀) * U x) * (φ x - ψ x)) fun t ↦ Real.exp (∑ j, ϑ.2 j * t j)
  have h' : ∑ x, μ x * Real.exp (ϑ.1 * U x + ∑ j, ϑ.2 j * T x j) * (φ x - ψ x) =
      ∑ x, μ x * Real.exp (θ₀ * U x) * Real.exp ((ϑ.1 - θ₀) * U x) * (φ x - ψ x) *
        Real.exp (∑ j, ϑ.2 j * T x j) := sum_congr rfl fun x _ ↦ by
    have : ϑ.1 * U x = θ₀ * U x + (ϑ.1 - θ₀) * U x := by ring
    rw [Real.exp_add, this, Real.exp_add]
    ring
  rw [h', h]
  exact sum_nonneg fun t _ ↦ mul_nonneg
    (hφ.fiber_nonneg hμ ha h01 (hψ t).1 (hψ t).2 _) (Real.exp_pos _).le

/-- **Lehmann (1959), Chapter 4, Theorem 3** (`lehmann1959:theorem:4:3`): the conditional two-sided
test is uniformly most powerful unbiased for `θ = θ₀` against `θ ≠ θ₀`. -/
theorem theorem3 [Nonempty X] {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) {U : X → ℝ} {T : X → κ → ℝ} {θ₀ a : ℝ}
    (ha : a ∈ Set.Ioo 0 1) {φ : X → ℝ} (hφ : IsConditional μ U T θ₀ a φ) :
    IsUnbiased μ U T θ₀ a φ ∧ ∀ ψ, IsUnbiased μ U T θ₀ a ψ → ∀ θ ≠ θ₀, ∀ ξ,
      ∑ x, density μ U T (θ, ξ) x * ψ x ≤ ∑ x, density μ U T (θ, ξ) x * φ x := by
  have hle := fun ϑ ↦ hφ.sum_density_le hμ ha.2 (ψ := fun _ ↦ a) (fun _ ↦ ⟨ha.1.le, ha.2.le⟩)
    (by simp) ϑ
  simp only [sum_density_mul_const hμ] at hle
  refine ⟨⟨hφ.mem_Icc, fun ξ ↦ ?_, fun θ _ ξ ↦ hle (θ, ξ)⟩, fun ψ hψ θ _ ξ ↦
    hφ.sum_density_le hμ ha.2 hψ.mem_Icc (hψ.fiber hμ) (θ, ξ)⟩
  refine (sum_density_mul_const hμ U T (θ₀, ξ) a).le.trans' ?_
  rw [sum_density_le_iff hμ]
  have h := sum_mul_comp_eq T (fun x ↦ μ x * Real.exp (θ₀ * U x) * (a - φ x))
    fun t ↦ Real.exp (∑ j, ξ j * t j)
  have h0 : ∀ t, (∑ x, if T x = t then μ x * Real.exp (θ₀ * U x) * (a - φ x) else 0) = 0 := by
    intro t
    have hs := hφ.size t
    simp only [← sum_filter, mul_sum] at hs ⊢
    rw [← sub_eq_zero.2 hs.symm, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  simp only [h0, zero_mul, sum_const_zero] at h
  refine h.ge.trans_eq (sum_congr rfl fun x _ ↦ ?_)
  rw [Real.exp_add]
  ring

end External.Lehmann1959
