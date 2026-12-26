module

public import Holland1981.Dyads
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Fin.Tuple.Sort

/-! # The probabilities of the ties and the artifactual correlation

The probabilities `P(X_ij = 1)` in the `p₁` distribution, and what makes two independent digraphs
with the same attractiveness parameters look correlated (p. 48): in both, the expected number of ties
between two nodes increases with the attractiveness of each, and the tie to the more attractive one
is the more probable. For sums over the pairs of nodes this gives an inequality of the type of
Chebyshev's sum inequality, which follows from the FKG inequality. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology

variable {g : ℕ}

/-! ### Sums over pairs of nodes -/

/-- There are `g (g - 1)` ordered pairs of distinct nodes. -/
theorem sum_ne_one_eq (g : ℕ) : ∑ i : Fin g, ∑ j with j ≠ i, (1 : ℝ) = g * (g - 1) := by
  rcases g with _ | g
  · simp
  · simp [filter_ne']

/-- A permutation of the nodes does not change a sum over the ordered pairs of distinct nodes. -/
theorem sum_ne_comp_perm (σ : Equiv.Perm (Fin g)) (f : Fin g → Fin g → ℝ) :
    ∑ i, ∑ j with j ≠ i, f (σ i) (σ j) = ∑ i, ∑ j with j ≠ i, f i j := by
  simp only [sum_filter]
  rw [← Equiv.sum_comp σ fun i ↦ ∑ j, if j ≠ i then f i j else 0]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ fun j ↦ if j ≠ σ i then f (σ i) j else 0]
  simp

/-- **The FKG inequality for the pairs of nodes `i < j`**: two functions that increase in both
arguments are positively correlated. The pairs `i < j` are closed under the componentwise minimum
and maximum. -/
theorem sum_lt_mul_sum_lt_le {f f' : Fin g × Fin g → ℝ} (hf : 0 ≤ f) (hf' : 0 ≤ f')
    (hm : Monotone f) (hm' : Monotone f') :
    (∑ i, ∑ j with i < j, f (i, j)) * ∑ i, ∑ j with i < j, f' (i, j) ≤
      (∑ i : Fin g, ∑ j with i < j, (1 : ℝ)) * ∑ i, ∑ j with i < j, f (i, j) * f' (i, j) := by
  have h := fkg (μ := fun e : Fin g × Fin g ↦ if e.1 < e.2 then (1 : ℝ) else 0) (f := f) (g := f')
    (fun e ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> simp) hf hf' hm hm' fun a b ↦ by
      by_cases ha : a.1 < a.2
      · by_cases hb : b.1 < b.2
        · have h1 : (a ⊓ b).1 < (a ⊓ b).2 := min_lt_min ha hb
          have h2 : (a ⊔ b).1 < (a ⊔ b).2 := max_lt_max ha hb
          simp only [h1, h2, ha, hb, ite_true, le_refl]
        · simp only [hb, ite_false, mul_zero]
          positivity
      · simp only [ha, ite_false, zero_mul]
        positivity
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_prod_type] at h
  simpa only [sum_filter] using h

/-- Two functions `F` and `F'` of the attractiveness parameters of two nodes, for which
`F(a, b) + F(b, a)` increases with `a` and `F(a, b) > F(b, a)` when `a < b`, are positively
correlated over the ordered pairs of distinct nodes, unless the parameters are all equal. -/
theorem sum_ne_mul_sum_ne_lt {β : Fin g → ℝ} (hβ : ∃ i j, β i ≠ β j) {F F' : ℝ → ℝ → ℝ}
    (h0 : ∀ a b, 0 ≤ F a b) (h0' : ∀ a b, 0 ≤ F' a b)
    (hm : ∀ b, Monotone fun a ↦ F a b + F b a) (hm' : ∀ b, Monotone fun a ↦ F' a b + F' b a)
    (hs : ∀ a b, a < b → F b a < F a b) (hs' : ∀ a b, a < b → F' b a < F' a b) :
    (∑ i, ∑ j with j ≠ i, F (β i) (β j)) * ∑ i, ∑ j with j ≠ i, F' (β i) (β j) <
      g * (g - 1) * ∑ i, ∑ j with j ≠ i, F (β i) (β j) * F' (β i) (β j) := by
  wlog hmono : Monotone β generalizing β
  · have h := this (β := β ∘ Tuple.sort β) ?_ (Tuple.monotone_sort β)
    · simp only [Function.comp_apply] at h
      rwa [sum_ne_comp_perm (Tuple.sort β) fun i j ↦ F (β i) (β j),
        sum_ne_comp_perm (Tuple.sort β) fun i j ↦ F' (β i) (β j),
        sum_ne_comp_perm (Tuple.sort β) fun i j ↦ F (β i) (β j) * F' (β i) (β j)] at h
    · obtain ⟨i, j, hij⟩ := hβ
      exact ⟨(Tuple.sort β).symm i, (Tuple.sort β).symm j, by simpa using hij⟩
  -- the sums `S` and the differences `D` of the two values for a pair of nodes
  let S : Fin g × Fin g → ℝ := fun e ↦ F (β e.1) (β e.2) + F (β e.2) (β e.1)
  let S' : Fin g × Fin g → ℝ := fun e ↦ F' (β e.1) (β e.2) + F' (β e.2) (β e.1)
  let D : Fin g → Fin g → ℝ := fun i j ↦ (F (β i) (β j) - F (β j) (β i)) *
    (F' (β i) (β j) - F' (β j) (β i))
  have hS : Monotone S := fun e e' h ↦ (hm _ (hmono h.1)).trans <| by
    simpa only [S, add_comm] using hm (β e'.1) (hmono h.2)
  have hS' : Monotone S' := fun e e' h ↦ (hm' _ (hmono h.1)).trans <| by
    simpa only [S', add_comm] using hm' (β e'.1) (hmono h.2)
  have hfkg := sum_lt_mul_sum_lt_le (fun e ↦ add_nonneg (h0 _ _) (h0 _ _))
    (fun e ↦ add_nonneg (h0' _ _) (h0' _ _)) hS hS'
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j ↦ by
    rcases lt_trichotomy (β i) (β j) with h | h | h
    · exact mul_nonneg (sub_nonneg.2 (hs _ _ h).le) (sub_nonneg.2 (hs' _ _ h).le)
    · simp [D, h]
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hs _ _ h).le)
        (sub_nonpos.2 (hs' _ _ h).le)
  obtain ⟨k, l, hkl, hβkl⟩ : ∃ k l, k < l ∧ β k < β l := by
    obtain ⟨i, j, hij⟩ := hβ
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨i, j, h, lt_of_le_of_ne (hmono h.le) hij⟩
    · exact absurd rfl hij
    · exact ⟨j, i, h, lt_of_le_of_ne (hmono h.le) hij.symm⟩
  have hD : 0 < ∑ i, ∑ j with i < j, D i j :=
    sum_pos' (fun i _ ↦ sum_nonneg fun j _ ↦ hD0 i j) ⟨k, mem_univ k,
      sum_pos' (fun j _ ↦ hD0 k j) ⟨l, by simpa using hkl,
        mul_pos (sub_pos.2 (hs _ _ hβkl)) (sub_pos.2 (hs' _ _ hβkl))⟩⟩
  have hC : 0 < ∑ i : Fin g, ∑ j with i < j, (1 : ℝ) :=
    sum_pos' (fun i _ ↦ sum_nonneg fun j _ ↦ zero_le_one) ⟨k, mem_univ k,
      sum_pos' (fun j _ ↦ zero_le_one) ⟨l, by simpa using hkl, one_pos⟩⟩
  have hN : (g * (g - 1) : ℝ) = 2 * ∑ i : Fin g, ∑ j with i < j, (1 : ℝ) := by
    rw [← sum_ne_one_eq, sum_ne_eq_sum_lt]
    simp only [mul_sum]
    norm_num
  have h2 : 2 * ∑ i, ∑ j with j ≠ i, F (β i) (β j) * F' (β i) (β j) =
      ∑ i, ∑ j with i < j, S (i, j) * S' (i, j) + ∑ i, ∑ j with i < j, D i j := by
    rw [sum_ne_eq_sum_lt]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_lt_congr fun i j _ ↦ ?_
    simp only [S, S', D]
    ring
  calc _ = (∑ i, ∑ j with i < j, S (i, j)) * ∑ i, ∑ j with i < j, S' (i, j) := by
        rw [sum_ne_eq_sum_lt, sum_ne_eq_sum_lt]
    _ ≤ (∑ i : Fin g, ∑ j with i < j, (1 : ℝ)) * ∑ i, ∑ j with i < j, S (i, j) * S' (i, j) := hfkg
    _ < (∑ i : Fin g, ∑ j with i < j, (1 : ℝ)) *
        (∑ i, ∑ j with i < j, S (i, j) * S' (i, j) + ∑ i, ∑ j with i < j, D i j) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hD) hC
    _ = _ := by rw [← h2, hN]; ring

/-! ### The probabilities of the ties -/

/-- `P(X_ij = 1)` in the `p₁` distribution, for `i ≠ j`, as a function of the reciprocity factor
`r = e^ρ` and of the factors `u = e^(θ + α_i + β_j)` and `v = e^(θ + α_j + β_i)` of the ties from
`i` to `j` and from `j` to `i`. -/
noncomputable def tieProb (r u v : ℝ) : ℝ := (u + r * u * v) / (1 + u + v + r * u * v)

/-- `P(X_ij = 1) = m_ij + a_ij`, in terms of the factors of the ties. -/
theorem tables_m_add_a (π : Params g) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j + (tables π).a i j =
      tieProb (Real.exp π.ρ) (Real.exp (π.θ + π.α i + π.β j)) (Real.exp (π.θ + π.α j + π.β i)) := by
  have h : π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j =
    π.ρ + (π.θ + π.α i + π.β j) + (π.θ + π.α j + π.β i) := by ring
  simp only [tables, ite_eq_right hij, ← add_div, kappa, tieProb, h, Real.exp_add π.ρ,
    Real.exp_add (π.ρ + _)]
  rw [add_comm]

/-- The probability of a tie is not negative. -/
theorem tieProb_nonneg {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) : 0 ≤ tieProb r u v := by
  unfold tieProb
  positivity

/-- Of the two ties between two nodes, the one with the larger factor is more probable. -/
theorem tieProb_lt_tieProb {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) (huv : u < v) :
    tieProb r u v < tieProb r v u := by
  have h : 1 + v + u + r * v * u = 1 + u + v + r * u * v := by ring
  rw [tieProb, tieProb, h]
  gcongr ?_ / _
  linarith

/-- The expected number of ties between two nodes increases with the factor of each tie: the
numerator of its derivative with respect to `u` is `1 + 2 r v + r v²`. -/
theorem tieProb_add_tieProb_le {r u u' v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (huu' : u ≤ u') : tieProb r u v + tieProb r v u ≤ tieProb r u' v + tieProb r v u' := by
  have hu' : 0 < u' := hu.trans_le huu'
  have h : ∀ w, tieProb r w v + tieProb r v w =
      (w + v + 2 * (r * w * v)) / (1 + w + v + r * w * v) := fun w ↦ by
    have h : 1 + v + w + r * v * w = 1 + w + v + r * w * v := by ring
    rw [tieProb, tieProb, h, ← add_div]
    ring
  rw [h, h, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  have h1 : (u' + v + 2 * (r * u' * v)) * (1 + u + v + r * u * v) -
      (u + v + 2 * (r * u * v)) * (1 + u' + v + r * u' * v) =
      (u' - u) * (1 + 2 * (r * v) + r * v ^ 2) := by ring
  rw [h1]
  exact mul_nonneg (sub_nonneg.2 huu') (by positivity)

/-- A tie with a small factor has a small probability. -/
theorem tieProb_le {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    tieProb r u v ≤ (1 + r) * u := by
  rw [tieProb, div_le_iff₀ (by positivity), ← sub_nonneg]
  have h : (1 + r) * u * (1 + u + v + r * u * v) - (u + r * u * v) =
    r * u + u * v + (1 + r) * u * (u + r * u * v) := by ring
  rw [h]
  positivity

/-- A tie with a large factor has a probability close to 1. -/
theorem le_tieProb {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    1 - (1 + r⁻¹) * u⁻¹ ≤ tieProb r u v := by
  rw [tieProb, le_div_iff₀ (by positivity), ← sub_nonneg]
  have h : u + r * u * v - (1 - (1 + r⁻¹) * u⁻¹) * (1 + u + v + r * u * v) =
    r⁻¹ + r * v + (1 + r⁻¹) * u⁻¹ * (1 + v) := by
    field_simp
    ring
  rw [h]
  positivity

/-- The probability of a tie is at most 1. -/
theorem tieProb_le_one {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) : tieProb r u v ≤ 1 := by
  rw [tieProb, div_le_one (by positivity)]
  linarith

/-- As the attractiveness `t b` of a node varies widely, the probability of a tie to it tends to 1
if `b > 0` and to 0 if `b < 0`, whatever the attractiveness of the other node. -/
theorem tendsto_tieProb (ρ c b : ℝ) (v : ℝ → ℝ) (hv : ∀ t, 0 < v t) (hb : b ≠ 0) :
    Tendsto (fun t : ℝ ↦ tieProb (Real.exp ρ) (Real.exp (c + t * b)) (v t)) atTop
      (𝓝 (if 0 < b then 1 else 0)) := by
  have hr := Real.exp_pos ρ
  split_ifs with h
  · have h1 : Tendsto (fun t : ℝ ↦ c + t * b) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const h)
    have h2 := ((tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp h1)).const_mul
      (1 + (Real.exp ρ)⁻¹)).const_sub 1
    rw [mul_zero, sub_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds
      (fun t ↦ le_tieProb hr (Real.exp_pos _) (hv t))
      fun t ↦ tieProb_le_one hr (Real.exp_pos _) (hv t)
  · have h1 : Tendsto (fun t : ℝ ↦ c + t * b) atTop atBot :=
      tendsto_atBot_add_const_left _ _
        (tendsto_id.atTop_mul_const_of_neg (lt_of_le_of_ne (not_lt.1 h) hb))
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (1 + Real.exp ρ)
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun t ↦ tieProb_nonneg hr (Real.exp_pos _) (hv t))
      fun t ↦ tieProb_le hr (Real.exp_pos _) (hv t)

end Holland1981
