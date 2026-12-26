module

public import Holland1981.P1
public import Mathlib.LinearAlgebra.Prod
import Holland1981.Basic.Probability.ExponentialFamily

/-! # Section 3: maximum likelihood estimation

The likelihood equations of the `p₁` distribution and of its submodels, Eqs. (27)–(30), (45) and
(46), and the estimates that are infinite. -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ}

/-- **Eq. (27)** (`holland1981:eq:27`), p. 39: the likelihood function, with
`c_ij = (1 + e^(θ + α_i + β_j) + e^(θ + α_j + β_i) + e^(ρ + 2 θ + α_i + α_j + β_i + β_j))⁻¹`. -/
theorem equation27 (π : Params g) (x : AdjMatrix g) :
    p1 π x = Real.exp (π.ρ * mutuals x + π.θ * edges x + ∑ i, π.α i * outDegree x i +
      ∑ j, π.β j * inDegree x j) * ∏ i, ∏ j with i < j, (1 + Real.exp (π.θ + π.α i + π.β j) +
        Real.exp (π.θ + π.α j + π.β i) +
          Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j))⁻¹ := by
  rw [p1, weight, (normalizer_eq π).2]
  simp only [kappa]

/-- **Eq. (28), the expected value** (`holland1981:eq:28:mean`), p. 39:
`E_π(M) = ∑_{i < j} m_ij`. -/
theorem expect_mutuals (π : Params g) :
    expect π (fun x ↦ (mutuals x : ℝ)) = ∑ i, ∑ j with i < j, (tables π).m i j := by
  have h : ∀ x : AdjMatrix g, (mutuals x : ℝ) =
      ∑ i, ∑ j with i < j, (entry x i j * entry x j i : ℝ) := fun x ↦ by
    simp only [mutuals, Nat.cast_sum, Nat.cast_mul]
  simp only [h, expect_sum, expect_entry_mul]

/-- **Eq. (29), the expected value** (`holland1981:eq:29:mean`), p. 39:
`E_π(X_{i+}) = ∑_j (m_ij + a_ij)`. -/
theorem expect_outDegree (π : Params g) (i : Fin g) :
    expect π (fun x ↦ (outDegree x i : ℝ)) = ∑ j, ((tables π).m i j + (tables π).a i j) := by
  simp only [outDegree, Nat.cast_sum, expect_sum, expect_entry]

/-- **Eq. (30), the expected value** (`holland1981:eq:30:mean`), p. 39:
`E_π(X_{+j}) = ∑_i (m_ij + a_ij)`. -/
theorem expect_inDegree (π : Params g) (j : Fin g) :
    expect π (fun x ↦ (inDegree x j : ℝ)) = ∑ i, ((tables π).m i j + (tables π).a i j) := by
  simp only [inDegree, Nat.cast_sum, expect_sum, expect_entry]

/-! ### The likelihood equations for a linear family of parameters -/

/-- The linear map that takes the parameters `(ρ, θ, {α_i}, {β_j})` to the exponent of Eq. (8). -/
private noncomputable def exponent (g : ℕ) :
    (ℝ × ℝ × (Fin g → ℝ) × (Fin g → ℝ)) →ₗ[ℝ] AdjMatrix g → ℝ where
  toFun v x := v.1 * mutuals x + v.2.1 * edges x + ∑ i, v.2.2.1 i * outDegree x i +
    ∑ j, v.2.2.2 j * inDegree x j
  map_add' v w := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  map_smul' c v := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
      mul_sum, mul_assoc]

/-- The exponent of Eq. (8), with the edges counted by their first nodes. -/
private theorem exponent_apply (ζ : Params g) (x : AdjMatrix g) :
    exponent g (ζ.ρ, ζ.θ, ζ.α, ζ.β) x = ζ.ρ * mutuals x +
      ∑ i, (ζ.θ + ζ.α i) * (outDegree x i : ℝ) + ∑ j, ζ.β j * (inDegree x j : ℝ) := by
  simp only [exponent, LinearMap.coe_mk, AddHom.coe_mk, add_mul, sum_add_distrib, ← mul_sum]
  rw [edges, Nat.cast_sum]
  simp only [outDegree]
  ring

/-- The `p₁` distribution is an exponential family. -/
private theorem p1_eq_prob (π : Params g) :
    p1 π = FiniteExpFamily.prob (exponent g) (π.ρ, π.θ, π.α, π.β) := by
  funext x
  rw [p1, normalizer, ← div_eq_mul_inv]
  rfl

/-- The out-degrees and the in-degrees have the same total. -/
private theorem sum_outDegree_eq_sum_inDegree (x : AdjMatrix g) :
    ∑ i, (outDegree x i : ℝ) = ∑ j, (inDegree x j : ℝ) := by
  simp only [outDegree, inDegree, Nat.cast_sum]
  exact sum_comm

/-- The differences of the out-degrees from their expected values and those of the in-degrees have
the same total. -/
theorem sum_outDegree_sub_expect (x : AdjMatrix g) (π : Params g) :
    ∑ i, ((outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) =
      ∑ j, ((inDegree x j : ℝ) - expect π fun y ↦ (inDegree y j : ℝ)) := by
  simp only [sum_sub_distrib, ← expect_sum, sum_outDegree_eq_sum_inDegree]

/-- The likelihood equations of a linear family of parameters `H`: `π` is a maximum likelihood
estimate if and only if, in each direction `ζ` of `H`, the combination of the sufficient statistics
with the coefficients `ζ` equals its expected value. -/
theorem isMLE_iff_of_submodule {H : Set (Params g)}
    (V : Submodule ℝ (ℝ × ℝ × (Fin g → ℝ) × (Fin g → ℝ)))
    (hV : ∀ π : Params g, (π.ρ, π.θ, π.α, π.β) ∈ V ↔ π ∈ H) (x : AdjMatrix g) (π : Params g) :
    IsMLE H x π ↔ π ∈ H ∧ ∀ ζ ∈ H,
      ζ.ρ * ((mutuals x : ℝ) - expect π fun y ↦ (mutuals y : ℝ)) +
        ∑ i, (ζ.θ + ζ.α i) * ((outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) +
        ∑ j, ζ.β j * ((inDegree x j : ℝ) - expect π fun y ↦ (inDegree y j : ℝ)) = 0 := by
  refine and_congr_right fun hπ ↦ ?_
  have key := FiniteExpFamily.forall_prob_le_iff (exponent g) V ((hV π).2 hπ) x
  have h1 : (∀ π' ∈ H, p1 π' x ≤ p1 π x) ↔ ∀ v ∈ V, FiniteExpFamily.prob (exponent g) v x ≤
      FiniteExpFamily.prob (exponent g) (π.ρ, π.θ, π.α, π.β) x := by
    constructor
    · intro h v hv
      have := h ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ ((hV _).1 hv)
      rwa [p1_eq_prob, p1_eq_prob] at this
    · intro h π' hπ'
      rw [p1_eq_prob, p1_eq_prob]
      exact h _ ((hV π').2 hπ')
  have h2 : ∀ ζ : Params g,
      FiniteExpFamily.mean (exponent g) (π.ρ, π.θ, π.α, π.β) (exponent g (ζ.ρ, ζ.θ, ζ.α, ζ.β)) =
        ζ.ρ * expect π (fun y ↦ (mutuals y : ℝ)) +
          ∑ i, (ζ.θ + ζ.α i) * expect π (fun y ↦ (outDegree y i : ℝ)) +
          ∑ j, ζ.β j * expect π fun y ↦ (inDegree y j : ℝ) := by
    intro ζ
    rw [FiniteExpFamily.mean, ← p1_eq_prob]
    simp only [exponent_apply, mul_add, sum_add_distrib, expect, mul_sum]
    rw [sum_comm (f := fun y i ↦ p1 π y * ((ζ.θ + ζ.α i) * (outDegree y i : ℝ))),
      sum_comm (f := fun y j ↦ p1 π y * (ζ.β j * (inDegree y j : ℝ)))]
    simp only [mul_left_comm]
  have h3 : ∀ ζ : Params g, exponent g (ζ.ρ, ζ.θ, ζ.α, ζ.β) x =
      FiniteExpFamily.mean (exponent g) (π.ρ, π.θ, π.α, π.β) (exponent g (ζ.ρ, ζ.θ, ζ.α, ζ.β)) ↔
      ζ.ρ * ((mutuals x : ℝ) - expect π fun y ↦ (mutuals y : ℝ)) +
        ∑ i, (ζ.θ + ζ.α i) * ((outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) +
        ∑ j, ζ.β j * ((inDegree x j : ℝ) - expect π fun y ↦ (inDegree y j : ℝ)) = 0 := by
    intro ζ
    rw [h2, exponent_apply, ← sub_eq_zero]
    simp only [mul_sub, sum_sub_distrib]
    ring_nf
  rw [h1, key]
  exact ⟨fun h ζ hζ ↦ (h3 ζ).1 (h _ ((hV ζ).2 hζ)),
    fun h v hv ↦ (h3 ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩).2 (h _ ((hV _).1 hv))⟩

/-- The arrays with sum zero, as `{α_i}` and `{β_j}` under the constraint `α_+ = β_+ = 0`. -/
def zeroSum (g : ℕ) : Submodule ℝ (Fin g → ℝ) where
  carrier := {a | ∑ i, a i = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [sum_add_distrib, ha, hb]
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [← mul_sum, ha]

/-- An array is in `zeroSum g` if and only if its sum is zero. -/
theorem mem_zeroSum {a : Fin g → ℝ} : a ∈ zeroSum g ↔ ∑ i, a i = 0 := Iff.rfl

/-- The array `e_i - 1 / g`, with sum zero. -/
private noncomputable def contrast (i k : Fin g) : ℝ := (if k = i then 1 else 0) - 1 / g

private theorem sum_contrast (i : Fin g) : ∑ k, contrast i k = 0 := by
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  simp [contrast, hg]

/-- `∑_k (e_i - 1 / g)_k u_k = u_i` when `∑_k u_k = 0`. -/
private theorem sum_contrast_mul {u : Fin g → ℝ} (hu : ∑ k, u k = 0) (i : Fin g) :
    ∑ k, contrast i k * u k = u i := by
  simp [contrast, sub_mul, ← mul_sum, hu]

/-- An array `u` is zero if `∑_i (θ + α_i) u_i = 0` for all `θ` and all `{α_i}` with
`∑_i α_i = 0`. -/
theorem eq_zero_of_forall_sum_add_mul {u : Fin g → ℝ}
    (h : ∀ (θ : ℝ) (α : Fin g → ℝ), ∑ i, α i = 0 → ∑ i, (θ + α i) * u i = 0) (i : Fin g) :
    u i = 0 := by
  have h0 : ∑ k, u k = 0 := by simpa using h 1 0 (by simp)
  simpa only [zero_add, sum_contrast_mul h0] using h 0 (contrast i) (sum_contrast i)

/-- **Eqs. (28)–(30)** (`holland1981:eq:28`), p. 39: the maximum likelihood estimates are the
solutions of the likelihood equations, in which the sufficient statistics equal their expected
values. -/
theorem isMLE_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₃ g) x π ↔ π ∈ H₃ g ∧ mutuals x = expect π (fun y ↦ (mutuals y : ℝ)) ∧
      (∀ i, outDegree x i = expect π fun y ↦ (outDegree y i : ℝ)) ∧
      ∀ j, inDegree x j = expect π fun y ↦ (inDegree y j : ℝ) := by
  rw [isMLE_iff_of_submodule (Submodule.prod ⊤ (Submodule.prod ⊤ ((zeroSum g).prod (zeroSum g))))
    (fun π ↦ by simp [Submodule.mem_prod, mem_zeroSum, H₃])]
  refine and_congr_right fun hπ ↦ ⟨fun h ↦ ?_, fun ⟨hM, hO, hI⟩ ζ _ ↦ ?_⟩
  · have hM := h ⟨1, 0, 0, 0⟩ (by simp [H₃])
    have hO := eq_zero_of_forall_sum_add_mul
      (u := fun i ↦ (outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) fun θ α hα ↦ by
        simpa using h ⟨0, θ, α, 0⟩ (by simp [H₃, hα])
    have hI : ∀ j, (inDegree x j : ℝ) - expect π (fun y ↦ (inDegree y j : ℝ)) = 0 := fun j ↦ by
      have h0 := sum_outDegree_sub_expect x π
      rw [sum_eq_zero fun i _ ↦ hO i] at h0
      rw [← sum_contrast_mul h0.symm]
      simpa using h ⟨0, 0, 0, contrast j⟩ (by simp [H₃, sum_contrast])
    exact ⟨sub_eq_zero.1 (by simpa using hM), fun i ↦ sub_eq_zero.1 (hO i),
      fun j ↦ sub_eq_zero.1 (hI j)⟩
  · simp only [← hM, ← hO, ← hI, sub_self, mul_zero, sum_const_zero, add_zero]

/-- **Eqs. (45) and (46)** (`holland1981:eq:45`), p. 40: the likelihood equations of the submodel
with `ρ = 0`, in terms of `p_ij = m_ij + a_ij`. -/
theorem isMLE_H₁_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₁ g) x π ↔ π ∈ H₁ g ∧
      (∀ i, outDegree x i = ∑ j, ((tables π).m i j + (tables π).a i j)) ∧
      ∀ j, inDegree x j = ∑ i, ((tables π).m i j + (tables π).a i j) := by
  rw [isMLE_iff_of_submodule (Submodule.prod ⊥ (Submodule.prod ⊤ ((zeroSum g).prod (zeroSum g))))
    (fun π ↦ by simp [Submodule.mem_prod, mem_zeroSum, H₁, H₃, and_comm])]
  simp only [← expect_outDegree, ← expect_inDegree]
  refine and_congr_right fun hπ ↦ ⟨fun h ↦ ?_, fun ⟨hO, hI⟩ ζ hζ ↦ ?_⟩
  · have hO := eq_zero_of_forall_sum_add_mul
      (u := fun i ↦ (outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) fun θ α hα ↦ by
        simpa using h ⟨0, θ, α, 0⟩ (by simp [H₁, H₃, hα])
    have hI : ∀ j, (inDegree x j : ℝ) - expect π (fun y ↦ (inDegree y j : ℝ)) = 0 := fun j ↦ by
      have h0 := sum_outDegree_sub_expect x π
      rw [sum_eq_zero fun i _ ↦ hO i] at h0
      rw [← sum_contrast_mul h0.symm]
      simpa using h ⟨0, 0, 0, contrast j⟩ (by simp [H₁, H₃, sum_contrast])
    exact ⟨fun i ↦ sub_eq_zero.1 (hO i), fun j ↦ sub_eq_zero.1 (hI j)⟩
  · simp only [← hO, ← hI, hζ.2, zero_mul, sub_self, mul_zero, sum_const_zero, add_zero]

/-- The likelihood equations of the submodel with `β_j = 0` (`holland1981:eq:28:H2`). -/
theorem isMLE_H₂_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₂ g) x π ↔ π ∈ H₂ g ∧ mutuals x = ∑ i, ∑ j with i < j, (tables π).m i j ∧
      ∀ i, outDegree x i = ∑ j, ((tables π).m i j + (tables π).a i j) := by
  rw [isMLE_iff_of_submodule (Submodule.prod ⊤ (Submodule.prod ⊤ ((zeroSum g).prod ⊥)))
    (fun π ↦ by simp +contextual [Submodule.mem_prod, mem_zeroSum, H₂, H₃, funext_iff])]
  simp only [← expect_mutuals, ← expect_outDegree]
  refine and_congr_right fun hπ ↦ ⟨fun h ↦ ?_, fun ⟨hM, hO⟩ ζ hζ ↦ ?_⟩
  · have hM := h ⟨1, 0, 0, 0⟩ (by simp [H₂, H₃])
    have hO := eq_zero_of_forall_sum_add_mul
      (u := fun i ↦ (outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) fun θ α hα ↦ by
        simpa using h ⟨0, θ, α, 0⟩ (by simp [H₂, H₃, hα])
    exact ⟨sub_eq_zero.1 (by simpa using hM), fun i ↦ sub_eq_zero.1 (hO i)⟩
  · simp only [← hM, ← hO, hζ.2, zero_mul, sub_self, mul_zero, sum_const_zero, add_zero]

/-- The likelihood equations of the submodel with `ρ = 0` and `β_j = 0`
(`holland1981:eq:28:H0`). -/
theorem isMLE_H₀_iff (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₀ g) x π ↔ π ∈ H₀ g ∧
      ∀ i, outDegree x i = ∑ j, ((tables π).m i j + (tables π).a i j) := by
  rw [isMLE_iff_of_submodule (Submodule.prod ⊥ (Submodule.prod ⊤ ((zeroSum g).prod ⊥)))
    (fun π ↦ by
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, mem_zeroSum, true_and,
        H₀, H₃, funext_iff, Set.mem_ofPred_eq, Pi.zero_apply]
      exact ⟨fun ⟨h, h', h''⟩ ↦ ⟨⟨h', sum_eq_zero fun j _ ↦ h'' j⟩, h, h''⟩,
        fun ⟨h, h', h''⟩ ↦ ⟨h', h.1, h''⟩⟩)]
  simp only [← expect_outDegree]
  refine and_congr_right fun hπ ↦ ⟨fun h i ↦ ?_, fun hO ζ hζ ↦ ?_⟩
  · exact sub_eq_zero.1 <| eq_zero_of_forall_sum_add_mul
      (u := fun i ↦ (outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) (fun θ α hα ↦ by
        simpa using h ⟨0, θ, α, 0⟩ (by simp [H₀, H₃, hα])) i
  · simp only [← hO, hζ.2.1, hζ.2.2, zero_mul, sub_self, mul_zero, sum_const_zero, add_zero]

/-- **p. 39** (`holland1981:mle-unique`): the maximum likelihood estimate is unique, for digraphs
with at least three nodes. By `isMLE_iff`, so is the solution of the likelihood equations. -/
theorem isMLE_unique (hg : 3 ≤ g) {x : AdjMatrix g} {π π' : Params g} (h : IsMLE (H₃ g) x π)
    (h' : IsMLE (H₃ g) x π') : π = π' := by
  refine p1_injOn hg h.1 h'.1 ?_
  rw [p1_eq_prob, p1_eq_prob]
  let V : Submodule ℝ (ℝ × ℝ × (Fin g → ℝ) × (Fin g → ℝ)) :=
    Submodule.prod ⊤ (Submodule.prod ⊤ ((zeroSum g).prod (zeroSum g)))
  have hV : ∀ v, v ∈ V ↔ (⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ : Params g) ∈ H₃ g := fun v ↦ by
    simp [V, Submodule.mem_prod, mem_zeroSum, H₃]
  refine FiniteExpFamily.prob_eq_of_forall_prob_le (exponent g) V ((hV _).2 h.1) ((hV _).2 h'.1)
    (x := x) (fun v hv ↦ ?_) fun v hv ↦ ?_
  · rw [← p1_eq_prob]
    exact (congrFun (p1_eq_prob ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩) x).symm.trans_le
      (h.2 _ ((hV v).1 hv))
  · rw [← p1_eq_prob]
    exact (congrFun (p1_eq_prob ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩) x).symm.trans_le
      (h'.2 _ ((hV v).1 hv))

/-- **p. 39** (`holland1981:beta-minus-infinity`): if `X_{+j} = 0`, the likelihood increases as
`β_j` decreases. -/
theorem p1_lt_of_inDegree_eq_zero (hg : 2 ≤ g) {x : AdjMatrix g} {j : Fin g} (hj : inDegree x j = 0)
    (π : Params g) :
    StrictAnti fun s ↦ p1 { π with β := Function.update π.β j s } x := by
  -- the exponent of `y` is that without node `j` plus `s y_{+j}`
  have hw : ∀ (s : ℝ) (y : AdjMatrix g), weight { π with β := Function.update π.β j s } y =
      weight { π with β := Function.update π.β j 0 } y * Real.exp (s * inDegree y j) := by
    intro s y
    have h : ∀ t : ℝ, ∑ k, Function.update π.β j t k * (inDegree y k : ℝ) =
        t * inDegree y j + ∑ k ∈ univ.erase j, π.β k * (inDegree y k : ℝ) := fun t ↦ by
      rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
      exact congrArg _ (sum_congr rfl fun k hk ↦ by
        rw [Function.update_of_ne (ne_of_mem_erase hk)])
    simp only [weight, ← Real.exp_add, h]
    ring_nf
  intro s t hst
  simp only [p1, normalizer]
  rw [hw s x, hw t x, hj, Nat.cast_zero, mul_zero, mul_zero]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  refine inv_strictAnti₀ (sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨x, mem_univ x⟩) ?_
  -- a digraph with an edge to `j`
  obtain ⟨i, hi⟩ : ∃ i, i ≠ j := by
    have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
    exact exists_ne j
  let z : AdjMatrix g := ⟨fun k l ↦ decide (k = i ∧ l = j), fun k ↦ by
    simp only [decide_eq_false_iff_not]
    rintro ⟨rfl, h⟩
    exact hi h⟩
  have hz : 0 < inDegree z j := by
    refine sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i, mem_univ i, ?_⟩
    simp [z, entry]
  refine sum_lt_sum (fun y _ ↦ ?_) ⟨z, mem_univ z, ?_⟩
  · rw [hw s, hw t]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hst.le (Nat.cast_nonneg _))) (Real.exp_pos _).le
  · rw [hw s, hw t]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2
      (mul_lt_mul_of_pos_right hst (Nat.cast_pos.2 hz))) (Real.exp_pos _)

/-- **p. 39** (`holland1981:beta-minus-infinity:no-mle`): if `X_{+j} = 0`, no finite value of the
parameters maximizes the likelihood: `β̂_j = -∞`. No finite value satisfies Eq. (30), in which the
left side is zero and the right side is positive. -/
theorem not_isMLE_of_inDegree_eq_zero (hg : 2 ≤ g) {x : AdjMatrix g} {j : Fin g}
    (hj : inDegree x j = 0) (π : Params g) : ¬ IsMLE (H₃ g) x π := by
  intro h
  -- by Eq. (30) the probabilities of the ties to `j` add up to zero, but they are positive
  have h1 := ((isMLE_iff x π).1 h).2.2.2 j
  rw [hj, Nat.cast_zero, expect_inDegree] at h1
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨i, hi⟩ := exists_ne j
  have h2 := isDyadLaw_tables π
  have h3 := isPositive_tables π i j hi
  exact h1.not_lt (sum_pos' (fun i _ ↦ add_nonneg (h2.nonneg i j).1 (h2.nonneg i j).2.1)
    ⟨i, mem_univ i, add_pos h3.1 h3.2.1⟩)

end Holland1981
