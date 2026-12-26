module

public import Holland1981.LikelihoodEquations
import Holland1981.Introduction

/-! # Sections 3.1 and 4: the estimates in closed form

The submodels of `p₁` whose maximum likelihood estimates need no iterative method: `ρ = 0` with
`α_i = 0` or `β_j = 0`, Eq. (54), and `α_i = β_j = 0`, Eqs. (65) and (66). -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ}

/-! ### The submodels with `ρ = 0` -/

/-- `e^u / (1 + e^u)`, the probability with the log-odds `u`. -/
private noncomputable def logistic (u : ℝ) : ℝ := Real.exp u / (1 + Real.exp u)

private theorem logistic_mem (u : ℝ) : 0 < logistic u ∧ logistic u < 1 := by
  have := Real.exp_pos u
  exact ⟨by unfold logistic; positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Every probability strictly between 0 and 1 has a log-odds. -/
private theorem logistic_log {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    logistic (Real.log (p / (1 - p))) = p := by
  have : 0 < 1 - p := by linarith
  rw [logistic, Real.exp_log (by positivity)]
  field_simp
  ring

/-- When `ρ = 0`, `X_ij` and `X_ji` are independent, and `θ + α_i + β_j` is the log-odds of
`X_ij = 1`. -/
private theorem tables_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j = logistic (π.θ + π.α i + π.β j) * logistic (π.θ + π.α j + π.β i) ∧
      (tables π).a i j =
        logistic (π.θ + π.α i + π.β j) * (1 - logistic (π.θ + π.α j + π.β i)) ∧
      (tables π).n i j =
        (1 - logistic (π.θ + π.α i + π.β j)) * (1 - logistic (π.θ + π.α j + π.β i)) := by
  have hu := Real.exp_pos (π.θ + π.α i + π.β j)
  have hv := Real.exp_pos (π.θ + π.α j + π.β i)
  have h : Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j) =
      Real.exp (π.θ + π.α i + π.β j) * Real.exp (π.θ + π.α j + π.β i) := by
    rw [hπ, ← Real.exp_add]
    ring_nf
  simp only [tables, ite_eq_right hij, kappa, logistic, h]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `P(X_ij = 1)` when `ρ = 0`. -/
private theorem m_add_a_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j + (tables π).a i j = logistic (π.θ + π.α i + π.β j) := by
  obtain ⟨h, h', -⟩ := tables_of_rho_eq_zero hπ hij
  rw [h, h']
  ring

/-- A sum over the nodes that vanishes at `i` and is `c` at the others is `(g - 1) c`. -/
private theorem sum_eq_sub_one_mul {f : Fin g → ℝ} {c : ℝ} (i : Fin g) (hi : f i = 0)
    (h : ∀ j, j ≠ i → f j = c) : ∑ j, f j = (g - 1) * c := by
  rw [← add_sum_erase _ _ (mem_univ i), hi, zero_add,
    sum_congr rfl fun j hj ↦ h j (ne_of_mem_erase hj), sum_const, card_erase_of_mem (mem_univ i),
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred i.pos]

private theorem sum_m_add_a_diag (π : Params g) (i : Fin g) :
    (tables π).m i i + (tables π).a i i = 0 := by
  simp [tables]

private theorem sub_one_pos (hg : 2 ≤ g) : (0 : ℝ) < g - 1 := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  linarith

/-- **Eq. (54)** (`holland1981:eq:54`), p. 41: if `ρ = 0` and `β_j = 0`, the maximum likelihood
estimate of `p_i = P(X_ij = 1)` is `X_{i+} / (g - 1)`. -/
theorem equation54 (hg : 2 ≤ g) (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₀ g) x π ↔ π ∈ H₀ g ∧
      ∀ i, Real.exp (π.θ + π.α i) / (1 + Real.exp (π.θ + π.α i)) = outDegree x i / (g - 1) := by
  rw [isMLE_H₀_iff]
  refine and_congr_right fun hπ ↦ forall_congr' fun i ↦ ?_
  rw [sum_eq_sub_one_mul (c := logistic (π.θ + π.α i)) i (sum_m_add_a_diag π i) fun j hj ↦ by
    rw [m_add_a_of_rho_eq_zero hπ.2.1 hj.symm, hπ.2.2, add_zero],
    eq_div_iff (sub_one_pos hg).ne', mul_comm, eq_comm, logistic]

/-- The estimates of Eq. (54) are the probabilities of a distribution with finite parameters if and
only if `0 < X_{i+} < g - 1` for all `i` (`holland1981:eq:54:exists`). -/
theorem exists_isMLE_H₀_iff (hg : 2 ≤ g) (x : AdjMatrix g) :
    (∃ π, IsMLE (H₀ g) x π) ↔ ∀ i, 0 < outDegree x i ∧ outDegree x i < g - 1 := by
  have hg' := sub_one_pos hg
  have hlt : ∀ i, (outDegree x i < g - 1 ↔ (outDegree x i : ℝ) < g - 1) := fun i ↦ by
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_pred (by omega)]
  constructor
  · rintro ⟨π, hπ⟩ i
    have h1 := ((equation54 hg x π).1 hπ).2 i
    have h2 := logistic_mem (π.θ + π.α i)
    rw [logistic, h1, div_pos_iff_of_pos_right hg', div_lt_one hg'] at h2
    exact ⟨Nat.cast_pos.1 h2.1, (hlt i).2 h2.2⟩
  · intro h
    -- the log-odds of the estimates, with their mean as `θ`
    let l : Fin g → ℝ := fun i ↦
      Real.log (outDegree x i / (g - 1) / (1 - outDegree x i / (g - 1)))
    refine ⟨⟨0, (∑ i, l i) / g, fun i ↦ l i - (∑ i, l i) / g, 0⟩, (equation54 hg x _).2
      ⟨⟨⟨?_, by simp⟩, rfl, fun _ ↦ rfl⟩, fun i ↦ ?_⟩⟩
    · have : (g : ℝ) ≠ 0 := by
        have : (0 : ℝ) < g - 1 := hg'
        linarith
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · rw [add_sub_cancel]
      exact logistic_log (div_pos (Nat.cast_pos.2 (h i).1) hg')
        ((div_lt_one hg').2 ((hlt i).1 (h i).2))

/-- **p. 41, after Eq. (54)** (`holland1981:eq:54:tables`): under this model `m̂_ij`, `â_ij` and
`n̂_ij` may be computed directly from Eq. (54). -/
theorem tables_of_isMLE_H₀ (hg : 2 ≤ g) {x : AdjMatrix g} {π : Params g} (h : IsMLE (H₀ g) x π)
    {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j = outDegree x i / (g - 1) * (outDegree x j / (g - 1)) ∧
      (tables π).a i j = outDegree x i / (g - 1) * (1 - outDegree x j / (g - 1)) ∧
      (tables π).n i j = (1 - outDegree x i / (g - 1)) * (1 - outDegree x j / (g - 1)) := by
  obtain ⟨hπ, h1⟩ := (equation54 hg x π).1 h
  have h2 := tables_of_rho_eq_zero hπ.2.1 hij
  simpa only [hπ.2.2, add_zero, logistic, h1] using h2

/-- **p. 41, before Eq. (54)** (`holland1981:eq:54:columns`): the other submodel, `ρ = 0` and
`α_i = 0`, has the maximum likelihood estimates `p̂_j = X_{+j} / (g - 1)`. -/
theorem isMLE_columns_iff (hg : 2 ≤ g) (x : AdjMatrix g) (π : Params g) :
    IsMLE {π | π ∈ H₁ g ∧ ∀ i, π.α i = 0} x π ↔ (π ∈ H₁ g ∧ ∀ i, π.α i = 0) ∧
      ∀ j, Real.exp (π.θ + π.β j) / (1 + Real.exp (π.θ + π.β j)) = inDegree x j / (g - 1) := by
  rw [isMLE_iff_of_submodule (Submodule.prod ⊥ (Submodule.prod ⊤ (Submodule.prod ⊥ (zeroSum g))))
    (fun π ↦ by
      simp only [Submodule.mem_prod, Submodule.mem_bot, Submodule.mem_top, mem_zeroSum, true_and,
        H₁, H₃, funext_iff, Set.mem_ofPred_eq, Pi.zero_apply]
      exact ⟨fun ⟨h, h', h''⟩ ↦ ⟨⟨⟨sum_eq_zero fun j _ ↦ h' j, h''⟩, h⟩, h'⟩,
        fun ⟨⟨h, h'⟩, h''⟩ ↦ ⟨h', h'', h.2⟩⟩)]
  refine and_congr_right fun hπ ↦ ?_
  have h0 := sum_outDegree_sub_expect x π
  have h1 : ∀ j, expect π (fun y ↦ (inDegree y j : ℝ)) = (g - 1) * logistic (π.θ + π.β j) := by
    intro j
    rw [expect_inDegree]
    exact sum_eq_sub_one_mul j (sum_m_add_a_diag π j) fun i hi ↦ by
      rw [m_add_a_of_rho_eq_zero hπ.1.2 hi, hπ.2, add_zero]
  have h2 : ∀ j, Real.exp (π.θ + π.β j) / (1 + Real.exp (π.θ + π.β j)) = inDegree x j / (g - 1) ↔
      (inDegree x j : ℝ) - expect π (fun y ↦ (inDegree y j : ℝ)) = 0 := fun j ↦ by
    rw [h1, eq_div_iff (sub_one_pos hg).ne', mul_comm, sub_eq_zero, eq_comm, logistic]
  simp only [h2]
  constructor
  · refine fun h ↦ eq_zero_of_forall_sum_add_mul fun θ β hβ ↦ ?_
    have := h ⟨0, θ, 0, β⟩ (by simp [H₁, H₃, hβ])
    simpa only [zero_mul, Pi.zero_apply, add_zero, zero_add, ← mul_sum, h0, add_mul,
      sum_add_distrib] using this
  · intro h ζ hζ
    rw [sum_eq_zero fun j _ ↦ h j] at h0
    simp only [hζ.1.2, hζ.2, add_zero, ← mul_sum, h0, h, zero_mul, mul_zero, sum_const_zero]

/-- **p. 47** (`holland1981:eq:54:columns-equal`): under `ρ = 0` and `α_i = 0`, nodes with the same
in-degree have the same estimate of attractiveness. The paper assumes there that the parameters
that are not estimated are zero. -/
theorem beta_eq_of_inDegree_eq (hg : 2 ≤ g) {x : AdjMatrix g} {π : Params g}
    (h : IsMLE {π | π ∈ H₁ g ∧ ∀ i, π.α i = 0} x π) {j k : Fin g}
    (hjk : inDegree x j = inDegree x k) : π.β j = π.β k := by
  have h1 := ((isMLE_columns_iff hg x π).1 h).2
  have h2 := (h1 j).trans ((congrArg (fun d : ℕ ↦ (d : ℝ) / (g - 1)) hjk).trans (h1 k).symm)
  have hj := Real.exp_pos (π.θ + π.β j)
  have hk := Real.exp_pos (π.θ + π.β k)
  rw [div_eq_div_iff (by positivity) (by positivity)] at h2
  exact add_left_cancel (Real.exp_injective (by linarith))

/-! ### The submodel with `α_i = β_j = 0` -/

/-- The number of the pairs `i < j` whose dyad has a property, as a sum. -/
private theorem card_lt (x : AdjMatrix g) (p : Bool → Bool → Prop) [∀ k l, Decidable (p k l)] :
    #{e : Fin g × Fin g | e.1 < e.2 ∧ p (x.1 e.1 e.2) (x.1 e.2 e.1)} =
      ∑ i, ∑ j with i < j, if p (x.1 i j) (x.1 j i) then 1 else 0 := by
  rw [card_filter, Fintype.sum_prod_type]
  simp only [sum_filter, ite_and]

/-- The number of the ordered pairs `(i, j)`, `i ≠ j`, for which `(X_ij, X_ji)` has a property, as a
sum over the dyads. -/
private theorem card_ne (x : AdjMatrix g) (p : Bool → Bool → Prop) [∀ k l, Decidable (p k l)] :
    #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ p (x.1 e.1 e.2) (x.1 e.2 e.1)} =
      ∑ i, ∑ j with i < j, ((if p (x.1 i j) (x.1 j i) then 1 else 0) +
        if p (x.1 j i) (x.1 i j) then 1 else 0) := by
  rw [card_filter, Fintype.sum_prod_type,
    ← sum_ne_eq_sum_lt fun i j ↦ if p (x.1 i j) (x.1 j i) then 1 else 0]
  simp only [sum_filter, ite_and, ne_comm]

/-- There are `(g choose 2)` pairs `i < j`. -/
private theorem sum_lt_one (g : ℕ) : ∑ i : Fin g, ∑ j with i < j, 1 = g.choose 2 := by
  have h := sum_ne_eq_sum_lt fun _ _ : Fin g ↦ 1
  have h1 : ∀ i : Fin g, ∑ j with j ≠ i, 1 = g - 1 := fun i ↦ by
    rw [← card_eq_sum_ones, filter_ne', card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  simp only [h1, sum_const (b := g - 1), card_univ, Fintype.card_fin, smul_eq_mul,
    sum_add_distrib] at h
  rw [Nat.choose_two_right]
  omega

private theorem sum_lt_const (g : ℕ) (c : ℝ) :
    ∑ i : Fin g, ∑ j with i < j, c = g.choose 2 * c := by
  rw [← sum_lt_one]
  simp only [Nat.cast_sum, Nat.cast_one, sum_mul, one_mul]

/-- `X_{++}` as a sum over the dyads. -/
private theorem edges_eq_sum_lt (x : AdjMatrix g) :
    edges x = ∑ i, ∑ j with i < j, (entry x i j + entry x j i) := by
  rw [← sum_ne_eq_sum_lt, edges]
  refine sum_congr rfl fun i _ ↦ (sum_filter_of_ne fun j _ hj ↦ ?_).symm
  rintro rfl
  simp [entry, x.2] at hj

/-- **p. 46, after Eq. (65)** (`holland1981:eq:65:null`): `N = (g choose 2) - M - A`. -/
theorem mutuals_add_asymmetrics_add_nulls (x : AdjMatrix g) :
    mutuals x + asymmetrics x + nulls x = g.choose 2 := by
  rw [asymmetrics, nulls, card_lt x fun k l ↦ k ≠ l, card_lt x fun k l ↦ k = false ∧ l = false,
    mutuals, ← sum_lt_one]
  simp only [← sum_add_distrib]
  refine sum_lt_congr fun i j _ ↦ ?_
  cases h : x.1 i j <;> cases h' : x.1 j i <;> simp [entry, h, h']

/-- **Eq. (65)** (`holland1981:eq:65`), p. 46: the 2-by-2 table of the frequencies of the pairs
`(X_ij, X_ji)`, `i ≠ j`, with its margins. -/
theorem equation65 (x : AdjMatrix g) :
    #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = true ∧ x.1 e.2 e.1 = true} = 2 * mutuals x ∧
      #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = true ∧ x.1 e.2 e.1 = false} = asymmetrics x ∧
      #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = false ∧ x.1 e.2 e.1 = true} = asymmetrics x ∧
      #{e : Fin g × Fin g | e.1 ≠ e.2 ∧ x.1 e.1 e.2 = false ∧ x.1 e.2 e.1 = false} = 2 * nulls x ∧
      2 * mutuals x + asymmetrics x = edges x ∧
      asymmetrics x + 2 * nulls x + edges x = g * (g - 1) := by
  have h := mutuals_add_asymmetrics_add_nulls x
  have hg : g * (g - 1) = 2 * g.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self g).two_dvd]
  have hE : 2 * mutuals x + asymmetrics x = edges x := by
    rw [asymmetrics, card_lt x fun k l ↦ k ≠ l, mutuals, edges_eq_sum_lt]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_lt_congr fun i j _ ↦ ?_
    cases h : x.1 i j <;> cases h' : x.1 j i <;> simp [entry, h, h']
  refine ⟨?_, ?_, ?_, ?_, hE, by omega⟩
  · rw [card_ne x fun k l ↦ k = true ∧ l = true, mutuals]
    simp only [mul_sum]
    refine sum_lt_congr fun i j _ ↦ ?_
    cases h : x.1 i j <;> cases h' : x.1 j i <;> simp [entry, h, h']
  · rw [card_ne x fun k l ↦ k = true ∧ l = false, asymmetrics, card_lt x fun k l ↦ k ≠ l]
    refine sum_lt_congr fun i j _ ↦ ?_
    cases h : x.1 i j <;> cases h' : x.1 j i <;> simp
  · rw [card_ne x fun k l ↦ k = false ∧ l = true, asymmetrics, card_lt x fun k l ↦ k ≠ l]
    refine sum_lt_congr fun i j _ ↦ ?_
    cases h : x.1 i j <;> cases h' : x.1 j i <;> simp
  · rw [card_ne x fun k l ↦ k = false ∧ l = false, nulls,
      card_lt x fun k l ↦ k = false ∧ l = false]
    simp only [mul_sum]
    refine sum_lt_congr fun i j _ ↦ ?_
    cases h : x.1 i j <;> cases h' : x.1 j i <;> simp

/-- The likelihood equations of the submodel with `α_i = β_j = 0`, in terms of `e^ρ` and `e^θ`. -/
private theorem isMLE_flat_iff (x : AdjMatrix g) (ρ θ : ℝ) :
    IsMLE {π | π.α = 0 ∧ π.β = 0} x ⟨ρ, θ, 0, 0⟩ ↔
      (mutuals x : ℝ) = g.choose 2 * (Real.exp ρ * Real.exp θ ^ 2 /
          (1 + 2 * Real.exp θ + Real.exp ρ * Real.exp θ ^ 2)) ∧
        (edges x : ℝ) = 2 * g.choose 2 * ((Real.exp ρ * Real.exp θ ^ 2 + Real.exp θ) /
          (1 + 2 * Real.exp θ + Real.exp ρ * Real.exp θ ^ 2)) := by
  set π : Params g := ⟨ρ, θ, 0, 0⟩ with hπ
  have hexp : Real.exp (ρ + 2 * θ) = Real.exp ρ * Real.exp θ ^ 2 := by
    rw [Real.exp_add, two_mul, Real.exp_add, sq]
  have hk : ∀ i j, kappa π i j = 1 + 2 * Real.exp θ + Real.exp ρ * Real.exp θ ^ 2 := by
    intro i j
    simp only [kappa, hπ, Pi.zero_apply, add_zero, hexp]
    ring
  have hm : expect π (fun y ↦ (mutuals y : ℝ)) = g.choose 2 * (Real.exp ρ * Real.exp θ ^ 2 /
      (1 + 2 * Real.exp θ + Real.exp ρ * Real.exp θ ^ 2)) := by
    rw [expect_mutuals, ← sum_lt_const]
    refine sum_lt_congr fun i j hij ↦ ?_
    simp only [tables, ite_eq_right hij.ne, hk]
    simp only [hπ, Pi.zero_apply, add_zero, hexp]
  have ho : ∑ i, expect π (fun y ↦ (outDegree y i : ℝ)) = 2 * g.choose 2 *
      ((Real.exp ρ * Real.exp θ ^ 2 + Real.exp θ) /
        (1 + 2 * Real.exp θ + Real.exp ρ * Real.exp θ ^ 2)) := by
    have h : ∀ i, ∑ j, ((tables π).m i j + (tables π).a i j) =
        ∑ j with j ≠ i, ((tables π).m i j + (tables π).a i j) := fun i ↦
      (sum_filter_of_ne fun j _ hj ↦ by
        rintro rfl
        exact hj (sum_m_add_a_diag π j)).symm
    simp only [expect_outDegree, h]
    rw [sum_ne_eq_sum_lt, mul_comm (2 : ℝ), mul_assoc, ← sum_lt_const]
    refine sum_lt_congr fun i j hij ↦ ?_
    simp only [tables, ite_eq_right hij.ne, ite_eq_right hij.ne', hk]
    simp only [hπ, Pi.zero_apply, add_zero, hexp]
    ring
  have h1 : ∑ i, ((outDegree x i : ℝ) - expect π fun y ↦ (outDegree y i : ℝ)) =
      edges x - 2 * g.choose 2 * ((Real.exp ρ * Real.exp θ ^ 2 + Real.exp θ) /
        (1 + 2 * Real.exp θ + Real.exp ρ * Real.exp θ ^ 2)) := by
    rw [sum_sub_distrib, ho, edges, Nat.cast_sum]
    rfl
  rw [isMLE_iff_of_submodule (Submodule.prod ⊤ (Submodule.prod ⊤ (Submodule.prod ⊥ ⊥)))
    (fun π ↦ by simp [Submodule.mem_prod]), ← hm]
  refine (and_iff_right ⟨rfl, rfl⟩).trans ⟨fun h ↦ ?_, ?_⟩
  · have h3 := h ⟨1, 0, 0, 0⟩ ⟨rfl, rfl⟩
    have h4 := h ⟨0, 1, 0, 0⟩ ⟨rfl, rfl⟩
    simp only [Pi.zero_apply, zero_mul, one_mul, add_zero, zero_add, sum_const_zero, h1] at h3 h4
    exact ⟨sub_eq_zero.1 h3, sub_eq_zero.1 h4⟩
  · rintro ⟨h3, h4⟩ ζ ⟨hζ, hζ'⟩
    simp only [hζ, hζ', Pi.zero_apply, add_zero, ← mul_sum, h1, zero_mul, sum_const_zero]
    rw [h3, h4, sub_self, sub_self, mul_zero, mul_zero, add_zero]

/-- **Eq. (66)** (`holland1981:eq:66`), p. 46: under the submodel of `p₁` with `α_i = β_j = 0`,
`log_e (4 M N / A²)` is the maximum likelihood estimate of `ρ`. -/
theorem equation66 (x : AdjMatrix g) (hM : 0 < mutuals x) (hA : 0 < asymmetrics x)
    (hN : 0 < nulls x) (π : Params g) :
    IsMLE {π | π.α = 0 ∧ π.β = 0} x π ↔
      π = ⟨Real.log (4 * mutuals x * nulls x / asymmetrics x ^ 2),
        Real.log (asymmetrics x / (2 * nulls x)), 0, 0⟩ := by
  have hC : (g.choose 2 : ℝ) = mutuals x + asymmetrics x + nulls x := by
    exact_mod_cast (mutuals_add_asymmetrics_add_nulls x).symm
  have hE : (edges x : ℝ) = 2 * mutuals x + asymmetrics x := by
    exact_mod_cast (equation65 x).2.2.2.2.1.symm
  have hM' : (0 : ℝ) < mutuals x := Nat.cast_pos.2 hM
  have hA' : (0 : ℝ) < asymmetrics x := Nat.cast_pos.2 hA
  have hN' : (0 : ℝ) < nulls x := Nat.cast_pos.2 hN
  constructor
  · intro h
    obtain ⟨ρ, θ, α, β⟩ := π
    obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 := h.1
    obtain ⟨h1, h2⟩ := (isMLE_flat_iff x ρ θ).1 h
    have hr := Real.exp_pos ρ
    have ht := Real.exp_pos θ
    rw [hE] at h2
    rw [hC] at h1 h2
    have hρ : ρ = Real.log (Real.exp ρ) := (Real.log_exp ρ).symm
    have hθ : θ = Real.log (Real.exp θ) := (Real.log_exp θ).symm
    generalize Real.exp ρ = r at *
    generalize Real.exp θ = t at *
    subst hρ hθ
    -- `M`, `A` and `N` are `(g choose 2)` times the probabilities of the three kinds of dyads
    have hk : 0 < 1 + 2 * t + r * t ^ 2 := by positivity
    generalize hc : (mutuals x : ℝ) + asymmetrics x + nulls x = c at h1 h2
    have hc0 : 0 < c := by rw [← hc]; positivity
    have h3 : (asymmetrics x : ℝ) = 2 * c * t / (1 + 2 * t + r * t ^ 2) := by
      rw [← sub_eq_iff_eq_add'.2 h2.symm, h1]
      ring
    have h4 : (nulls x : ℝ) = c / (1 + 2 * t + r * t ^ 2) := by
      rw [← sub_eq_iff_eq_add'.2 hc.symm, h1, h3]
      field_simp
      ring
    have h5 : 4 * mutuals x * nulls x / (asymmetrics x : ℝ) ^ 2 = r := by
      rw [h1, h3, h4]
      field_simp
      ring
    have h6 : (asymmetrics x : ℝ) / (2 * nulls x) = t := by
      rw [h3, h4]
      field_simp
    rw [h5, h6]
  · rintro rfl
    rw [isMLE_flat_iff, Real.exp_log (by positivity), Real.exp_log (by positivity), hE, hC]
    constructor <;> field_simp <;> ring

end Holland1981
