module

public import Holland1981.Sampson.Boundary
public import Holland1981.Sampson.Certificate

/-! # The maximum of the likelihood for Sampson's data

The estimates of the parameters exist, and are close to those of the members of
`Holland1981/Sampson/Certificate.lean`. Let `δ` be the largest change of a natural parameter, `ρ` or
`θ + α_i + β_j`, between such a member and another choice of the parameters. The difference of the
log-likelihood is at most a term linear in `δ` with a tiny coefficient, the differences between the
observed statistics and their expected values at the member, less the relative entropies of the
dyads, which grow with `δ`. So the likelihood exceeds that of the member only for tiny `δ`, and it
has a maximum there. -/

@[expose] public section

namespace Holland1981.Certificate

open Finset Boundary

/-! ### Changes of the parameters -/

/-- If `α` and `β` with `∑_{j ≠ 1} β_j = 0` change the sums `α_i + β_j` by at most `δ`, their
entries are at most `3 δ` and `2 δ`. -/
private lemma abs_le_of_abs_add_le {A B : Fin 18 → ℝ} {δ : ℝ} (hB : ∑ j with j ≠ 0, B j = 0)
    (h : ∀ i j, i ≠ j → j ≠ 0 → |A i + B j| ≤ δ) :
    (∀ j ≠ 0, |B j| ≤ 2 * δ) ∧ ∀ i, |A i| ≤ 3 * δ := by
  have h1 (j : Fin 18) (hj : j ≠ 0) (l : Fin 18) (hl : l ≠ 0) : |B j - B l| ≤ 2 * δ := by
    obtain ⟨i, hi, hi'⟩ : ∃ i : Fin 18, i ≠ j ∧ i ≠ l := by
      revert j l
      decide
    have h2 := abs_sub (A i + B j) (A i + B l)
    have h3 := h i j hi hj
    have h4 := h i l hi' hl
    rw [add_sub_add_left_eq_sub] at h2
    linarith
  have hcard : #{j : Fin 18 | j ≠ 0} = 17 := by decide
  have h2 (j : Fin 18) (hj : j ≠ 0) : |B j| ≤ 2 * δ := by
    have h3 : 17 * B j = ∑ l with l ≠ 0, (B j - B l) := by
      rw [sum_sub_distrib, hB, sum_const, hcard, nsmul_eq_mul]
      simp
    have h4 : |17 * B j| ≤ 17 * (2 * δ) := by
      rw [h3]
      refine (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum fun l hl ↦ h1 j hj l (by simpa using hl)).trans ?_)
      rw [sum_const, hcard, nsmul_eq_mul]
      simp
    rw [abs_mul, abs_of_pos (by norm_num)] at h4
    linarith
  refine ⟨h2, fun i ↦ ?_⟩
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin 18, i ≠ j ∧ j ≠ 0 := by
    revert i
    decide
  have h3 := abs_sub (A i + B j) (B j)
  have h4 := h i j hj hj'
  have h5 := h2 j hj'
  rw [add_sub_cancel_right] at h3
  linarith

/-- The parameters are determined by the natural parameters, and a small change of these is a small
change of the parameters. -/
theorem abs_params_sub_le {π π₀ : Params 18} (hα : ∑ i, π.α i = 0) (hα₀ : ∑ i, π₀.α i = 0)
    (hβ : ∑ j with j ≠ 0, π.β j = 0) (hβ₀ : ∑ j with j ≠ 0, π₀.β j = 0) {δ : ℝ}
    (h : ∀ i j, i ≠ j → |logOdds 0 π i j - logOdds 0 π₀ i j| ≤ δ) :
    (∀ j ≠ 0, |π.β j - π₀.β j| ≤ 2 * δ) ∧ (∀ i, |π.θ + π.α i - (π₀.θ + π₀.α i)| ≤ 3 * δ) ∧
      |π.θ - π₀.θ| ≤ 3 * δ ∧ ∀ i, |π.α i - π₀.α i| ≤ 6 * δ := by
  obtain ⟨h1, h2⟩ := abs_le_of_abs_add_le (A := fun i ↦ π.θ + π.α i - (π₀.θ + π₀.α i))
    (B := fun j ↦ π.β j - π₀.β j) (δ := δ) (by rw [sum_sub_distrib, hβ, hβ₀, sub_zero])
    fun i j hij hj ↦ by
      have h3 := h i j hij
      simp only [logOdds, ite_eq_right hj] at h3
      rwa [show π.θ + π.α i - (π₀.θ + π₀.α i) + (π.β j - π₀.β j) =
        π.θ + π.α i + π.β j - (π₀.θ + π₀.α i + π₀.β j) by ring]
  have h3 : |π.θ - π₀.θ| ≤ 3 * δ := by
    have h4 : 18 * (π.θ - π₀.θ) = ∑ i, (π.θ + π.α i - (π₀.θ + π₀.α i)) := by
      simp only [sum_sub_distrib, sum_add_distrib, hα, hα₀, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    have h5 : |18 * (π.θ - π₀.θ)| ≤ 18 * (3 * δ) := by
      rw [h4]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ ↦ h2 i).trans ?_)
      simp
    rw [abs_mul, abs_of_pos (by norm_num)] at h5
    linarith
  refine ⟨h1, h2, h3, fun i ↦ ?_⟩
  have h4 := abs_sub (π.θ + π.α i - (π₀.θ + π₀.α i)) (π.θ - π₀.θ)
  rw [show π.θ + π.α i - (π₀.θ + π₀.α i) - (π.θ - π₀.θ) = π.α i - π₀.α i by ring] at h4
  linarith [h2 i]

/-- Any parameters have the same arrays, with `β₁ = -∞`, as parameters with the constraints of
p. 47. -/
theorem exists_normalized (π : Params 18) : ∃ π' : Params 18, π'.ρ = π.ρ ∧ ∑ i, π'.α i = 0 ∧
    ∑ j with j ≠ 0, π'.β j = 0 ∧ π'.β 0 = 0 ∧ limitTables 0 π' = limitTables 0 π := by
  have hcard : #{j : Fin 18 | j ≠ 0} = 17 := by decide
  refine ⟨⟨π.ρ, π.θ + (∑ i, π.α i) / 18 + (∑ j with j ≠ 0, π.β j) / 17,
    fun i ↦ π.α i - (∑ i, π.α i) / 18,
    fun j ↦ if j = 0 then 0 else π.β j - (∑ j with j ≠ 0, π.β j) / 17⟩, rfl, ?_, ?_, rfl, ?_⟩
  · simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · have h : ∀ j ∈ ({j | j ≠ 0} : Finset (Fin 18)),
        (if j = 0 then 0 else π.β j - (∑ j with j ≠ 0, π.β j) / 17) =
          π.β j - (∑ j with j ≠ 0, π.β j) / 17 := fun j hj ↦ ite_eq_right (by simpa using hj)
    refine (sum_congr rfl h).trans ?_
    rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  · have h : odds (0 : Fin 18) (⟨π.ρ, π.θ + (∑ i, π.α i) / 18 + (∑ j with j ≠ 0, π.β j) / 17,
        fun i ↦ π.α i - (∑ i, π.α i) / 18,
        fun j ↦ if j = 0 then 0 else π.β j - (∑ j with j ≠ 0, π.β j) / 17⟩ : Params 18) =
          odds 0 π := by
      ext i j
      unfold odds
      split_ifs with hj
      · rfl
      · simp only [ite_eq_right hj]
        congr 1
        ring
    simp only [limitTables, limitKappa, h]

/-! ### The likelihood near a member -/

/-- `π₀` nearly satisfies the likelihood equations for Sampson's data with `ρ` in `C` and `β₁ = -∞`.
The probabilities of the values `(1, 0)` and `(0, 0)` of a dyad are at least 1/200, except for the
ties to node 1, and so is the probability that one dyad is mutual, when `ρ` can vary. -/
structure IsNearMax (C : Set ℝ) (π₀ : Params 18) : Prop where
  rho_mem : π₀.ρ ∈ C
  sum_α : ∑ i, π₀.α i = 0
  sum_β : ∑ j with j ≠ 0, π₀.β j = 0
  β_zero : π₀.β 0 = 0
  row : ∀ i, |∑ j, (entry sampson i j - ((limitTables 0 π₀).m i j + (limitTables 0 π₀).a i j))| ≤
    1e-15
  col : ∀ j, |∑ i, (entry sampson i j - ((limitTables 0 π₀).m i j + (limitTables 0 π₀).a i j))| ≤
    1e-15
  cells : ∀ i j, i ≠ j → j ≠ 0 →
    1 / 200 ≤ (limitTables 0 π₀).a i j ∧ 1 / 200 ≤ (limitTables 0 π₀).n i j
  rho : ∀ ρ ∈ C, ρ ≠ π₀.ρ →
    |mutuals sampson - ∑ i, ∑ j with i < j, (limitTables 0 π₀).m i j| ≤ 1e-15 ∧
      1 / 200 ≤ (limitTables 0 π₀).m 1 2

theorem inDegree_sampson_zero : inDegree sampson 0 = 0 := by decide +kernel

/-- The likelihood of Sampson's data at the arrays with `β₁ = -∞`. -/
noncomputable def lik (π : Params 18) : ℝ := dyadProb (limitTables 0 π) sampson

theorem lik_pos (π : Params 18) : 0 < lik π := dyadProb_limitTables_pos π inDegree_sampson_zero

/-- The relative entropy of one dyad is at most the sum of those of all the dyads. -/
private lemma relEntropy_le_sum (π π₀ : Params 18) {i j : Fin 18} (hij : i ≠ j) :
    relEntropy 0 π π₀ i j ≤ ∑ i, ∑ j with i < j, relEntropy 0 π π₀ i j := by
  have h (i j : Fin 18) (hij : i < j) :
      relEntropy 0 π π₀ i j ≤ ∑ i, ∑ j with i < j, relEntropy 0 π π₀ i j := by
    rw [Fintype.sum_lt_eq_sum_subtype]
    exact single_le_sum (f := fun e : {e : Fin 18 × Fin 18 // e.1 < e.2} ↦
      relEntropy 0 π π₀ e.1.1 e.1.2) (fun e _ ↦ relEntropy_nonneg 0 π π₀ e.2.ne)
      (mem_univ ⟨(i, j), hij⟩)
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h i j h'
  · rw [relEntropy_comm]
    exact h j i h'

/-- The logarithm of the likelihood decreases at least linearly with a bound `δ` for the changes of
the natural parameters, but for tiny changes. -/
theorem IsNearMax.exists_log_lik_sub_le {C : Set ℝ} {π₀ : Params 18} (h₀ : IsNearMax C π₀)
    {π : Params 18} (hρ : π.ρ ∈ C) (hα : ∑ i, π.α i = 0) (hβ : ∑ j with j ≠ 0, π.β j = 0) :
    ∃ δ, |π.ρ - π₀.ρ| ≤ δ ∧ (∀ i j, i ≠ j → |logOdds 0 π i j - logOdds 0 π₀ i j| ≤ δ) ∧
      Real.log (lik π) - Real.log (lik π₀) ≤ 1e-18 - 4.9e-12 * δ := by
  let f : Option (Fin 18 × Fin 18) → ℝ := fun o ↦ o.elim |π.ρ - π₀.ρ| fun e ↦
    if e.1 = e.2 then 0 else |logOdds 0 π e.1 e.2 - logOdds 0 π₀ e.1 e.2|
  obtain ⟨o, ho⟩ := Finite.exists_max f
  have h1 : |π.ρ - π₀.ρ| ≤ f o := ho none
  have h2 (i j : Fin 18) (hij : i ≠ j) : |logOdds 0 π i j - logOdds 0 π₀ i j| ≤ f o := by
    simpa [f, hij] using ho (some (i, j))
  refine ⟨f o, h1, h2, ?_⟩
  obtain ⟨h3, h4, -, -⟩ := abs_params_sub_le hα h₀.sum_α hβ h₀.sum_β h2
  have hδ : 0 ≤ f o := (abs_nonneg _).trans h1
  -- the relative entropies
  have h5 : 1e-9 * (1 / 200) * f o - 1e-9 ^ 2 ≤
      ∑ i, ∑ j with i < j, relEntropy 0 π π₀ i j := by
    have h6 : 0 ≤ ∑ i, ∑ j with i < j, relEntropy 0 π π₀ i j :=
      sum_nonneg fun i _ ↦ sum_nonneg fun j hj ↦
        relEntropy_nonneg 0 π π₀ ((mem_filter_univ _).1 hj).ne
    rcases hδ.eq_or_lt with h7 | h7
    · rw [← h7]
      norm_num
      linarith
    match o, h7 with
    | none, h7 =>
      have h8 := h₀.rho _ hρ (sub_ne_zero.1 (abs_pos.1 h7))
      have h9 := h₀.cells 1 2 (by decide) (by decide)
      exact (mul_abs_rho_sub_le 0 π π₀ (i := 1) (j := 2) (by decide) (by norm_num) (by norm_num)
        (by norm_num) h8.2 h9.1 (h₀.cells 2 1 (by decide) (by decide)).1 h9.2).trans
          (relEntropy_le_sum π π₀ (by decide))
    | some (i, j), h7 =>
      have hij : i ≠ j := by
        rintro rfl
        simp [f] at h7
      have hj : j ≠ 0 := by
        rintro rfl
        simp [f, logOdds] at h7
      have h9 := h₀.cells i j hij hj
      simp only [f, Option.elim, ite_eq_right hij]
      exact (mul_abs_logOdds_sub_le 0 π π₀ hij (by norm_num) (by norm_num) (by norm_num) h9.1
        h9.2).trans (relEntropy_le_sum π π₀ hij)
  -- the linear terms
  have h6 : (π.ρ - π₀.ρ) * (mutuals sampson - ∑ i, ∑ j with i < j, (limitTables 0 π₀).m i j) ≤
      1e-15 * f o := by
    rcases eq_or_ne π.ρ π₀.ρ with h | h
    · rw [h, sub_self, zero_mul]
      positivity
    · refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul (h₀.rho _ hρ h).1 h1 (abs_nonneg _) (by norm_num)
  set E : Fin 18 → Fin 18 → ℝ := fun i j ↦
    entry sampson i j - ((limitTables 0 π₀).m i j + (limitTables 0 π₀).a i j) with hE
  have hE0 (i : Fin 18) : E i 0 = 0 := by
    have h : entry sampson i 0 = 0 := by
      revert i
      decide +kernel
    simp [hE, h, limitTables, odds]
  have h7 : ∑ i, ∑ j, (logOdds 0 π i j - logOdds 0 π₀ i j) * E i j =
      ∑ i, (π.θ + π.α i - (π₀.θ + π₀.α i)) * ∑ j, E i j +
        ∑ j, (if j = 0 then 0 else π.β j - π₀.β j) * ∑ i, E i j := by
    simp only [mul_sum]
    rw [sum_comm (f := fun j i ↦ (if j = 0 then 0 else π.β j - π₀.β j) * E i j), ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj
    · simp [hE0]
    · simp only [logOdds, ite_eq_right hj]
      ring
  have h8 : ∑ i, (π.θ + π.α i - (π₀.θ + π₀.α i)) * ∑ j, E i j ≤ 18 * (3 * f o * 1e-15) := by
    refine (sum_le_sum fun i _ ↦ (le_abs_self _).trans ?_).trans
      (sum_const (3 * f o * 1e-15)).le |>.trans (by simp)
    rw [abs_mul]
    exact mul_le_mul (h4 i) (h₀.row i) (abs_nonneg _) (by positivity)
  have h9 : ∑ j, (if j = 0 then 0 else π.β j - π₀.β j) * ∑ i, E i j ≤ 18 * (2 * f o * 1e-15) := by
    refine (sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_).trans
      (sum_const (2 * f o * 1e-15)).le |>.trans (by simp)
    rw [abs_mul]
    refine mul_le_mul ?_ (h₀.col j) (abs_nonneg _) (by positivity)
    split_ifs with hj
    · simpa using hδ
    · exact h3 j hj
  rw [lik, lik, log_dyadProb_sub inDegree_sampson_zero, h7]
  norm_num at h5 h6 h8 h9 ⊢
  linarith

/-- Parameters with at least the likelihood of the member are close to its parameters, and exceed
its likelihood by a negligible factor. -/
theorem IsNearMax.near {C : Set ℝ} {π₀ : Params 18} (h₀ : IsNearMax C π₀) {π : Params 18}
    (hρ : π.ρ ∈ C) (hα : ∑ i, π.α i = 0) (hβ : ∑ j with j ≠ 0, π.β j = 0) (h : lik π₀ ≤ lik π) :
    |π.ρ - π₀.ρ| ≤ 1e-6 ∧ (∀ i j, i ≠ j → |logOdds 0 π i j - logOdds 0 π₀ i j| ≤ 1e-6) ∧
      Real.log (lik π) - Real.log (lik π₀) ≤ 1e-18 := by
  obtain ⟨δ, h1, h2, h3⟩ := h₀.exists_log_lik_sub_le hρ hα hβ
  have h4 := Real.log_le_log (lik_pos π₀) h
  have h5 : 0 ≤ δ := (abs_nonneg _).trans h1
  have h6 : δ ≤ 1e-6 := by
    norm_num at h3 ⊢
    linarith
  refine ⟨h1.trans h6, fun i j hij ↦ (h2 i j hij).trans h6, h3.trans ?_⟩
  linarith

/-- The space of the parameters `(ρ, θ, {α_i}, {β_j})`. -/
private abbrev Space : Type := ℝ × ℝ × (Fin 18 → ℝ) × (Fin 18 → ℝ)

/-- The likelihood is a continuous function of the parameters. -/
private lemma continuous_lik : Continuous fun p : Space ↦ lik ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by
  have ho (i j : Fin 18) :
      Continuous fun p : Space ↦ odds 0 ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ i j := by
    unfold odds
    split_ifs
    · exact continuous_const
    · fun_prop
  have hk (i j : Fin 18) :
      Continuous fun p : Space ↦ limitKappa 0 ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ i j := by
    have h1 := ho i j
    have h2 := ho j i
    unfold limitKappa
    fun_prop
  refine continuous_iff_continuousAt.2 fun p ↦ tendsto_dyadProb (fun i j ↦ ?_) sampson
  have hne (p : Space) := (limitKappa_pos 0 ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ i j).ne'
  have h1 := ho i j
  have h2 := ho j i
  have h3 := hk i j
  simp only [limitTables]
  split_ifs
  · simp
  · refine ⟨Continuous.tendsto ?_ p, Continuous.tendsto ?_ p, Continuous.tendsto ?_ p⟩
    · exact Continuous.div (by fun_prop) h3 hne
    · exact h1.div h3 hne
    · exact continuous_const.div h3 hne

/-- The parameters with the constraints of p. 47 at a distance at most 1 from `π₀`. -/
private def nearby (C : Set ℝ) (π₀ : Params 18) : Set Space :=
  Metric.closedBall (π₀.ρ, π₀.θ, π₀.α, π₀.β) 1 ∩
    {p | p.1 ∈ C ∧ ∑ i, p.2.2.1 i = 0 ∧ ∑ j with j ≠ 0, p.2.2.2 j = 0}

private lemma isCompact_nearby {C : Set ℝ} (hC : IsClosed C) (π₀ : Params 18) :
    IsCompact (nearby C π₀) := by
  refine (isCompact_closedBall _ _).inter_right ?_
  refine (hC.preimage continuous_fst).inter ((isClosed_eq ?_ ?_).inter (isClosed_eq ?_ ?_)) <;>
    fun_prop

private lemma mem_nearby {C : Set ℝ} {π π₀ : Params 18} :
    ((π.ρ, π.θ, π.α, π.β) : Space) ∈ nearby C π₀ ↔ (|π.ρ - π₀.ρ| ≤ 1 ∧ |π.θ - π₀.θ| ≤ 1 ∧
      (∀ i, |π.α i - π₀.α i| ≤ 1) ∧ ∀ j, |π.β j - π₀.β j| ≤ 1) ∧
        π.ρ ∈ C ∧ ∑ i, π.α i = 0 ∧ ∑ j with j ≠ 0, π.β j = 0 := by
  simp only [nearby, Set.mem_inter_iff, Metric.mem_closedBall, Prod.dist_eq, max_le_iff,
    Real.dist_eq, dist_pi_le_iff zero_le_one, Set.mem_ofPred_eq]

/-- The likelihood has a maximum, at parameters with the constraints of p. 47. -/
theorem IsNearMax.exists_isMax {C : Set ℝ} (hC : IsClosed C) {π₀ : Params 18}
    (h₀ : IsNearMax C π₀) : ∃ π : Params 18, π.ρ ∈ C ∧ ∑ i, π.α i = 0 ∧
      ∑ j with j ≠ 0, π.β j = 0 ∧ ∀ π' : Params 18, π'.ρ ∈ C → lik π' ≤ lik π := by
  have hp₀ : ((π₀.ρ, π₀.θ, π₀.α, π₀.β) : Space) ∈ nearby C π₀ :=
    mem_nearby.2 ⟨by simp, h₀.rho_mem, h₀.sum_α, h₀.sum_β⟩
  obtain ⟨p, hp, hmax⟩ :=
    (isCompact_nearby hC π₀).exists_isMaxOn ⟨_, hp₀⟩ continuous_lik.continuousOn
  obtain ⟨π₁, rfl⟩ : ∃ π₁ : Params 18, p = (π₁.ρ, π₁.θ, π₁.α, π₁.β) :=
    ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, rfl⟩
  have hmax' (π : Params 18) (hπ : ((π.ρ, π.θ, π.α, π.β) : Space) ∈ nearby C π₀) :
      lik π ≤ lik π₁ := by
    have h := isMaxOn_iff.1 hmax (π.ρ, π.θ, π.α, π.β) hπ
    dsimp only at h
    exact h
  obtain ⟨-, hp1, hp2, hp3⟩ := mem_nearby.1 hp
  refine ⟨π₁, hp1, hp2, hp3, fun π' hπ' ↦ ?_⟩
  obtain ⟨π, hρ, hα, hβ, hz, ht⟩ := exists_normalized π'
  have h2 : lik π' = lik π := by rw [lik, lik, ht]
  rw [h2]
  rcases le_total (lik π) (lik π₀) with h | h
  · exact h.trans (hmax' π₀ hp₀)
  obtain ⟨h3, h4, -⟩ := h₀.near (hρ ▸ hπ') hα hβ h
  obtain ⟨h6, -, h7, h8⟩ := abs_params_sub_le hα h₀.sum_α hβ h₀.sum_β h4
  refine hmax' π (mem_nearby.2 ⟨⟨h3.trans (by norm_num), h7.trans (by norm_num),
    fun i ↦ (h8 i).trans (by norm_num), fun j ↦ ?_⟩, hρ ▸ hπ', hα, hβ⟩)
  rcases eq_or_ne j 0 with rfl | hj
  · simp [hz, h₀.β_zero]
  · exact (h6 j hj).trans (by norm_num)

/-- A small change of the natural parameters is a small change of the probability of a tie. -/
theorem abs_tie_sub_tie_le {π π₀ : Params 18} (hρ : |π.ρ - π₀.ρ| ≤ 1e-6)
    (hθ : ∀ i j, i ≠ j → |logOdds 0 π i j - logOdds 0 π₀ i j| ≤ 1e-6) (i j : Fin 18) :
    |(limitTables 0 π).m i j + (limitTables 0 π).a i j -
      ((limitTables 0 π₀).m i j + (limitTables 0 π₀).a i j)| ≤ 1e-5 := by
  rcases eq_or_ne i j with rfl | hij
  · norm_num [limitTables]
  -- the bound in terms of the ratio of the odds
  have key {N N₀ Q Q₀ K : ℝ} (hN : 0 ≤ N) (hN₀ : 0 ≤ N₀) (hQ : 0 < Q) (hQ₀ : 0 < Q₀) (hK : 1 ≤ K)
      (h1 : N * Q₀ ≤ K * (N₀ * Q)) (h2 : N₀ * Q ≤ K * (N * Q₀)) :
      |N / (N + Q) - N₀ / (N₀ + Q₀)| ≤ K - 1 := by
    have h3 : 0 < (N + Q) * (N₀ + Q₀) := by positivity
    have h4 : N * (N₀ + Q₀) - (N + Q) * N₀ = N * Q₀ - N₀ * Q := by ring
    have h5 : N * Q₀ ≤ (N + Q) * (N₀ + Q₀) := by
      have : 0 ≤ N * N₀ + Q * N₀ + Q * Q₀ := by positivity
      linarith
    have h6 : N₀ * Q ≤ (N + Q) * (N₀ + Q₀) := by
      have : 0 ≤ N * N₀ + N * Q₀ + Q * Q₀ := by positivity
      linarith
    have h7 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 hK)
    have h8 := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hK)
    rw [div_sub_div _ _ (by positivity) (by positivity), h4, abs_div, abs_of_pos h3,
      div_le_iff₀ h3, abs_le]
    constructor <;> linarith
  -- the odds of the ties
  have hc : 1 ≤ Real.exp 1e-6 := Real.one_le_exp (by norm_num)
  have ho (i j : Fin 18) (hij : i ≠ j) :
      odds 0 π i j ≤ Real.exp 1e-6 * odds 0 π₀ i j ∧
        odds 0 π₀ i j ≤ Real.exp 1e-6 * odds 0 π i j := by
    have h1 := abs_le.1 (hθ i j hij)
    unfold odds
    unfold logOdds at h1
    split_ifs at h1 ⊢
    · simp
    · rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
      constructor <;> linarith
  have hr : Real.exp π.ρ ≤ Real.exp 1e-6 * Real.exp π₀.ρ ∧
      Real.exp π₀.ρ ≤ Real.exp 1e-6 * Real.exp π.ρ := by
    have h1 := abs_le.1 hρ
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> linarith
  have e (π : Params 18) : (limitTables 0 π).m i j + (limitTables 0 π).a i j =
      (odds 0 π i j + Real.exp π.ρ * (odds 0 π i j * odds 0 π j i)) /
        (odds 0 π i j + Real.exp π.ρ * (odds 0 π i j * odds 0 π j i) + (1 + odds 0 π j i)) := by
    simp only [limitTables, ite_eq_right hij, ← add_div, limitKappa]
    congr 1 <;> ring
  have p1 := odds_nonneg 0 π i j
  have p2 := odds_nonneg 0 π j i
  have p3 := odds_nonneg 0 π₀ i j
  have p4 := odds_nonneg 0 π₀ j i
  -- one direction of the comparison of the odds
  have side {c o o' r u u' r' : ℝ} (hc : 1 ≤ c) (ho : 0 ≤ o) (ho' : 0 ≤ o') (hr : 0 ≤ r)
      (hu : 0 ≤ u) (hu' : 0 ≤ u') (hr' : 0 ≤ r') (h1 : o ≤ c * u) (h2 : o' ≤ c * u')
      (h3 : r ≤ c * r') (h4 : u' ≤ c * o') :
      (o + r * (o * o')) * (1 + u') ≤ c ^ 4 * ((u + r' * (u * u')) * (1 + o')) := by
    have h5 : o + r * (o * o') ≤ c ^ 3 * (u + r' * (u * u')) := by
      have h6 : r * (o * o') ≤ c * r' * (c * u * (c * u')) := by gcongr
      have h7 : c * u ≤ c ^ 3 * u := by
        gcongr
        exact le_self_pow₀ hc (by norm_num)
      linarith
    have h8 : 1 + u' ≤ c * (1 + o') := by linarith
    calc (o + r * (o * o')) * (1 + u') ≤ c ^ 3 * (u + r' * (u * u')) * (c * (1 + o')) := by gcongr
      _ = _ := by ring
  rw [e π, e π₀]
  refine (key (K := Real.exp 1e-6 ^ 4) (by positivity) (by positivity) (by positivity)
    (by positivity) (one_le_pow₀ hc) ?_ ?_).trans ?_
  · exact side hc p1 p2 (Real.exp_pos _).le p3 p4 (Real.exp_pos _).le (ho i j hij).1
      (ho j i hij.symm).1 hr.1 (ho j i hij.symm).2
  · exact side hc p3 p4 (Real.exp_pos _).le p1 p2 (Real.exp_pos _).le (ho i j hij).2
      (ho j i hij.symm).2 hr.2 (ho j i hij.symm).1
  · have h1 := Real.exp_bound' (x := 1e-6) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    have h2 : Real.exp 1e-6 ≤ 1.000002 := h1.trans (by norm_num [sum_range_succ, Nat.factorial])
    have h3 : Real.exp 1e-6 ^ 4 ≤ 1.000002 ^ 4 := by gcongr
    refine (sub_le_sub_right h3 1).trans ?_
    norm_num

/-! ### The members of the certificate -/

section Odds

variable (a b : Fin 18 → ℕ) (R : ℕ)

/-- The mean of the logarithms of the factors of the rows. -/
noncomputable def meanRow : ℝ := (∑ i, Real.log (a i / 10 ^ 18)) / 18

/-- The mean of the logarithms of the factors of the columns, but for the first. -/
noncomputable def meanCol : ℝ := (∑ j with j ≠ 0, Real.log (b j / 10 ^ 18)) / 17

/-- The parameters with `exp (θ + α_i + β_j) = a_i b_j`, `exp ρ = R` and the constraints of p. 47,
for `a`, `b` and `R` in units of `10⁻¹⁸`. -/
noncomputable def params : Params 18 where
  ρ := Real.log (R / 10 ^ 18)
  θ := meanRow a + meanCol b
  α i := Real.log (a i / 10 ^ 18) - meanRow a
  β j := if j = 0 then 0 else Real.log (b j / 10 ^ 18) - meanCol b

variable {a b R} (h : IsNearFit a b R) (hR : 0 < R)

include h

private lemma odds_params (i j : Fin 18) :
    odds 0 (params a b R) i j = tieWeight a b i j / 10 ^ 90 := by
  obtain ⟨-, -, -, ha, hb0, hb⟩ := h
  rcases eq_or_ne j 0 with rfl | hj
  · simp [odds, tieWeight, hb0]
  · have h1 : (0 : ℝ) < a i := Nat.cast_pos.2 (ha i)
    have h2 : (0 : ℝ) < b j := Nat.cast_pos.2 (hb j hj)
    have h3 : (params a b R).θ + (params a b R).α i + (params a b R).β j =
        Real.log (a i / 10 ^ 18) + Real.log (b j / 10 ^ 18) := by
      simp only [params, ite_eq_right hj]
      ring
    rw [odds, ite_eq_right hj, h3, Real.exp_add, Real.exp_log (by positivity),
      Real.exp_log (by positivity), tieWeight]
    push_cast
    ring

include hR

private lemma mutual_params (i j : Fin 18) :
    Real.exp (params a b R).ρ * (odds 0 (params a b R) i j * odds 0 (params a b R) j i) =
      mutualWeight a b R i j / 10 ^ 90 := by
  have h1 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  rw [odds_params h, odds_params h, params, Real.exp_log (by positivity), tieWeight, tieWeight,
    mutualWeight]
  push_cast
  ring

private lemma limitKappa_params (i j : Fin 18) :
    limitKappa 0 (params a b R) i j = totalWeight a b R i j / 10 ^ 90 := by
  rw [limitKappa, mutual_params h hR, odds_params h, odds_params h, totalWeight]
  push_cast
  ring

/-- The probabilities of the values of the dyads. -/
theorem limitTables_params {i j : Fin 18} (hij : i ≠ j) :
    (limitTables 0 (params a b R)).m i j = mutualWeight a b R i j / totalWeight a b R i j ∧
      (limitTables 0 (params a b R)).a i j = tieWeight a b i j / totalWeight a b R i j ∧
      (limitTables 0 (params a b R)).n i j = 10 ^ 90 / totalWeight a b R i j := by
  have h1 : (0 : ℝ) < 10 ^ 90 := by positivity
  have h2 := mutual_params h hR i j
  rw [odds_params h, odds_params h] at h2
  simp only [limitTables, ite_eq_right hij, h2, limitKappa_params h hR,
    odds_params h, div_div_div_cancel_right₀ h1.ne', one_div_div, true_and]

omit h hR in
private lemma totalWeight_pos (i j : Fin 18) : 0 < totalWeight a b R i j := by
  unfold totalWeight
  positivity

omit h hR in
private lemma abs_div_sub_le (m n : ℕ) :
    |(m / n : ℝ) - (10 ^ 20 * m / n : ℕ) / 10 ^ 20| ≤ 1 / 10 ^ 20 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : ((10 ^ 20 * m / n : ℕ) : ℝ) ≤ 10 ^ 20 * (m / n) := by
    refine Nat.cast_div_le.trans (le_of_eq ?_)
    push_cast
    ring
  have h2 : (10 ^ 20 * (m / n) : ℝ) ≤ (10 ^ 20 * m / n : ℕ) + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm _ (n : ℝ)]
    exact_mod_cast (Nat.lt_mul_div_succ (10 ^ 20 * m) hn).le
  rw [abs_le]
  constructor <;> linarith

/-- The probability of a tie, to within `10⁻²⁰`. -/
theorem abs_tie_sub_le (i j : Fin 18) :
    |(limitTables 0 (params a b R)).m i j + (limitTables 0 (params a b R)).a i j -
      tieTable a b R i j / 10 ^ 20| ≤ 1 / 10 ^ 20 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [limitTables, tieTable]
  · obtain ⟨h1, h2, -⟩ := limitTables_params h hR hij
    rw [h1, h2, tieTable, ite_eq_right hij, ← add_div, add_comm]
    exact_mod_cast abs_div_sub_le (tieWeight a b i j + mutualWeight a b R i j)
      (totalWeight a b R i j)

/-- The likelihood of Sampson's data. -/
theorem lik_params : lik (params a b R) = dataWeight a b R / weightTotal a b R := by
  rw [lik, dyadProb_eq_prod, dataWeight, weightTotal]
  push_cast
  simp only [← prod_div_distrib]
  refine Fintype.prod_lt_congr fun i j hij ↦ ?_
  obtain ⟨h1, h2, h3⟩ := limitTables_params h hR hij.ne
  obtain ⟨-, h4, -⟩ := limitTables_params h hR hij.ne'
  have h5 : totalWeight a b R j i = totalWeight a b R i j := by
    unfold totalWeight mutualWeight
    ring
  rw [h5] at h4
  cases sampson.1 i j <;> cases sampson.1 j i <;>
    simp only [Tables.cell, valueWeight, h1, h2, h3, h4]
  norm_num

/-- The member nearly satisfies the likelihood equations. -/
theorem isNearMax_params {C : Set ℝ} (hC : (params a b R).ρ ∈ C)
    (hrho : ∀ ρ ∈ C, ρ ≠ (params a b R).ρ →
      |mutuals sampson - ∑ i, ∑ j with i < j, (limitTables 0 (params a b R)).m i j| ≤ 1e-15 ∧
        1 / 200 ≤ (limitTables 0 (params a b R)).m 1 2) : IsNearMax C (params a b R) := by
  have hcard : #{j : Fin 18 | j ≠ 0} = 17 := by decide
  -- the sum of the errors of the probabilities of eighteen ties
  have key (f : Fin 18 → ℝ) (e : Fin 18 → ℕ) (T : Fin 18 → ℕ) (d : ℕ) (hd : ∑ k, e k = d)
      (h1 : ∀ k, |f k - T k / 10 ^ 20| ≤ 1 / 10 ^ 20) (h2 : 10 ^ 20 * d ≤ ∑ k, T k + 9 * 10 ^ 4)
      (h3 : ∑ k, T k ≤ 10 ^ 20 * d + 9 * 10 ^ 4) : |∑ k, ((e k : ℝ) - f k)| ≤ 1e-15 := by
    have h4 : |∑ k, (f k - T k / 10 ^ 20)| ≤ 18 * (1 / 10 ^ 20) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ ↦ h1 k).trans ?_)
      simp
    have h2' : (10 ^ 20 * d : ℝ) ≤ ∑ k, (T k : ℝ) + 9 * 10 ^ 4 := by exact_mod_cast h2
    have h3' : ∑ k, (T k : ℝ) ≤ 10 ^ 20 * d + 9 * 10 ^ 4 := by exact_mod_cast h3
    have h5 : ∑ k, (e k : ℝ) = d := by exact_mod_cast hd
    rw [sum_sub_distrib, ← sum_div] at h4
    rw [sum_sub_distrib, h5]
    rw [abs_le] at h4 ⊢
    norm_num at h4 h2' h3' ⊢
    constructor <;> linarith
  refine ⟨hC, ?_, ?_, rfl, fun i ↦ ?_, fun j ↦ ?_, fun i j hij hj ↦ ?_, hrho⟩
  · simp only [params, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      meanRow]
    push_cast
    ring
  · have h1 : ∀ j ∈ ({j | j ≠ 0} : Finset (Fin 18)),
        (params a b R).β j = Real.log (b j / 10 ^ 18) - meanCol b :=
      fun j hj ↦ ite_eq_right (by simpa using hj)
    rw [sum_congr rfl h1, sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, meanCol]
    push_cast
    ring
  · exact key _ (fun j ↦ entry sampson i j) (fun j ↦ tieTable a b R i j) _ rfl
      (fun j ↦ abs_tie_sub_le h hR i j) (h.1 i).1 (h.1 i).2
  · exact key _ (fun i ↦ entry sampson i j) (fun i ↦ tieTable a b R i j) _ rfl
      (fun i ↦ abs_tie_sub_le h hR i j) (h.2.1 j).1 (h.2.1 j).2
  · obtain ⟨-, h1, h2⟩ := limitTables_params h hR hij
    obtain ⟨h3, h4⟩ := h.2.2.1 i j hij hj
    have h5 : (0 : ℝ) < totalWeight a b R i j := Nat.cast_pos.2 (totalWeight_pos i j)
    have h3' : (totalWeight a b R i j : ℝ) ≤ 200 * tieWeight a b i j := by exact_mod_cast h3
    have h4' : (totalWeight a b R i j : ℝ) ≤ 200 * 10 ^ 90 := by exact_mod_cast h4
    rw [h1, h2, div_le_div_iff₀ (by norm_num) h5, div_le_div_iff₀ (by norm_num) h5]
    constructor <;> linarith

end Odds

/-- The parameters of the member with `ρ` free. -/
noncomputable def freeParams : Params 18 := params outOdds inOdds oddsRatio

/-- The parameters of the member with `ρ = 0`. -/
noncomputable def zeroParams : Params 18 := params outOddsZero inOddsZero (10 ^ 18)

theorem isNearMax_freeParams : IsNearMax Set.univ freeParams := by
  have hR : 0 < oddsRatio := by decide +kernel
  refine isNearMax_params isNearFit hR (Set.mem_univ _) fun _ _ _ ↦ ⟨?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := sum_mutualTable
    have h3 : |∑ i, ∑ j with i < j, ((limitTables 0 freeParams).m i j -
        mutualTable outOdds inOdds oddsRatio i j / 10 ^ 20)| ≤ 153 * (1 / 10 ^ 20) := by
      have hcard : ∑ i : Fin 18, ∑ j : Fin 18 with i < j, (1 / 10 ^ 20 : ℝ) =
          153 * (1 / 10 ^ 20) := by
        have h : ∑ i : Fin 18, #{j : Fin 18 | i < j} = 153 := by decide +kernel
        simp only [sum_const, nsmul_eq_mul, ← sum_mul]
        congr 1
        exact_mod_cast h
      rw [← hcard]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_))
      rw [freeParams, (limitTables_params isNearFit hR ((mem_filter_univ _).1 hj).ne).1]
      exact abs_div_sub_le _ _
    have h1' : (15 * 10 ^ 20 : ℝ) ≤ ∑ i, ∑ j with i < j,
        (mutualTable outOdds inOdds oddsRatio i j : ℝ) + 9 * 10 ^ 4 := by exact_mod_cast h1
    have h2' : ∑ i, ∑ j with i < j, (mutualTable outOdds inOdds oddsRatio i j : ℝ) ≤
        15 * 10 ^ 20 + 9 * 10 ^ 4 := by exact_mod_cast h2
    have hM : (mutuals sampson : ℝ) = 15 := by
      have h : mutuals sampson = 15 := by decide +kernel
      exact_mod_cast h
    simp only [sum_sub_distrib, ← sum_div] at h3
    rw [hM]
    rw [abs_le] at h3 ⊢
    norm_num [freeParams] at h3 h1' h2' ⊢
    constructor <;> linarith
  · have h1 := sum_mutualTable.2.2
    have h2 : (0 : ℝ) < totalWeight outOdds inOdds oddsRatio 1 2 :=
      Nat.cast_pos.2 (totalWeight_pos 1 2)
    rw [(limitTables_params isNearFit hR (by decide)).1, div_le_div_iff₀ (by norm_num) h2, one_mul,
      mul_comm]
    exact_mod_cast h1

theorem rho_zeroParams : zeroParams.ρ = 0 := by
  norm_num [zeroParams, params]

theorem isNearMax_zeroParams : IsNearMax {0} zeroParams :=
  isNearMax_params isNearFit_zero (by positivity) rho_zeroParams
    fun _ h h' ↦ absurd (h.trans rho_zeroParams.symm) h'

end Holland1981.Certificate
