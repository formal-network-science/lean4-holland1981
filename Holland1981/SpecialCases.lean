module

public import Holland1981.P1
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Section 2.1: interpretation of the parameters, and Table 1

The distributions on `G` that result from setting some of the parameters of `p₁` to zero or from
letting `ρ` tend to `∞` or to `-∞`, and the limits of the degrees as `α_i` or `β_j` tends to `∞` or to
`-∞`. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory Filter Topology

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Ω → AdjMatrix g} {P : Measure Ω}

/-- The entries `X_ij`, `i ≠ j`, of the random adjacency matrix `X` are independent, with the
probabilities `P(X_ij = 1) = p_ij`. -/
structure HasTies (X : Ω → AdjMatrix g) (P : Measure Ω) (p : Fin g → Fin g → ℝ) : Prop where
  indep : iIndepFun (fun (e : {e : Fin g × Fin g // e.1 ≠ e.2}) ω ↦ (X ω).1 e.1.1 e.1.2) P
  prob : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = true} = p i j

/-- `log_e (p / (1 - p))`. -/
noncomputable def logit (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-! ### Independent entries -/

/-- `e^s / (1 + e^s)` is the logistic function. -/
private theorem exp_div_one_add_exp (s : ℝ) : Real.exp s / (1 + Real.exp s) = Real.sigmoid s := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp
  ring

/-- The logistic function is the inverse of the logit. -/
private theorem sigmoid_logit {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : Real.sigmoid (logit p) = p := by
  obtain ⟨h0, h1⟩ := hp
  have h2 : 0 < 1 - p := by linarith
  rw [← exp_div_one_add_exp, logit, Real.exp_log (by positivity)]
  field_simp
  ring

/-- For `ρ = 0` the probabilities of a dyad are products of the probabilities of its two entries. -/
private theorem cell_of_rho_zero (θ : ℝ) (α β : Fin g → ℝ) {i j : Fin g} (hij : i ≠ j)
    (k l : Bool) : (tables ⟨0, θ, α, β⟩).cell i j k l =
      (if k = true then Real.sigmoid (θ + α i + β j) else 1 - Real.sigmoid (θ + α i + β j)) *
        if l = true then Real.sigmoid (θ + α j + β i) else 1 - Real.sigmoid (θ + α j + β i) := by
  have h : 0 + 2 * θ + α i + α j + β i + β j = (θ + α i + β j) + (θ + α j + β i) := by ring
  have hk : kappa ⟨0, θ, α, β⟩ i j =
      (1 + Real.exp (θ + α i + β j)) * (1 + Real.exp (θ + α j + β i)) := by
    simp only [kappa]
    rw [h, Real.exp_add (θ + α i + β j)]
    ring
  cases k <;> cases l <;>
    simp only [Tables.cell, tables, ite_eq_right hij, ite_eq_right hij.symm, kappa_comm _ j i, hk,
      h, ← exp_div_one_add_exp, ite_true, Bool.false_eq_true, ite_false] <;>
    simp only [Real.exp_add] <;> field_simp <;> ring

/-- For `ρ = 0` the `p₁` distribution is a product over the entries of the adjacency matrix. -/
private theorem p1_of_rho_zero (θ : ℝ) (α β : Fin g → ℝ) (x : AdjMatrix g) :
    p1 ⟨0, θ, α, β⟩ x = ∏ i, ∏ j with j ≠ i, if x.1 i j = true then
      Real.sigmoid (θ + α i + β j) else 1 - Real.sigmoid (θ + α i + β j) := by
  rw [p1_eq_dyadProb, dyadProb_eq_prod, prod_ne_eq_prod_lt]
  exact prod_lt_congr fun i j hij ↦ cell_of_rho_zero θ α β hij.ne _ _

/-- For `ρ = 0` the probability that `X_ij = 1` is the logistic function of `θ + α_i + β_j`. -/
private theorem expect_entry_of_rho_zero (θ : ℝ) (α β : Fin g → ℝ) {i j : Fin g} (hij : i ≠ j) :
    expect ⟨0, θ, α, β⟩ (fun x ↦ (entry x i j : ℝ)) = Real.sigmoid (θ + α i + β j) := by
  have h1 := cell_of_rho_zero θ α β hij true true
  have h2 := cell_of_rho_zero θ α β hij true false
  simp only [Tables.cell, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  rw [expect_entry, h1, h2]
  ring

/-- The product over the ordered pairs of distinct nodes, as a product over a type of pairs. -/
private theorem prod_ne_eq_prod_subtype (f : Fin g → Fin g → ℝ) :
    ∏ i, ∏ j with j ≠ i, f i j = ∏ e : {e : Fin g × Fin g // e.1 ≠ e.2}, f e.1.1 e.1.2 := by
  rw [← prod_subtype (univ.filter fun e : Fin g × Fin g ↦ e.1 ≠ e.2) (by simp)
    fun e : Fin g × Fin g ↦ f e.1 e.2, prod_filter, Fintype.prod_prod_type]
  simp only [prod_filter, ne_comm]

/-- An adjacency matrix is given by its entries off the diagonal. -/
private theorem forall_entry_eq_iff (x y : AdjMatrix g) :
    (∀ e : {e : Fin g × Fin g // e.1 ≠ e.2}, x.1 e.1.1 e.1.2 = y.1 e.1.1 e.1.2) ↔ x = y := by
  refine ⟨fun h ↦ Subtype.ext (funext₂ fun i j ↦ ?_), fun h _ ↦ h ▸ rfl⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [x.2, y.2]
  · exact h ⟨(i, j), hij⟩

/-- An entry is 0 with probability `1 - p` when it is 1 with probability `p`. -/
private theorem prob_entry_eq [IsProbabilityMeasure P] (hX : Measurable X) {i j : Fin g} {p : ℝ}
    (h : P.real {ω | (X ω).1 i j = true} = p) (k : Bool) :
    P.real {ω | (X ω).1 i j = k} = if k = true then p else 1 - p := by
  cases k
  · have h1 : {ω | (X ω).1 i j = false} = {ω | (X ω).1 i j = true}ᶜ := by
      ext ω
      simp
    have h2 : MeasurableSet {ω | (X ω).1 i j = true} :=
      measurable_entry hX i j (measurableSet_singleton true)
    rw [h1, probReal_compl_eq_one_sub h2, h]
    simp
  · simpa using h

/-- The entries are independent with the probabilities `p_ij` if and only if the distribution is
`p₁` with `ρ = 0` and the logits `θ + α_i + β_j` of `p_ij`. -/
private theorem hasTies_iff_p1 [IsProbabilityMeasure P] (hX : Measurable X) {p : Fin g → Fin g → ℝ}
    (hp : ∀ i j, i ≠ j → p i j ∈ Set.Ioo 0 1) {θ : ℝ} {α β : Fin g → ℝ}
    (h : ∀ i j, i ≠ j → logit (p i j) = θ + α i + β j) :
    HasTies X P p ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, θ, α, β⟩ x := by
  have hs : ∀ i j, i ≠ j → Real.sigmoid (θ + α i + β j) = p i j := fun i j hij ↦ by
    rw [← h i j hij, sigmoid_logit (hp i j hij)]
  have hlaw : ∀ x, p1 ⟨0, θ, α, β⟩ x = ∏ e : {e : Fin g × Fin g // e.1 ≠ e.2},
      if x.1 e.1.1 e.1.2 = true then p e.1.1 e.1.2 else 1 - p e.1.1 e.1.2 := fun x ↦ by
    rw [p1_of_rho_zero, ← prod_ne_eq_prod_subtype fun i j ↦
      if x.1 i j = true then p i j else 1 - p i j]
    exact prod_ne_congr fun i j hij ↦ by rw [hs i j hij]
  have hindep := iIndepFun_iff_measureReal_eq_prod (P := P)
    fun e : {e : Fin g × Fin g // e.1 ≠ e.2} ↦ measurable_entry hX e.1.1 e.1.2
  constructor
  · intro hT x
    have h1 := hindep.1 hT.indep fun e ↦ x.1 e.1.1 e.1.2
    simp only [forall_entry_eq_iff] at h1
    rw [h1, hlaw]
    exact Fintype.prod_congr _ _ fun e ↦ prob_entry_eq hX (hT.prob _ _ e.2) _
  · intro hT
    have hprob : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = true} = p i j := by
      intro i j hij
      rw [measureReal_setOf_eq_sum hX fun x ↦ x.1 i j = true, ← hs i j hij,
        ← expect_entry_of_rho_zero θ α β hij, expect, sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hT]
      cases hx : x.1 i j <;> simp [entry, hx]
    refine ⟨hindep.2 fun b ↦ ?_, hprob⟩
    let x : AdjMatrix g := ⟨fun i j ↦ if h : i ≠ j then b ⟨(i, j), h⟩ else false, fun i ↦ by simp⟩
    have hx : ∀ e : {e : Fin g × Fin g // e.1 ≠ e.2}, x.1 e.1.1 e.1.2 = b e := fun e ↦ by
      simp only [x, dite_eq_left e.2]
    simp only [← hx, forall_entry_eq_iff]
    rw [hT, hlaw]
    exact Fintype.prod_congr _ _ fun e ↦ (prob_entry_eq hX (hprob _ _ e.2) _).symm

/-! ### The limits -/

/-- Markov's inequality: if a statistic `f ≥ 0` is at least 1 wherever `Q` fails, then `Q` holds
with probability at least `1 - E(f)`. -/
private theorem one_sub_expect_le (π : Params g) (Q : AdjMatrix g → Prop) [DecidablePred Q]
    {f : AdjMatrix g → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, ¬ Q x → 1 ≤ f x) :
    1 - expect π f ≤ ∑ x with Q x, p1 π x := by
  have h2 := sum_filter_add_sum_filter_not univ Q (p1 π)
  rw [sum_p1] at h2
  have h3 : ∑ x with ¬ Q x, p1 π x ≤ expect π f :=
    calc ∑ x with ¬ Q x, p1 π x ≤ ∑ x with ¬ Q x, p1 π x * f x :=
          sum_le_sum fun x hx ↦ le_mul_of_one_le_right (p1_pos π x).le (h1 x (by simpa using hx))
      _ ≤ expect π f := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun x _ _ ↦ mul_nonneg (p1_pos π x).le (h0 x)
  linarith

/-- The probability of an event is at most 1. -/
private theorem sum_filter_p1_le (π : Params g) (Q : AdjMatrix g → Prop) [DecidablePred Q] :
    ∑ x with Q x, p1 π x ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ ↦ (p1_pos π x).le).trans
    (sum_p1 π).le

/-- If the expected value of a statistic `f ≥ 0` that is at least 1 wherever `Q` fails tends to 0,
the probability of `Q` tends to 1. -/
private theorem tendsto_sum_p1 {l : Filter ℝ} {π : ℝ → Params g} (Q : AdjMatrix g → Prop)
    [DecidablePred Q] {f : AdjMatrix g → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, ¬ Q x → 1 ≤ f x)
    (h : Tendsto (fun s ↦ expect (π s) f) l (𝓝 0)) :
    Tendsto (fun s ↦ ∑ x with Q x, p1 (π s) x) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.const_sub 1)
    tendsto_const_nhds (fun s ↦ one_sub_expect_le (π s) Q h0 h1) fun s ↦ sum_filter_p1_le (π s) Q

/-- A sum of nonnegative terms over the pairs `i < j` is at least each of its terms. -/
private theorem le_sum_lt {f : Fin g → Fin g → ℝ} (h0 : ∀ i j, 0 ≤ f i j) {i j : Fin g}
    (hij : i < j) : f i j ≤ ∑ i, ∑ j with i < j, f i j :=
  (single_le_sum (f := fun j ↦ f i j) (fun j _ ↦ h0 i j) (by simpa using hij)).trans
    (single_le_sum (f := fun i ↦ ∑ j with i < j, f i j)
      (fun i _ ↦ sum_nonneg fun j _ ↦ h0 i j) (mem_univ i))

/-- A sum of nonnegative terms over the pairs of distinct nodes is at least each of its terms. -/
private theorem le_sum_ne {f : Fin g → Fin g → ℝ} (h0 : ∀ i j, 0 ≤ f i j) {i j : Fin g}
    (hij : i ≠ j) : f i j ≤ ∑ i, ∑ j with j ≠ i, f i j :=
  (single_le_sum (f := fun j ↦ f i j) (fun j _ ↦ h0 i j) (by simpa using hij.symm)).trans
    (single_le_sum (f := fun i ↦ ∑ j with j ≠ i, f i j)
      (fun i _ ↦ sum_nonneg fun j _ ↦ h0 i j) (mem_univ i))

/-- `X_{i+}` is at most `g - 1`. -/
private theorem outDegree_le (x : AdjMatrix g) (i : Fin g) : outDegree x i ≤ g - 1 := by
  have h : outDegree x i = ∑ j ∈ univ.erase i, entry x i j :=
    (sum_erase _ (by simp [entry, x.2])).symm
  rw [h]
  refine (sum_le_card_nsmul _ _ 1 fun j _ ↦ Bool.toNat_le _).trans ?_
  simp

/-- `X_{+j}` is at most `g - 1`. -/
private theorem inDegree_le (x : AdjMatrix g) (j : Fin g) : inDegree x j ≤ g - 1 := by
  have h : inDegree x j = ∑ i ∈ univ.erase j, entry x i j :=
    (sum_erase _ (by simp [entry, x.2])).symm
  rw [h]
  refine (sum_le_card_nsmul _ _ 1 fun j _ ↦ Bool.toNat_le _).trans ?_
  simp

/-- The expected value of `c - f`. -/
private theorem expect_const_sub (π : Params g) (c : ℝ) (f : AdjMatrix g → ℝ) :
    expect π (fun x ↦ c - f x) = c - expect π f := by
  simp only [expect, mul_sub, sum_sub_distrib, ← sum_mul, sum_p1, one_mul]

/-- `(p² + q²) / (1 + p² + q² + (r p q)²)` is at most `(p / q + q / p) / (2 r)`, since
`2 r p q ≤ 1 + (r p q)²`. -/
private theorem sq_add_sq_div_le {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (p ^ 2 + q ^ 2) / (1 + p ^ 2 + q ^ 2 + (r * p * q) ^ 2) ≤ (p / q + q / p) / 2 * r⁻¹ := by
  have h : (p / q + q / p) / 2 * r⁻¹ = (p ^ 2 + q ^ 2) / (2 * (r * p * q)) := by field_simp
  rw [h]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  nlinarith [sq_nonneg (r * p * q - 1), sq_nonneg p, sq_nonneg q]

/-- `a_ij + a_ji` is at most `cosh ((α_i + β_j - α_j - β_i) / 2) e^(-ρ / 2)`, whatever `θ` is. -/
private theorem asymmetric_le (ρ θ : ℝ) (α β : Fin g → ℝ) {i j : Fin g} (hij : i ≠ j) :
    (tables ⟨ρ, θ, α, β⟩).a i j + (tables ⟨ρ, θ, α, β⟩).a j i ≤
      Real.cosh ((α i + β j - α j - β i) / 2) * Real.exp (-(ρ / 2)) := by
  have hu : Real.exp (θ + α i + β j) = Real.exp ((θ + α i + β j) / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hv : Real.exp (θ + α j + β i) = Real.exp ((θ + α j + β i) / 2) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hr : Real.exp (ρ + 2 * θ + α i + α j + β i + β j) = (Real.exp (ρ / 2) *
      Real.exp ((θ + α i + β j) / 2) * Real.exp ((θ + α j + β i) / 2)) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hc : Real.cosh ((α i + β j - α j - β i) / 2) =
      (Real.exp ((θ + α i + β j) / 2) / Real.exp ((θ + α j + β i) / 2) +
        Real.exp ((θ + α j + β i) / 2) / Real.exp ((θ + α i + β j) / 2)) / 2 := by
    rw [Real.cosh_eq, ← Real.exp_sub, ← Real.exp_sub]
    congr 3 <;> ring
  simp only [tables, ite_eq_right hij, ite_eq_right hij.symm, kappa_comm _ j i]
  rw [← add_div, hc, Real.exp_neg, kappa, hu, hv, hr]
  exact sq_add_sq_div_le (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)

/-- `(A s + 2 B s²) / (1 + A s + B s²)` increases strictly with `s > 0`. -/
private theorem ties_lt {A B s s' : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (h : s < s') :
    (A * s + 2 * (B * s ^ 2)) / (1 + A * s + B * s ^ 2) <
      (A * s' + 2 * (B * s' ^ 2)) / (1 + A * s' + B * s' ^ 2) := by
  have hs' : 0 < s' := hs.trans h
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos]
  have h1 : (A * s' + 2 * (B * s' ^ 2)) * (1 + A * s + B * s ^ 2) -
      (A * s + 2 * (B * s ^ 2)) * (1 + A * s' + B * s' ^ 2) =
        (s' - s) * (A + 2 * B * (s + s') + A * B * (s * s')) := by ring
  rw [h1]
  exact mul_pos (sub_pos.2 h) (by positivity)

/-- The expected number of edges in a dyad increases strictly with `θ`. -/
private theorem expect_ties_dyad_strictMono (ρ : ℝ) (α β : Fin g → ℝ) {i j : Fin g}
    (hij : i ≠ j) : StrictMono fun θ ↦
      (tables ⟨ρ, θ, α, β⟩).m i j + (tables ⟨ρ, θ, α, β⟩).a i j +
        ((tables ⟨ρ, θ, α, β⟩).m j i + (tables ⟨ρ, θ, α, β⟩).a j i) := by
  have h : ∀ θ, (tables ⟨ρ, θ, α, β⟩).m i j + (tables ⟨ρ, θ, α, β⟩).a i j +
      ((tables ⟨ρ, θ, α, β⟩).m j i + (tables ⟨ρ, θ, α, β⟩).a j i) =
      ((Real.exp (α i + β j) + Real.exp (α j + β i)) * Real.exp θ +
          2 * (Real.exp (ρ + α i + α j + β i + β j) * Real.exp θ ^ 2)) /
        (1 + (Real.exp (α i + β j) + Real.exp (α j + β i)) * Real.exp θ +
          Real.exp (ρ + α i + α j + β i + β j) * Real.exp θ ^ 2) := by
    intro θ
    have h1 : Real.exp (θ + α i + β j) = Real.exp (α i + β j) * Real.exp θ := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (θ + α j + β i) = Real.exp (α j + β i) * Real.exp θ := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (ρ + 2 * θ + α i + α j + β i + β j) =
        Real.exp (ρ + α i + α j + β i + β j) * Real.exp θ ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [← (isDyadLaw_tables ⟨ρ, θ, α, β⟩).m_comm i j]
    simp only [tables, ite_eq_right hij, ite_eq_right hij.symm, kappa_comm _ j i]
    simp only [kappa, h1, h2, h3, ← add_div]
    congr 1 <;> ring
  intro θ θ' hθ
  simp only [h]
  exact ties_lt (by positivity) (by positivity) (Real.exp_pos θ) (Real.exp_lt_exp.2 hθ)

/-- `k_ij` tends to infinity with `ρ`. -/
private theorem tendsto_kappa_atTop (θ : ℝ) (α β : Fin g → ℝ) (i j : Fin g) :
    Tendsto (fun ρ ↦ kappa ⟨ρ, θ, α, β⟩ i j) atTop atTop := by
  refine tendsto_atTop_mono (fun ρ ↦ ?_) (Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right _ (2 * θ + α i + α j + β i + β j) tendsto_id))
  have h : ρ + (2 * θ + α i + α j + β i + β j) = ρ + 2 * θ + α i + α j + β i + β j := by ring
  simp only [Function.comp_apply, id, h, kappa]
  exact le_add_of_nonneg_left (by positivity)

/-- `e^(-ρ / 2)` tends to 0 as `ρ` tends to infinity. -/
private theorem tendsto_exp_neg_half :
    Tendsto (fun ρ : ℝ ↦ Real.exp (-(ρ / 2))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)

/-- For `ρ = β_j = 0` the expected out-degree of node `i` is `(g - 1) p_i`. -/
private theorem expect_outDegree_of_rho_zero (θ : ℝ) (α : Fin g → ℝ) (i : Fin g) :
    expect ⟨0, θ, α, 0⟩ (fun x ↦ (outDegree x i : ℝ)) = (g - 1) * Real.sigmoid (θ + α i) := by
  have h1 : ∀ x : AdjMatrix g, (outDegree x i : ℝ) = ∑ j ∈ univ.erase i, (entry x i j : ℝ) :=
    fun x ↦ by rw [sum_erase _ (by simp [entry, x.2]), outDegree, Nat.cast_sum]
  simp only [h1]
  rw [expect_sum, sum_congr rfl fun j hj ↦
    expect_entry_of_rho_zero θ α 0 (ne_of_mem_erase hj).symm]
  simp [Nat.cast_pred i.pos]

/-- For `ρ = α_i = 0` the expected in-degree of node `j` is `(g - 1) p_j`. -/
private theorem expect_inDegree_of_rho_zero (θ : ℝ) (β : Fin g → ℝ) (j : Fin g) :
    expect ⟨0, θ, 0, β⟩ (fun x ↦ (inDegree x j : ℝ)) = (g - 1) * Real.sigmoid (θ + β j) := by
  have h1 : ∀ x : AdjMatrix g, (inDegree x j : ℝ) = ∑ i ∈ univ.erase j, (entry x i j : ℝ) :=
    fun x ↦ by rw [sum_erase _ (by simp [entry, x.2]), inDegree, Nat.cast_sum]
  simp only [h1]
  rw [expect_sum, sum_congr rfl fun i hi ↦ expect_entry_of_rho_zero θ 0 β (ne_of_mem_erase hi)]
  simp [Nat.cast_pred j.pos]

/-- `(g - 1) p` tends to 0 as the logit `θ + s` of `p` tends to `-∞`. -/
private theorem tendsto_mul_sigmoid_atBot (c θ : ℝ) :
    Tendsto (fun s ↦ c * Real.sigmoid (θ + s)) atBot (𝓝 0) := by
  simpa using (Real.tendsto_sigmoid_atBot.comp
    (tendsto_atBot_add_const_left atBot θ tendsto_id)).const_mul c

/-- `(g - 1) (1 - p)` tends to 0 as the logit `θ + s` of `p` tends to `∞`. -/
private theorem tendsto_sub_mul_sigmoid_atTop (c θ : ℝ) :
    Tendsto (fun s ↦ c - c * Real.sigmoid (θ + s)) atTop (𝓝 0) := by
  simpa using ((Real.tendsto_sigmoid_atTop.comp
    (tendsto_atTop_add_const_left atTop θ tendsto_id)).const_mul c).const_sub c

/-! ### Table 1 -/

/-- **Table 1, row 1** (`holland1981:table:1:1`), p. 37: if `ρ = θ = α_i = β_j = 0`, all digraphs
are equally likely. -/
theorem table1_uniform (x : AdjMatrix g) :
    p1 ⟨0, 0, 0, 0⟩ x = 1 / Fintype.card (AdjMatrix g) := by
  have h : ∀ x : AdjMatrix g, weight ⟨0, 0, 0, 0⟩ x = 1 := fun x ↦ by simp [weight]
  simp [p1, normalizer, h]

/-- **Table 1, row 2** (`holland1981:table:1:2`), p. 37: `ρ = α_i = β_j = 0` is equivalent to the
`X_ij` being independent and identically distributed, with `θ = log_e (p / (1 - p))` for
`p = P(X_ij = 1)`. -/
theorem table1_iid [IsProbabilityMeasure P] (hX : Measurable X) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasTies X P (fun _ _ ↦ p) ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, logit p, 0, 0⟩ x := by
  exact hasTies_iff_p1 hX (fun _ _ _ ↦ hp) (α := 0) (β := 0) fun i j _ ↦ by simp

/-- **Table 1, row 3** (`holland1981:table:1:3`), p. 37: `α_i = β_j = 0` is equivalent to the dyads
`D_ij` being independent and identically distributed, with `m_ij = m`, `a_ij = a_ji = a`, `n_ij = n`
and `m + 2a + n = 1`. -/
theorem table1_dyads [IsProbabilityMeasure P] (hX : Measurable X) {m a n : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hn : 0 < n) (h : m + 2 * a + n = 1) :
    HasDyads X P ⟨fun _ _ ↦ m, fun _ _ ↦ a, fun _ _ ↦ n⟩ ↔
      ∀ x, P.real {ω | X ω = x} = p1 ⟨Real.log (m * n / a ^ 2), Real.log (a / n), 0, 0⟩ x := by
  let π : Params g := ⟨Real.log (m * n / a ^ 2), Real.log (a / n), 0, 0⟩
  have hk : ∀ i j, kappa π i j = 1 / n := fun i j ↦ by
    simp only [π, kappa, Pi.zero_apply, add_zero, Real.exp_add, two_mul]
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)]
    field_simp
    linarith
  have ht : ∀ i j, i ≠ j → (tables π).m i j = m ∧ (tables π).a i j = a ∧ (tables π).n i j = n := by
    intro i j hij
    simp only [tables, ite_eq_right hij, hk]
    simp only [π, Pi.zero_apply, add_zero, Real.exp_add, two_mul]
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity)]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  rw [p1_iff_hasDyads hX]
  constructor <;> intro h
  · exact ⟨h.indep, fun i j hij ↦ (h.prob_mutual i j hij).trans (ht i j hij.ne).1.symm,
      fun i j hij ↦ (h.prob_asymmetric i j hij).trans (ht i j hij).2.1.symm,
      fun i j hij ↦ (h.prob_null i j hij).trans (ht i j hij.ne).2.2.symm⟩
  · exact ⟨h.indep, fun i j hij ↦ (h.prob_mutual i j hij).trans (ht i j hij.ne).1,
      fun i j hij ↦ (h.prob_asymmetric i j hij).trans (ht i j hij).2.1,
      fun i j hij ↦ (h.prob_null i j hij).trans (ht i j hij.ne).2.2⟩

/-- **Table 1, row 4** (`holland1981:table:1:4`), p. 37: `ρ = β_j = 0` is equivalent to the `X_ij`
being independent and identically distributed in each row of `X`, with
`θ + α_i = log_e (p_i / (1 - p_i))`. -/
theorem table1_rows [IsProbabilityMeasure P] (hX : Measurable X) {p : Fin g → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {θ : ℝ} {α : Fin g → ℝ} (h : ∀ i, θ + α i = logit (p i)) :
    HasTies X P (fun i _ ↦ p i) ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, θ, α, 0⟩ x := by
  exact hasTies_iff_p1 hX (fun i _ _ ↦ hp i) (β := 0) fun i j _ ↦ by simp [h]

/-- **Table 1, row 5** (`holland1981:table:1:5`), p. 37: `ρ = α_i = 0` is equivalent to the `X_ij`
being independent and identically distributed in each column of `X`, with
`θ + β_j = log_e (p_j / (1 - p_j))`. -/
theorem table1_columns [IsProbabilityMeasure P] (hX : Measurable X) {p : Fin g → ℝ}
    (hp : ∀ j, p j ∈ Set.Ioo 0 1) {θ : ℝ} {β : Fin g → ℝ} (h : ∀ j, θ + β j = logit (p j)) :
    HasTies X P (fun _ j ↦ p j) ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, θ, 0, β⟩ x := by
  exact hasTies_iff_p1 hX (fun _ j _ ↦ hp j) (α := 0) fun i j _ ↦ by simp [h]

/-- **Table 1, row 6, and Eq. (44)** (`holland1981:table:1:6`), pp. 37 and 40: `ρ = 0` is equivalent
to the `X_ij` being independent with additive logits, `log_e (p_ij / q_ij) = θ + α_i + β_j`. -/
theorem table1_independent [IsProbabilityMeasure P] (hX : Measurable X) {p : Fin g → Fin g → ℝ}
    (hp : ∀ i j, i ≠ j → p i j ∈ Set.Ioo 0 1) {θ : ℝ} {α β : Fin g → ℝ}
    (h : ∀ i j, i ≠ j → logit (p i j) = θ + α i + β j) :
    HasTies X P p ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, θ, α, β⟩ x := by
  exact hasTies_iff_p1 hX hp h

/-- **Table 1, row 7** (`holland1981:table:1:7`), p. 37, `ρ = ∞`: the probability that `X_ij = X_ji`
for all `i` and `j` tends to 1 as `ρ → ∞`, uniformly in the density parameter `θ`. -/
theorem table1_symmetric (α β : Fin g → ℝ) :
    Tendsto (fun ρ ↦ ⨅ θ, ∑ x with ∀ i j, x.1 i j = x.1 j i, p1 ⟨ρ, θ, α, β⟩ x) atTop (𝓝 1) := by
  let c : ℝ := ∑ i, ∑ j with i < j, Real.cosh ((α i + β j - α j - β i) / 2)
  let f : AdjMatrix g → ℝ := fun x ↦ ∑ i, ∑ j with i < j, if x.1 i j = x.1 j i then 0 else 1
  have hE : ∀ ρ θ, expect ⟨ρ, θ, α, β⟩ f ≤ c * Real.exp (-(ρ / 2)) := by
    intro ρ θ
    simp only [f, c, expect_sum, sum_mul]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
    have hij : i < j := by simpa using hj
    rw [expect_dyad _ hij fun k l ↦ if k = l then 0 else 1]
    simpa using asymmetric_le ρ θ α β hij.ne
  have hf : ∀ x, ¬ (∀ i j, x.1 i j = x.1 j i) → 1 ≤ f x := by
    intro x hx
    push Not at hx
    obtain ⟨i, j, hx⟩ := hx
    have h0 : ∀ i j, (0 : ℝ) ≤ if x.1 i j = x.1 j i then 0 else 1 := fun i j ↦ by
      split_ifs <;> simp
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [hx] using le_sum_lt h0 h
    · exact absurd rfl hx
    · simpa [hx.symm] using le_sum_lt h0 h
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by
    split_ifs <;> simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_exp_neg_half.const_mul c).const_sub 1) tendsto_const_nhds
    (fun ρ ↦ le_ciInf fun θ ↦ (sub_le_sub_left (hE ρ θ) 1).trans (one_sub_expect_le _ _ hf0 hf))
    fun ρ ↦ (ciInf_le ⟨0, ?_⟩ 0).trans (sum_filter_p1_le _ _)
  rintro _ ⟨θ, rfl⟩
  exact sum_nonneg fun x _ ↦ (p1_pos _ x).le

/-- With the other parameters fixed, the limit of `p₁` as `ρ → ∞` is concentrated on the complete
digraph (`holland1981:table:1:7:complete`). -/
theorem table1_symmetric_complete (θ : ℝ) (α β : Fin g → ℝ) :
    Tendsto (fun ρ ↦ ∑ x with ∀ i j, i ≠ j → x.1 i j = true, p1 ⟨ρ, θ, α, β⟩ x) atTop (𝓝 1) := by
  have h0 : ∀ (x : AdjMatrix g) i j, (0 : ℝ) ≤ 1 - entry x i j := fun x i j ↦
    sub_nonneg.2 (by exact_mod_cast Bool.toNat_le _)
  refine tendsto_sum_p1 _ (f := fun x ↦ ∑ i, ∑ j with j ≠ i, (1 - (entry x i j : ℝ)))
    (fun x ↦ sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ h0 x i j) (fun x hx ↦ ?_) ?_
  · push Not at hx
    obtain ⟨i, j, hij, hx⟩ := hx
    simpa [entry, Bool.eq_false_iff.2 hx] using le_sum_ne (h0 x) hij
  · simp only [expect_sum, expect_const_sub, expect_entry]
    rw [← sum_const_zero (s := (univ : Finset (Fin g)))]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    rw [← sum_const_zero (s := univ.filter fun j ↦ j ≠ i)]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hij : i ≠ j := Ne.symm (by simpa using hj)
    have h : ∀ ρ, 1 - ((tables ⟨ρ, θ, α, β⟩).m i j + (tables ⟨ρ, θ, α, β⟩).a i j) =
        Real.exp (θ + α j + β i) / kappa ⟨ρ, θ, α, β⟩ j i + 1 / kappa ⟨ρ, θ, α, β⟩ i j := by
      intro ρ
      have h1 := (isDyadLaw_tables ⟨ρ, θ, α, β⟩).sum_eq_one i j hij
      have h2 : (tables ⟨ρ, θ, α, β⟩).a j i =
        Real.exp (θ + α j + β i) / kappa ⟨ρ, θ, α, β⟩ j i := by simp [tables, hij.symm]
      have h3 : (tables ⟨ρ, θ, α, β⟩).n i j = 1 / kappa ⟨ρ, θ, α, β⟩ i j := by simp [tables, hij]
      rw [← h2, ← h3]
      linarith
    simp only [h]
    simpa using ((tendsto_kappa_atTop θ α β j i).const_div_atTop _).add
      ((tendsto_kappa_atTop θ α β i j).const_div_atTop 1)

/-- A nondegenerate limit for `ρ = ∞` (`holland1981:table:1:7:limit`): if `θ = τ - ρ / 2` as `ρ →
∞`, the limit of `p₁` gives a symmetric digraph `x` the probability with which independent
undirected edges, with logits `2 τ + α_i + β_i + α_j + β_j`, form it. -/
theorem table1_symmetric_limit (τ : ℝ) (α β : Fin g → ℝ) (x : AdjMatrix g)
    (hx : ∀ i j, x.1 i j = x.1 j i) :
    Tendsto (fun ρ ↦ p1 ⟨ρ, τ - ρ / 2, α, β⟩ x) atTop
      (𝓝 (∏ i, ∏ j with i < j, Real.exp ((2 * τ + α i + β i + α j + β j) * entry x i j) /
        (1 + Real.exp (2 * τ + α i + β i + α j + β j)))) := by
  simp only [p1_eq_dyadProb, dyadProb_eq_prod]
  refine tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j hj ↦ ?_
  have hij : i ≠ j := ne_of_lt (by simpa using hj)
  have he : ∀ c, Tendsto (fun ρ ↦ Real.exp (τ - ρ / 2 + c)) atTop (𝓝 0) := by
    intro c
    have h : ∀ ρ, Real.exp (τ - ρ / 2 + c) = Real.exp (τ + c) * Real.exp (-(ρ / 2)) := fun ρ ↦ by
      rw [← Real.exp_add]
      congr 1
      ring
    simpa [h] using tendsto_exp_neg_half.const_mul (Real.exp (τ + c))
  have hr : ∀ ρ, ρ + 2 * (τ - ρ / 2) + α i + α j + β i + β j =
      2 * τ + α i + β i + α j + β j := fun ρ ↦ by ring
  have hk : Tendsto (fun ρ ↦ kappa ⟨ρ, τ - ρ / 2, α, β⟩ i j) atTop
      (𝓝 (1 + Real.exp (2 * τ + α i + β i + α j + β j))) := by
    simp only [kappa, hr, add_assoc (τ - _)]
    simpa using (((he _).const_add 1).add (he _)).add_const
      (Real.exp (2 * τ + α i + β i + α j + β j))
  have hk0 : 1 + Real.exp (2 * τ + α i + β i + α j + β j) ≠ 0 := by positivity
  rw [← hx i j]
  cases hx' : x.1 i j
  · simpa [entry, hx', Tables.cell, tables, hij] using hk.inv₀ hk0
  · simp only [entry, hx', Tables.cell, tables, ite_eq_right hij, hr, Bool.toNat_true, Nat.cast_one,
      mul_one]
    exact tendsto_const_nhds.div hk hk0

/-- **Table 1, row 8** (`holland1981:table:1:8`), p. 37, `ρ = -∞`: the probability that
`X_ij X_ji = 0` for all `i` and `j` tends to 1 as `ρ → -∞`. -/
theorem table1_asymmetric (θ : ℝ) (α β : Fin g → ℝ) :
    Tendsto (fun ρ ↦ ∑ x with ∀ i j, entry x i j * entry x j i = 0, p1 ⟨ρ, θ, α, β⟩ x) atBot
      (𝓝 1) := by
  refine tendsto_sum_p1 _ (f := fun x ↦ ∑ i, ∑ j with i < j, (entry x i j * entry x j i : ℝ))
    (fun x ↦ sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ by positivity) (fun x hx ↦ ?_) ?_
  · push Not at hx
    obtain ⟨i, j, hx⟩ := hx
    have h0 : ∀ i j, (0 : ℝ) ≤ entry x i j * entry x j i := fun i j ↦ by positivity
    have h1 : (1 : ℝ) ≤ entry x i j * entry x j i := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hx
    rcases lt_trichotomy i j with h | rfl | h
    · exact h1.trans (le_sum_lt h0 h)
    · simp [entry, x.2] at hx
    · exact (h1.trans_eq (mul_comm _ _)).trans (le_sum_lt h0 h)
  · simp only [expect_sum, expect_entry_mul]
    rw [← sum_const_zero (s := (univ : Finset (Fin g)))]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    rw [← sum_const_zero (s := univ.filter fun j ↦ i < j)]
    refine tendsto_finsetSum _ fun j hj ↦ ?_
    have hij : i ≠ j := ne_of_lt (by simpa using hj)
    refine squeeze_zero (fun ρ ↦ ((isDyadLaw_tables _).nonneg i j).1) (fun ρ ↦ ?_)
      (Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right _ (2 * θ + α i + α j + β i + β j) tendsto_id))
    have h : ρ + (2 * θ + α i + α j + β i + β j) = ρ + 2 * θ + α i + α j + β i + β j := by ring
    simp only [Function.comp_apply, id, h, tables, ite_eq_right hij]
    refine div_le_self (Real.exp_pos _).le ?_
    rw [kappa, add_assoc, add_assoc]
    exact le_add_of_nonneg_right (by positivity)

/-- **p. 37** (`holland1981:density`): `θ` governs the density of ones in `X`. When `ρ = α_i = β_j =
0` the expected number of edges is `g (g - 1) p` with `p = e^θ / (1 + e^θ)`, and for all values of
the other parameters it increases with `θ`. -/
theorem expect_edges_strictMono (hg : 2 ≤ g) :
    (∀ θ, expect (⟨0, θ, 0, 0⟩ : Params g) (fun x ↦ (edges x : ℝ)) =
        g * (g - 1) * (Real.exp θ / (1 + Real.exp θ))) ∧
      ∀ ρ α β, StrictMono fun θ ↦ expect (⟨ρ, θ, α, β⟩ : Params g) fun x ↦ (edges x : ℝ) := by
  constructor
  · intro θ
    have h : ∀ x : AdjMatrix g, (edges x : ℝ) = ∑ i, (outDegree x i : ℝ) := fun x ↦ by
      simp only [edges, outDegree, Nat.cast_sum]
    simp only [h, expect_sum, expect_outDegree_of_rho_zero, exp_div_one_add_exp, Pi.zero_apply,
      add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  · intro ρ α β θ θ' hθ
    have h : ∀ θ, expect (⟨ρ, θ, α, β⟩ : Params g) (fun x ↦ (edges x : ℝ)) =
        ∑ e : {e : Fin g × Fin g // e.1 < e.2},
          ((tables ⟨ρ, θ, α, β⟩).m e.1.1 e.1.2 + (tables ⟨ρ, θ, α, β⟩).a e.1.1 e.1.2 +
            ((tables ⟨ρ, θ, α, β⟩).m e.1.2 e.1.1 + (tables ⟨ρ, θ, α, β⟩).a e.1.2 e.1.1)) := by
      intro θ
      have h1 : ∀ x : AdjMatrix g, (edges x : ℝ) = ∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) :=
        fun x ↦ by simpa [edges] using sum_mul_entry_eq (fun _ _ ↦ 1) x
      simp only [h1, expect_sum, expect_entry]
      rw [sum_ne_eq_sum_lt, ← sum_lt_eq_sum_subtype fun i j ↦
        (tables ⟨ρ, θ, α, β⟩).m i j + (tables ⟨ρ, θ, α, β⟩).a i j +
          ((tables ⟨ρ, θ, α, β⟩).m j i + (tables ⟨ρ, θ, α, β⟩).a j i)]
    simp only [h]
    refine sum_lt_sum_of_nonempty
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Nat.zero_lt_one⟩, mem_univ _⟩ fun e _ ↦ ?_
    exact expect_ties_dyad_strictMono ρ α β e.2.ne hθ

/-- **p. 37** (`holland1981:productivity`): when `ρ = β_j = 0`, `α_i` governs the out-degree of node
`i`. Its expected value is `(g - 1) p_i`, which increases with `α_i`. -/
theorem expect_outDegree_rows (hg : 2 ≤ g) (θ : ℝ) (α : Fin g → ℝ) (i : Fin g) :
    expect ⟨0, θ, α, 0⟩ (fun x ↦ (outDegree x i : ℝ)) =
        (g - 1) * (Real.exp (θ + α i) / (1 + Real.exp (θ + α i))) ∧
      StrictMono fun s ↦ expect ⟨0, θ, Function.update α i s, 0⟩ fun x ↦ (outDegree x i : ℝ) := by
  have hg' : (0 : ℝ) < g - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  refine ⟨by rw [expect_outDegree_of_rho_zero, exp_div_one_add_exp], fun s s' hs ↦ ?_⟩
  simp only [expect_outDegree_of_rho_zero, Function.update_self]
  exact mul_lt_mul_of_pos_left (Real.sigmoid_strictMono (by linarith)) hg'

/-- **p. 37** (`holland1981:productivity-limits`): when `ρ = β_j = 0`, `X_{i+}` tends to be zero if
`α_i` is large and negative, and to be `g - 1` if `α_i` is large and positive. -/
theorem outDegree_rows_limits (θ : ℝ) (α : Fin g → ℝ) (i : Fin g) :
    Tendsto (fun s ↦ ∑ x with outDegree x i = 0, p1 ⟨0, θ, Function.update α i s, 0⟩ x) atBot
        (𝓝 1) ∧
      Tendsto (fun s ↦ ∑ x with outDegree x i = g - 1, p1 ⟨0, θ, Function.update α i s, 0⟩ x) atTop
        (𝓝 1) := by
  constructor
  · refine tendsto_sum_p1 _ (fun x ↦ Nat.cast_nonneg (outDegree x i))
      (fun x hx ↦ by exact_mod_cast Nat.one_le_iff_ne_zero.2 hx) ?_
    simp only [expect_outDegree_of_rho_zero, Function.update_self]
    exact tendsto_mul_sigmoid_atBot _ θ
  · have h : ∀ x : AdjMatrix g, outDegree x i + 1 ≤ g := fun x ↦ by
      have := outDegree_le x i
      have := i.pos
      omega
    refine tendsto_sum_p1 _ (f := fun x ↦ (g - 1 : ℝ) - outDegree x i) (fun x ↦ ?_)
      (fun x hx ↦ ?_) ?_
    · have : (outDegree x i + 1 : ℝ) ≤ g := by exact_mod_cast h x
      linarith
    · have h1 : outDegree x i + 1 + 1 ≤ g := by
        have := h x
        omega
      have : (outDegree x i + 1 + 1 : ℝ) ≤ g := by exact_mod_cast h1
      linarith
    · simp only [expect_const_sub, expect_outDegree_of_rho_zero, Function.update_self]
      exact tendsto_sub_mul_sigmoid_atTop _ θ

/-- **p. 37** (`holland1981:attractiveness`): when `ρ = α_i = 0`, `β_j` governs the in-degree of
node `j`. Its expected value is `(g - 1) p_j`, which increases with `β_j`. -/
theorem expect_inDegree_columns (hg : 2 ≤ g) (θ : ℝ) (β : Fin g → ℝ) (j : Fin g) :
    expect ⟨0, θ, 0, β⟩ (fun x ↦ (inDegree x j : ℝ)) =
        (g - 1) * (Real.exp (θ + β j) / (1 + Real.exp (θ + β j))) ∧
      StrictMono fun s ↦ expect ⟨0, θ, 0, Function.update β j s⟩ fun x ↦ (inDegree x j : ℝ) := by
  have hg' : (0 : ℝ) < g - 1 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  refine ⟨by rw [expect_inDegree_of_rho_zero, exp_div_one_add_exp], fun s s' hs ↦ ?_⟩
  simp only [expect_inDegree_of_rho_zero, Function.update_self]
  exact mul_lt_mul_of_pos_left (Real.sigmoid_strictMono (by linarith)) hg'

/-- **p. 37** (`holland1981:attractiveness-limits`): when `ρ = α_i = 0`, `X_{+j}` tends to be zero
if `β_j` is large and negative, and to be `g - 1` if `β_j` is large and positive. -/
theorem inDegree_columns_limits (θ : ℝ) (β : Fin g → ℝ) (j : Fin g) :
    Tendsto (fun s ↦ ∑ x with inDegree x j = 0, p1 ⟨0, θ, 0, Function.update β j s⟩ x) atBot
        (𝓝 1) ∧
      Tendsto (fun s ↦ ∑ x with inDegree x j = g - 1, p1 ⟨0, θ, 0, Function.update β j s⟩ x) atTop
        (𝓝 1) := by
  constructor
  · refine tendsto_sum_p1 _ (fun x ↦ Nat.cast_nonneg (inDegree x j))
      (fun x hx ↦ by exact_mod_cast Nat.one_le_iff_ne_zero.2 hx) ?_
    simp only [expect_inDegree_of_rho_zero, Function.update_self]
    exact tendsto_mul_sigmoid_atBot _ θ
  · have h : ∀ x : AdjMatrix g, inDegree x j + 1 ≤ g := fun x ↦ by
      have := inDegree_le x j
      have := j.pos
      omega
    refine tendsto_sum_p1 _ (f := fun x ↦ (g - 1 : ℝ) - inDegree x j) (fun x ↦ ?_)
      (fun x hx ↦ ?_) ?_
    · have : (inDegree x j + 1 : ℝ) ≤ g := by exact_mod_cast h x
      linarith
    · have h1 : inDegree x j + 1 + 1 ≤ g := by
        have := h x
        omega
      have : (inDegree x j + 1 + 1 : ℝ) ≤ g := by exact_mod_cast h1
      linarith
    · simp only [expect_const_sub, expect_inDegree_of_rho_zero, Function.update_self]
      exact tendsto_sub_mul_sigmoid_atTop _ θ

end Holland1981
