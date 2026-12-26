module

public import Holland1981.P1

/-! # Section 2.1: interpretation of the parameters, and Table 1

The distributions on `G` that result from setting some of the parameters of `p₁` to zero, or from
letting `ρ` tend to infinity. -/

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

/-- **Table 1, row 1** (`holland1981:table:1:1`), p. 37: if `ρ = θ = α_i = β_j = 0`, all digraphs are
equally likely. -/
theorem table1_uniform (x : AdjMatrix g) :
    p1 ⟨0, 0, 0, 0⟩ x = 1 / Fintype.card (AdjMatrix g) := by
  sorry

/-- **Table 1, row 2** (`holland1981:table:1:2`), p. 37: `ρ = α_i = β_j = 0` is equivalent to the
`X_ij` being independent and identically distributed, with `θ = log_e (p / (1 - p))` for
`p = P(X_ij = 1)`. -/
theorem table1_iid [IsProbabilityMeasure P] (hX : Measurable X) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasTies X P (fun _ _ ↦ p) ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, logit p, 0, 0⟩ x := by
  sorry

/-- **Table 1, row 3** (`holland1981:table:1:3`), p. 37: `α_i = β_j = 0` is equivalent to the dyads
`D_ij` being independent and identically distributed, with `m_ij = m`, `a_ij = a_ji = a`, `n_ij = n`
and `m + 2a + n = 1`. -/
theorem table1_dyads [IsProbabilityMeasure P] (hX : Measurable X) {m a n : ℝ} (hm : 0 < m)
    (ha : 0 < a) (hn : 0 < n) (h : m + 2 * a + n = 1) :
    HasDyads X P ⟨fun _ _ ↦ m, fun _ _ ↦ a, fun _ _ ↦ n⟩ ↔
      ∀ x, P.real {ω | X ω = x} = p1 ⟨Real.log (m * n / a ^ 2), Real.log (a / n), 0, 0⟩ x := by
  sorry

/-- **Table 1, row 4** (`holland1981:table:1:4`), p. 37: `ρ = β_j = 0` is equivalent to the `X_ij`
being independent and identically distributed in each row of `X`, with
`θ + α_i = log_e (p_i / (1 - p_i))`. -/
theorem table1_rows [IsProbabilityMeasure P] (hX : Measurable X) {p : Fin g → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {θ : ℝ} {α : Fin g → ℝ} (h : ∀ i, θ + α i = logit (p i)) :
    HasTies X P (fun i _ ↦ p i) ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, θ, α, 0⟩ x := by
  sorry

/-- **Table 1, row 5** (`holland1981:table:1:5`), p. 37: `ρ = α_i = 0` is equivalent to the `X_ij`
being independent and identically distributed in each column of `X`, with
`θ + β_j = log_e (p_j / (1 - p_j))`. -/
theorem table1_columns [IsProbabilityMeasure P] (hX : Measurable X) {p : Fin g → ℝ}
    (hp : ∀ j, p j ∈ Set.Ioo 0 1) {θ : ℝ} {β : Fin g → ℝ} (h : ∀ j, θ + β j = logit (p j)) :
    HasTies X P (fun _ j ↦ p j) ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, θ, 0, β⟩ x := by
  sorry

/-- **Table 1, row 6, and Eq. (44)** (`holland1981:table:1:6`), pp. 37 and 40: `ρ = 0` is equivalent to
the `X_ij` being independent with additive logits, `log_e (p_ij / q_ij) = θ + α_i + β_j`. -/
theorem table1_independent [IsProbabilityMeasure P] (hX : Measurable X) {p : Fin g → Fin g → ℝ}
    (hp : ∀ i j, i ≠ j → p i j ∈ Set.Ioo 0 1) {θ : ℝ} {α β : Fin g → ℝ}
    (h : ∀ i j, i ≠ j → logit (p i j) = θ + α i + β j) :
    HasTies X P p ↔ ∀ x, P.real {ω | X ω = x} = p1 ⟨0, θ, α, β⟩ x := by
  sorry

/-- **Table 1, row 7** (`holland1981:table:1:7`), p. 37, `ρ = ∞`: the probability that `X_ij = X_ji`
for all `i` and `j` tends to 1 as `ρ → ∞`, uniformly in the density parameter `θ`. -/
theorem table1_symmetric (α β : Fin g → ℝ) :
    Tendsto (fun ρ ↦ ⨅ θ, ∑ x with ∀ i j, x.1 i j = x.1 j i, p1 ⟨ρ, θ, α, β⟩ x) atTop (𝓝 1) := by
  sorry

/-- With the other parameters fixed, the limit of `p₁` as `ρ → ∞` is concentrated on the complete
digraph (`holland1981:table:1:7:complete`). -/
theorem table1_symmetric_complete (θ : ℝ) (α β : Fin g → ℝ) :
    Tendsto (fun ρ ↦ ∑ x with ∀ i j, i ≠ j → x.1 i j = true, p1 ⟨ρ, θ, α, β⟩ x) atTop (𝓝 1) := by
  sorry

/-- A nondegenerate limit for `ρ = ∞` (`holland1981:table:1:7:limit`): if `θ = τ - ρ / 2` as `ρ → ∞`,
the limit of `p₁` gives a symmetric digraph `x` the probability with which independent undirected
edges, with logits `2 τ + α_i + β_i + α_j + β_j`, form it. -/
theorem table1_symmetric_limit (τ : ℝ) (α β : Fin g → ℝ) (x : AdjMatrix g)
    (hx : ∀ i j, x.1 i j = x.1 j i) :
    Tendsto (fun ρ ↦ p1 ⟨ρ, τ - ρ / 2, α, β⟩ x) atTop
      (𝓝 (∏ i, ∏ j with i < j, Real.exp ((2 * τ + α i + β i + α j + β j) * entry x i j) /
        (1 + Real.exp (2 * τ + α i + β i + α j + β j)))) := by
  sorry

/-- **Table 1, row 8** (`holland1981:table:1:8`), p. 37, `ρ = -∞`: the probability that
`X_ij X_ji = 0` for all `i` and `j` tends to 1 as `ρ → -∞`. -/
theorem table1_asymmetric (θ : ℝ) (α β : Fin g → ℝ) :
    Tendsto (fun ρ ↦ ∑ x with ∀ i j, entry x i j * entry x j i = 0, p1 ⟨ρ, θ, α, β⟩ x) atBot
      (𝓝 1) := by
  sorry

/-- **p. 37** (`holland1981:productivity`): when `ρ = β_j = 0`, `α_i` governs the out-degree of node
`i`. Its expected value is `(g - 1) p_i`, which increases with `α_i`. -/
theorem expect_outDegree_rows (hg : 2 ≤ g) (θ : ℝ) (α : Fin g → ℝ) (i : Fin g) :
    expect ⟨0, θ, α, 0⟩ (fun x ↦ (outDegree x i : ℝ)) =
        (g - 1) * (Real.exp (θ + α i) / (1 + Real.exp (θ + α i))) ∧
      StrictMono fun s ↦ expect ⟨0, θ, Function.update α i s, 0⟩ fun x ↦ (outDegree x i : ℝ) := by
  sorry

/-- **p. 37** (`holland1981:productivity-limits`): when `ρ = β_j = 0`, `X_{i+}` tends to be zero if
`α_i` is large and negative, and to be `g - 1` if `α_i` is large and positive. -/
theorem outDegree_rows_limits (θ : ℝ) (α : Fin g → ℝ) (i : Fin g) :
    Tendsto (fun s ↦ ∑ x with outDegree x i = 0, p1 ⟨0, θ, Function.update α i s, 0⟩ x) atBot
        (𝓝 1) ∧
      Tendsto (fun s ↦ ∑ x with outDegree x i = g - 1, p1 ⟨0, θ, Function.update α i s, 0⟩ x) atTop
        (𝓝 1) := by
  sorry

/-- **p. 37** (`holland1981:attractiveness`): when `ρ = α_i = 0`, `β_j` governs the in-degree of node
`j`. Its expected value is `(g - 1) p_j`, which increases with `β_j`. -/
theorem expect_inDegree_columns (hg : 2 ≤ g) (θ : ℝ) (β : Fin g → ℝ) (j : Fin g) :
    expect ⟨0, θ, 0, β⟩ (fun x ↦ (inDegree x j : ℝ)) =
        (g - 1) * (Real.exp (θ + β j) / (1 + Real.exp (θ + β j))) ∧
      StrictMono fun s ↦ expect ⟨0, θ, 0, Function.update β j s⟩ fun x ↦ (inDegree x j : ℝ) := by
  sorry

/-- **p. 37** (`holland1981:attractiveness-limits`): when `ρ = α_i = 0`, `X_{+j}` tends to be zero if
`β_j` is large and negative, and to be `g - 1` if `β_j` is large and positive. -/
theorem inDegree_columns_limits (θ : ℝ) (β : Fin g → ℝ) (j : Fin g) :
    Tendsto (fun s ↦ ∑ x with inDegree x j = 0, p1 ⟨0, θ, 0, Function.update β j s⟩ x) atBot
        (𝓝 1) ∧
      Tendsto (fun s ↦ ∑ x with inDegree x j = g - 1, p1 ⟨0, θ, 0, Function.update β j s⟩ x) atTop
        (𝓝 1) := by
  sorry

end Holland1981
