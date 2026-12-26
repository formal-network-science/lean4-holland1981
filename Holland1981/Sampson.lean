module

public import Holland1981.Simulation
public import Holland1981.TriadCensus
import Holland1981.Basic.Probability.ChiSquaredOne
import Holland1981.Sampson.Logarithms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Section 4: an empirical example

The friendship data of Sampson among the 18 members of a monastery, and their fit by the `p₁`
distribution. The nodes `1, …, 18` of the paper are `0, …, 17` here. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology MeasureTheory ProbabilityTheory

/-! ### The data -/

/-- **Figure 5, the margins** (`holland1981:fig:5:margins`), p. 45. -/
theorem sampson_margins :
    outDegree sampson = ![4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3] ∧
      inDegree sampson = ![0, 6, 4, 2, 4, 2, 2, 6, 4, 6, 2, 2, 5, 1, 2, 3, 2, 3] ∧
      edges sampson = 56 := by
  decide +kernel

/-- The mean and the variances of the degrees. -/
private lemma sampson_moments :
    meanDegree sampson = 28 / 9 ∧ varOut sampson = 8 / 81 ∧ varIn sampson = 242 / 81 := by
  obtain ⟨h1, h2, -⟩ := sampson_margins
  have h3 : meanDegree sampson = 28 / 9 := by
    norm_num [meanDegree, h2, Fin.sum_univ_succ]
  refine ⟨h3, ?_, ?_⟩
  · norm_num [varOut, h1, h3, Fin.sum_univ_succ]
  · norm_num [varIn, h2, h3, Fin.sum_univ_succ]

/-- **Table 3** (`holland1981:table:3`), p. 44, to the printed accuracy. -/
theorem table3 :
    |meanDegree sampson - 3.11| ≤ 0.005 ∧ |varOut sampson - 0.099| ≤ 0.0005 ∧
      |varIn sampson - 2.99| ≤ 0.005 ∧ mutuals sampson = 15 ∧
      |nullVarIn sampson - 2.54| ≤ 0.005 ∧ |nullMutuals sampson - 5.12| ≤ 0.005 := by
  obtain ⟨h3, h4, h5⟩ := sampson_moments
  refine ⟨?_, ?_, ?_, by decide +kernel, ?_, ?_⟩
  · norm_num [h3, abs_le]
  · norm_num [h4, abs_le]
  · norm_num [h5, abs_le]
  · norm_num [nullVarIn, h3, h4, abs_le]
  · norm_num [nullMutuals, h3, h4, abs_le]

/-- **p. 44** (`holland1981:table:3:ratios`): `M` is nearly three times its null expected value, and
`V(in)` is 1.2 times its null expected value. -/
theorem table3_ratios :
    2.9 * nullMutuals sampson < mutuals sampson ∧ mutuals sampson < 3 * nullMutuals sampson ∧
      |varIn sampson / nullVarIn sampson - 1.2| ≤ 0.05 := by
  obtain ⟨h3, h4, h5⟩ := sampson_moments
  have h6 : mutuals sampson = 15 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · norm_num [nullMutuals, h3, h4, h6]
  · norm_num [nullMutuals, h3, h4, h6]
  · norm_num [nullVarIn, h3, h4, h5, abs_le]

/-! ### The estimates of the parameters -/

/-- `t` holds the maximum likelihood estimates of the probabilities of the dyads of Sampson's data
under `H`, and `π` those of the parameters, in the parameterization of p. 47: the estimate of `β₁`
is `-∞`, and the other estimates of the `β_j` sum to zero. The value of `π.β 0` plays no part. -/
structure IsSampsonFit (H : Set (Params 18)) (t : Tables 18) (π : Params 18) : Prop where
  isFit : IsFit H sampson t
  tendsto : TendsToTables (fun s : ℝ ↦ tables { π with β := Function.update π.β 0 s }) atBot t
  sum_α : ∑ i, π.α i = 0
  sum_β : ∑ j with j ≠ 0, π.β j = 0

section Estimates

open Certificate Boundary

variable {H : Set (Params 18)} {C : Set ℝ} {t : Tables 18} {π π₀ : Params 18}

private lemma mem_H₃_iff (π : Params 18) : π ∈ H₃ 18 ↔ π ∈ H₃ 18 ∧ π.ρ ∈ Set.univ := by
  simp

private lemma mem_H₁_iff (π : Params 18) : π ∈ H₁ 18 ↔ π ∈ H₃ 18 ∧ π.ρ ∈ ({0} : Set ℝ) :=
  Iff.rfl

private lemma exists_isSampsonFit_of_isNearMax (hH : ∀ π, π ∈ H ↔ π ∈ H₃ 18 ∧ π.ρ ∈ C)
    (hC : IsClosed C) (h₀ : IsNearMax C π₀) : ∃ t π, IsSampsonFit H t π := by
  obtain ⟨π, hρ, hα, hβ, hmax⟩ := h₀.exists_isMax hC
  exact ⟨limitTables 0 π, π,
    isFit_limitTables (by norm_num) inDegree_sampson_zero hH hρ hmax, tendsto_tables 0 π, hα, hβ⟩

private lemma IsSampsonFit.eq_limitTables (h : IsSampsonFit H t π) : t = limitTables 0 π :=
  tendsToTables_unique h.tendsto (tendsto_tables 0 π)

/-- The estimates are close to the parameters of the certificate. -/
private lemma IsSampsonFit.near (h : IsSampsonFit H t π) (hH : ∀ π, π ∈ H ↔ π ∈ H₃ 18 ∧ π.ρ ∈ C)
    (h₀ : IsNearMax C π₀) (hρ : π.ρ ∈ C) : lik π₀ ≤ lik π ∧ |π.ρ - π₀.ρ| ≤ 1e-6 ∧
      (∀ i j, i ≠ j → |logOdds 0 π i j - logOdds 0 π₀ i j| ≤ 1e-6) ∧
      Real.log (lik π) - Real.log (lik π₀) ≤ 1e-18 := by
  have h1 : lik π₀ ≤ lik π := by
    have h2 := dyadProb_limitTables_le (z := 0) (by norm_num) hH h.isFit h₀.rho_mem
    rwa [h.eq_limitTables] at h2
  exact ⟨h1, h₀.near hρ h.sum_α h.sum_β h1⟩

/-- Under `H₁` the estimate of `ρ` is zero. -/
private lemma IsSampsonFit.rho_eq_zero (h : IsSampsonFit (H₁ 18) t π) : π.ρ = 0 := by
  obtain ⟨π', hπ', ht⟩ := h.isFit.exists_tendsto
  have h1 (k : ℕ) : (tables (π' k)).m 1 2 * (tables (π' k)).n 1 2 =
      (tables (π' k)).a 1 2 * (tables (π' k)).a 2 1 := by
    have h2 := tables_odds_ratio (π' k) (i := 1) (j := 2) (by decide)
    have h3 := tables_pos (π' k) (i := 1) (j := 2) (by decide)
    have h4 := tables_pos (π' k) (i := 2) (j := 1) (by decide)
    rw [(hπ' k).2, Real.exp_zero, div_eq_one_iff_eq (mul_pos h3.2.1 h4.2.1).ne'] at h2
    exact h2
  have h2 := tendsto_nhds_unique (((ht 1 2).1.mul (ht 1 2).2.2).congr h1)
    ((ht 1 2).2.1.mul (ht 2 1).2.1)
  have h3 := limitKappa_pos 0 π 1 2
  have h4 : 0 < odds 0 π 1 2 := by simpa [odds] using Real.exp_pos _
  have h5 : 0 < odds 0 π 2 1 := by simpa [odds] using Real.exp_pos _
  rw [h.eq_limitTables] at h2
  simp only [limitTables, limitKappa_comm 0 π 2 1, show (1 : Fin 18) ≠ 2 by decide,
    show (2 : Fin 18) ≠ 1 by decide, ite_false] at h2
  field_simp at h2
  exact Real.exp_eq_one_iff _ |>.1 h2

private lemma IsSampsonFit.near₃ (h : IsSampsonFit (H₃ 18) t π) :
    lik freeParams ≤ lik π ∧ |π.ρ - freeParams.ρ| ≤ 1e-6 ∧
      (∀ i j, i ≠ j → |logOdds 0 π i j - logOdds 0 freeParams i j| ≤ 1e-6) ∧
      Real.log (lik π) - Real.log (lik freeParams) ≤ 1e-18 :=
  h.near mem_H₃_iff isNearMax_freeParams (Set.mem_univ _)

private lemma IsSampsonFit.near₁ (h : IsSampsonFit (H₁ 18) t π) :
    lik zeroParams ≤ lik π ∧ |π.ρ - zeroParams.ρ| ≤ 1e-6 ∧
      (∀ i j, i ≠ j → |logOdds 0 π i j - logOdds 0 zeroParams i j| ≤ 1e-6) ∧
      Real.log (lik π) - Real.log (lik zeroParams) ≤ 1e-18 :=
  h.near mem_H₁_iff isNearMax_zeroParams h.rho_eq_zero

/-- **p. 47** (`holland1981:table:7:exists`): the estimates exist under `H₃` and under `H₁`, with
`β̂₁ = -∞`. No finite value of `β₁` is possible, since `X_{+1} = 0`
(`not_isMLE_of_inDegree_eq_zero`). -/
theorem exists_isSampsonFit : (∃ t π, IsSampsonFit (H₃ 18) t π) ∧ ∃ t π, IsSampsonFit (H₁ 18) t π :=
  ⟨exists_isSampsonFit_of_isNearMax mem_H₃_iff isClosed_univ isNearMax_freeParams,
    exists_isSampsonFit_of_isNearMax mem_H₁_iff isClosed_singleton isNearMax_zeroParams⟩

end Estimates

/-- The estimates `α̂_i` of **Table 7** (`holland1981:table:7`), p. 47. -/
noncomputable def table7Alpha : Fin 18 → ℝ :=
  ![1.15, -0.73, -0.30, 0.22, -0.30, 0.22, 0.22, -0.73, -0.30, -0.73, 0.22, 0.22, -0.53, 0.49, 0.22,
    0.48, 0.22, -0.05]

/-- The estimates `β̂_j` of **Table 7** (`holland1981:table:7`), p. 47, for `j ≠ 1`. -/
noncomputable def table7Beta : Fin 18 → ℝ :=
  ![0, 1.25, 0.49, -0.62, 0.49, -0.62, -0.62, 1.25, 0.49, 1.25, -0.62, -0.62, 0.89, -1.53, -0.62,
    -0.25, -0.62, 0]

section Estimates

open Certificate Boundary

variable {t : Tables 18} {π : Params 18}

/-- The estimates of Table 7 to within `10⁻⁴`. -/
private lemma IsSampsonFit.abs_sub_le (h : IsSampsonFit (H₃ 18) t π) :
    |π.ρ - 3.15292| ≤ 3e-5 ∧ |π.θ - -2.50395| ≤ 1e-4 ∧
      (∀ i, |π.α i - (logOutOdds i + 2.50395)| ≤ 1e-4) ∧
      ∀ j ≠ 0, |π.β j - logInOdds j| ≤ 1e-4 := by
  obtain ⟨-, h1, h2, -⟩ := h.near₃
  obtain ⟨h3, -, h4, h5⟩ := abs_params_sub_le h.sum_α isNearMax_freeParams.sum_α h.sum_β
    isNearMax_freeParams.sum_β h2
  have h6 := abs_le.1 abs_log_oddsRatio_sub_le
  have h7 := abs_le.1 abs_meanRow_sub_le
  have h8 := abs_le.1 abs_meanCol_sub_le
  have e1 : freeParams.ρ = Real.log (oddsRatio / 10 ^ 18) := rfl
  have e2 : freeParams.θ = meanRow outOdds + meanCol inOdds := rfl
  have e3 (i : Fin 18) : freeParams.α i = Real.log (outOdds i / 10 ^ 18) - meanRow outOdds := rfl
  have e4 (j : Fin 18) (hj : j ≠ 0) :
      freeParams.β j = Real.log (inOdds j / 10 ^ 18) - meanCol inOdds := ite_eq_right hj
  refine ⟨?_, ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · rw [e1] at h1
    rw [abs_le] at h1 ⊢
    constructor <;> linarith
  · rw [e2] at h4
    rw [abs_le] at h4 ⊢
    constructor <;> linarith
  · have h9 := abs_le.1 (h5 i)
    have h10 := abs_le.1 (abs_log_outOdds_sub_le i)
    rw [e3] at h9
    rw [abs_le]
    constructor <;> linarith
  · have h9 := abs_le.1 (h3 j hj)
    have h10 := abs_le.1 (abs_log_inOdds_sub_le j hj)
    rw [e4 j hj] at h9
    rw [abs_le]
    constructor <;> linarith

/-- The estimate of the odds ratio. -/
private lemma IsSampsonFit.abs_exp_rho_sub_le (h : IsSampsonFit (H₃ 18) t π) :
    |Real.exp π.ρ - 23.4042| ≤ 0.001 := by
  have h1 := abs_le.1 h.near₃.2.1
  have e : Real.exp freeParams.ρ = 23.404225164246814756 := by
    have e1 : freeParams.ρ = Real.log (oddsRatio / 10 ^ 18) := rfl
    rw [e1, Real.exp_log (by norm_num [oddsRatio])]
    norm_num [oddsRatio]
  have h2 : Real.exp π.ρ ≤ Real.exp freeParams.ρ * Real.exp 1e-6 := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have h3 : Real.exp freeParams.ρ * Real.exp (-1e-6) ≤ Real.exp π.ρ := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have h4 := Real.exp_bound' (x := 1e-6) (by norm_num) (by norm_num) (n := 2) (by norm_num)
  have h5 : Real.exp 1e-6 ≤ 1.000002 := h4.trans (by norm_num [sum_range_succ, Nat.factorial])
  have h6 := Real.add_one_le_exp (-1e-6)
  rw [e] at h2 h3
  rw [abs_le]
  norm_num at h2 h3 h5 h6 ⊢
  constructor <;> linarith

/-- **Table 7** (`holland1981:table:7:values`), p. 47. The estimates are `ρ̂ = 3.153`, printed 3.14
in the table and 3.10 on p. 45, and `θ̂ = -2.504`, printed -2.50. The printed `α̂_i` and `β̂_j`
are within .012 and .007 of the estimates. -/
theorem table7 {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π) :
    |π.ρ - 3.153| ≤ 0.0005 ∧ |π.θ - -2.504| ≤ 0.0005 ∧ (∀ i, |π.α i - table7Alpha i| ≤ 0.012) ∧
      ∀ j ≠ 0, |π.β j - table7Beta j| ≤ 0.007 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.abs_sub_le
  rw [abs_le] at h1 h2
  refine ⟨?_, ?_, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  · have h5 := abs_le.1 (h3 i)
    have h6 : -0.0118 ≤ logOutOdds i + 2.50395 - table7Alpha i ∧
        logOutOdds i + 2.50395 - table7Alpha i ≤ 0.0118 := by
      fin_cases i <;> norm_num [logOutOdds, table7Alpha]
    rw [abs_le]
    constructor <;> linarith
  · have h5 := abs_le.1 (h4 j hj)
    have h6 : -0.0069 ≤ logInOdds j - table7Beta j ∧ logInOdds j - table7Beta j ≤ 0.0069 := by
      fin_cases j <;> norm_num [logInOdds, table7Beta]
    rw [abs_le]
    constructor <;> linarith

end Estimates

/-- **p. 45** (`holland1981:table:7:odds-ratio`): a value of 3.10 for `ρ` means that the odds ratio
of Eq. (17) is 22.2. -/
theorem exp_table7 : |Real.exp 3.10 - 22.2| ≤ 0.05 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have e : Real.exp 3.10 = Real.exp 1 ^ 3 * Real.exp 0.1 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    norm_num
  have h3 := Real.exp_bound' (x := 0.1) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  have h4 : Real.exp 0.1 ≤ 1.10518 := h3.trans (by norm_num [sum_range_succ, Nat.factorial])
  have h5 : 1.10517 ≤ Real.exp 0.1 :=
    le_trans (by norm_num [sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := 0.1) (by norm_num) 5)
  have h6 : Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
  have h7 : 2.7182818283 ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
  have h8 := mul_le_mul h6 h4 (Real.exp_pos _).le (by positivity)
  have h9 := mul_le_mul h7 h5 (by norm_num) (by positivity)
  rw [e, abs_le]
  norm_num at h8 h9 ⊢
  constructor <;> linarith

/-- The odds ratio of Eq. (17) at the estimates (`holland1981:table:7:odds-ratio-exact`) is 23.4,
for two nodes other than node 1. -/
theorem odds_ratio_sampson {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π)
    {i j : Fin 18} (hij : i ≠ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    |t.m i j * t.n i j / (t.a i j * t.a j i) - 23.4| ≤ 0.05 := by
  have h1 := Boundary.limitKappa_pos 0 π i j
  have h2 : 0 < Boundary.odds 0 π i j := by
    rw [Boundary.odds_eq_exp 0 π hj]
    exact Real.exp_pos _
  have h3 : 0 < Boundary.odds 0 π j i := by
    rw [Boundary.odds_eq_exp 0 π hi]
    exact Real.exp_pos _
  have h4 : t.m i j * t.n i j / (t.a i j * t.a j i) = Real.exp π.ρ := by
    rw [h.eq_limitTables]
    simp only [Boundary.limitTables, ite_eq_right hij, ite_eq_right hij.symm,
      Boundary.limitKappa_comm 0 π j i]
    field_simp
  have h5 := abs_le.1 h.abs_exp_rho_sub_le
  rw [h4, abs_le]
  constructor <;> linarith

/-- Nodes with the same out-degree and the same in-degree have the same estimate of attractiveness:
exchanging them does not change the likelihood, and the estimates are unique. -/
private lemma IsSampsonFit.beta_eq {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π)
    {j k : Fin 18} (hj : j ≠ 0) (hk : k ≠ 0) (hout : outDegree sampson j = outDegree sampson k)
    (hin : inDegree sampson j = inDegree sampson k) : π.β j = π.β k := by
  let σ : Equiv.Perm (Fin 18) := Equiv.swap j k
  have hσ (f : Fin 18 → ℕ) (hf : f j = f k) (i : Fin 18) : f (σ i) = f i := by
    simp only [σ, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hf]
    · rw [h2, hf]
    · rfl
  let π' : Params 18 := ⟨π.ρ, π.θ, π.α ∘ σ, π.β ∘ σ⟩
  have h1 : dyadProb (Boundary.limitTables 0 π') sampson =
      dyadProb (Boundary.limitTables 0 π) sampson :=
    Boundary.dyadProb_limitTables_comp π Certificate.inDegree_sampson_zero
      (Equiv.swap_apply_of_ne_of_ne hj.symm hk.symm) (hσ _ hout) (hσ _ hin)
  have h2 : IsFit (H₃ 18) sampson (Boundary.limitTables 0 π') := by
    refine Boundary.isFit_limitTables (C := Set.univ) (by norm_num)
      Certificate.inDegree_sampson_zero mem_H₃_iff (Set.mem_univ _) fun π'' _ ↦ ?_
    rw [h1, ← h.eq_limitTables]
    exact Boundary.dyadProb_limitTables_le (by norm_num) mem_H₃_iff h.isFit (Set.mem_univ _)
  have h3 : Boundary.limitTables 0 π' = Boundary.limitTables 0 π := by
    rw [← h.eq_limitTables]
    exact h2.unique (by simp) h.isFit
  obtain ⟨i, hij, hik⟩ : ∃ i : Fin 18, i ≠ j ∧ i ≠ k := by
    clear * -
    revert j k
    decide
  -- the ratio of the probabilities of `(1, 0)` and `(0, 0)`
  have h4 (π : Params 18) : (Boundary.limitTables 0 π).a i j / (Boundary.limitTables 0 π).n i j =
      Real.exp (π.θ + π.α i + π.β j) := by
    have h5 := Boundary.limitKappa_pos 0 π i j
    simp only [Boundary.limitTables, ite_eq_right hij, Boundary.odds, ite_eq_right hj]
    field_simp
  have h5 := h4 π'
  rw [h3, h4 π, Real.exp_eq_exp] at h5
  simp only [π', Function.comp, σ, Equiv.swap_apply_of_ne_of_ne hij hik,
    Equiv.swap_apply_left] at h5
  linarith

/-- **p. 47** (`holland1981:table:7:beta-monotone`): the estimates `β̂_j` are nearly a monotonic
function of the in-degrees `X_{+j}`. The exception is node 16: it receives as many choices as node
18, and has a smaller estimate. -/
theorem table7_beta_monotone {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π) :
    (∀ j ≠ 0, ∀ k ≠ 0, inDegree sampson j < inDegree sampson k → π.β j < π.β k) ∧
      (∀ j ≠ 0, ∀ k ≠ 0, j ≠ 15 → k ≠ 15 → inDegree sampson j = inDegree sampson k →
        π.β j = π.β k) ∧
      inDegree sampson 15 = inDegree sampson 17 ∧ π.β 15 < π.β 17 := by
  obtain ⟨-, -, -, h1⟩ := h.abs_sub_le
  refine ⟨fun j hj k hk hjk ↦ ?_, fun j hj k hk hj' hk' hjk ↦ ?_, by decide +kernel, ?_⟩
  · have h2 := abs_le.1 (h1 j hj)
    have h3 := abs_le.1 (h1 k hk)
    let q : Fin 18 → ℚ := ![0, 1.25246, 0.48856, -0.61895, 0.48856, -0.61895, -0.61895, 1.25246,
      0.48856, 1.25246, -0.61895, -0.61895, 0.89683, -1.53480, -0.61895, -0.25322, -0.61895,
      0.00078]
    have h4 (j : Fin 18) : Certificate.logInOdds j = q j := by
      fin_cases j <;> norm_num [Certificate.logInOdds, q]
    have h5 : ∀ j ≠ 0, ∀ k ≠ 0, inDegree sampson j < inDegree sampson k →
        q j + 1 / 1000 < q k := by
      decide +kernel
    have h6 := Rat.cast_lt (K := ℝ).2 (h5 j hj k hk hjk)
    push_cast at h6
    rw [h4] at h2 h3
    linarith
  · refine h.beta_eq hj hk ?_ hjk
    have h2 : ∀ j ≠ 0, j ≠ 15 → outDegree sampson j = 3 := by decide +kernel
    rw [h2 j hj hj', h2 k hk hk']
  · have h2 := abs_le.1 (h1 15 (by decide))
    have h3 := abs_le.1 (h1 17 (by decide))
    have e1 : Certificate.logInOdds 15 = -0.25322 := rfl
    have e2 : Certificate.logInOdds 17 = 0.00078 := rfl
    rw [e1] at h2
    rw [e2] at h3
    linarith

/-- **p. 47** (`holland1981:table:7:rho-zero`): under `ρ = 0` the estimates of the relative
attractiveness of nodes 16 and 18 differ little, by .026, and in the opposite direction: node 16 is
the more attractive one. The paper says that assuming `ρ = 0` would imply no difference between the
two. That holds when the `α_i` are assumed to be zero too (`table7_rho_alpha_zero`), not for the
estimates under `H₁`. -/
theorem table7_rho_zero {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₁ 18) t π) :
    |π.β 15 - π.β 17 - 0.026| ≤ 0.001 := by
  obtain ⟨-, -, h2, -⟩ := h.near₁
  obtain ⟨h3, -, -, -⟩ := Certificate.abs_params_sub_le h.sum_α
    Certificate.isNearMax_zeroParams.sum_α h.sum_β Certificate.isNearMax_zeroParams.sum_β h2
  have h4 := abs_le.1 (h3 15 (by decide))
  have h5 := abs_le.1 (h3 17 (by decide))
  have h6 := abs_le.1 Certificate.abs_log_inOddsZero_sub_le.1
  have h7 := abs_le.1 Certificate.abs_log_inOddsZero_sub_le.2
  have e1 : Certificate.zeroParams.β 15 = Real.log (Certificate.inOddsZero 15 / 10 ^ 18) -
      Certificate.meanCol Certificate.inOddsZero := rfl
  have e2 : Certificate.zeroParams.β 17 = Real.log (Certificate.inOddsZero 17 / 10 ^ 18) -
      Certificate.meanCol Certificate.inOddsZero := rfl
  rw [e1] at h4
  rw [e2] at h5
  rw [abs_le]
  constructor <;> linarith

/-- **p. 47** (`holland1981:table:7:rho-alpha-zero`): under `ρ = 0` and `α_i = 0` there are
estimates, and nodes 16 and 18 have the same estimated probability of being chosen by each of the
other nodes, since both have the in-degree 3. -/
theorem table7_rho_alpha_zero : (∃ t, IsFit {π | π ∈ H₁ 18 ∧ ∀ i, π.α i = 0} sampson t) ∧
    ∀ t, IsFit {π | π ∈ H₁ 18 ∧ ∀ i, π.α i = 0} sampson t → ∀ i, i ≠ 15 → i ≠ 17 →
      t.m i 15 + t.a i 15 = t.m i 17 + t.a i 17 := by
  refine ⟨exists_isFit_columns _, fun t h i hi hi' ↦ ?_⟩
  rw [h.tie_columns hi, h.tie_columns hi',
    show inDegree sampson 15 = inDegree sampson 17 by decide +kernel]

/-- **p. 47** (`holland1981:table:7:alpha-monotone`): the estimates `α̂_i` are not monotonically
related to the out-degrees `X_{i+}`. Node 14 has a smaller out-degree and a larger estimate than
node 16. -/
theorem table7_alpha_not_monotone {t : Tables 18} {π : Params 18} (h : IsSampsonFit (H₃ 18) t π) :
    outDegree sampson 13 < outDegree sampson 15 ∧ π.α 15 < π.α 13 := by
  refine ⟨by decide +kernel, ?_⟩
  obtain ⟨-, -, h1, -⟩ := h.abs_sub_le
  have h2 := abs_le.1 (h1 15)
  have h3 := abs_le.1 (h1 13)
  have e1 : Certificate.logOutOdds 15 = -2.02345 := rfl
  have e2 : Certificate.logOutOdds 13 = -2.00783 := rfl
  rw [e1] at h2
  rw [e2] at h3
  linarith

/-! ### The fitted values and the residuals -/

/-- The entries of **Table 4** (`holland1981:table:4`), p. 45: `100 p̂_ij`. -/
def table4 : Matrix (Fin 18) (Fin 18) ℤ :=
  !![0, 47, 29, 12, 29, 12, 12, 47, 29, 47, 12, 12, 38, 5, 12, 16, 12, 20;
    0, 0, 23, 12, 23, 12, 12, 33, 23, 33, 12, 12, 28, 6, 12, 19, 12, 18;
    0, 33, 0, 12, 22, 12, 12, 33, 22, 33, 12, 12, 28, 6, 12, 18, 12, 17;
    0, 34, 22, 0, 22, 10, 10, 34, 22, 34, 10, 10, 28, 5, 10, 16, 10, 16;
    0, 33, 22, 12, 0, 12, 12, 33, 22, 33, 12, 12, 28, 6, 12, 18, 12, 17;
    0, 34, 22, 10, 22, 0, 10, 34, 22, 34, 10, 10, 28, 5, 10, 16, 10, 16;
    0, 34, 22, 10, 22, 10, 0, 34, 22, 34, 10, 10, 28, 5, 10, 16, 10, 16;
    0, 33, 23, 12, 23, 12, 12, 0, 23, 33, 12, 12, 28, 6, 12, 19, 12, 18;
    0, 33, 22, 12, 22, 12, 12, 33, 0, 33, 12, 12, 28, 6, 12, 18, 12, 17;
    0, 33, 23, 12, 23, 12, 12, 33, 23, 0, 12, 12, 28, 6, 12, 19, 12, 18;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 0, 10, 28, 5, 10, 16, 10, 16;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 10, 0, 28, 5, 10, 16, 10, 16;
    0, 33, 23, 12, 23, 12, 12, 33, 23, 33, 12, 12, 0, 6, 12, 19, 12, 18;
    0, 35, 21, 9, 21, 9, 9, 35, 21, 35, 9, 9, 28, 0, 9, 14, 9, 15;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 10, 10, 28, 5, 0, 16, 10, 16;
    0, 43, 30, 15, 30, 15, 15, 43, 30, 43, 15, 15, 36, 8, 15, 0, 15, 23;
    0, 34, 22, 10, 22, 10, 10, 34, 22, 34, 10, 10, 28, 5, 10, 16, 0, 16;
    0, 33, 22, 11, 22, 11, 11, 33, 22, 33, 11, 11, 27, 5, 11, 18, 11, 0]

/-- The probabilities of the ties at the member of the certificate, in units of `10⁻²⁰`. -/
private abbrev tieNumerator (i j : Fin 18) : ℕ :=
  Certificate.tieTable Certificate.outOdds Certificate.inOdds Certificate.oddsRatio i j

/-- The estimates of the probabilities of the ties. -/
private lemma IsFit.abs_tie_sub_le {t : Tables 18} (h : IsFit (H₃ 18) sampson t) (i j : Fin 18) :
    |t.m i j + t.a i j - tieNumerator i j / 10 ^ 20| ≤ 1.1e-5 := by
  obtain ⟨⟨t', π, h'⟩, -⟩ := exists_isSampsonFit
  obtain rfl : t = t' := h.unique (by simp) h'.isFit
  obtain ⟨-, h1, h2, -⟩ := h'.near₃
  have h3 := abs_le.1 (Certificate.abs_tie_sub_tie_le h1 h2 i j)
  have h4 := abs_le.1 (Certificate.abs_tie_sub_le Certificate.isNearFit (by decide +kernel) i j)
  rw [h'.eq_limitTables, abs_le]
  have e : Certificate.freeParams = Certificate.params Certificate.outOdds Certificate.inOdds
    Certificate.oddsRatio := rfl
  rw [e] at h3
  norm_num at h3 h4 ⊢
  constructor <;> linarith

/-- **Table 4, the values** (`holland1981:table:4:values`), p. 45: the printed entries are within
one unit of `100 p̂_ij`, where `p̂_ij = m̂_ij + â_ij`. Most of them are truncated, not rounded. -/
theorem table4_values {t : Tables 18} (h : IsFit (H₃ 18) sampson t) (i j : Fin 18) :
    |100 * (t.m i j + t.a i j) - table4 i j| ≤ 1 := by
  have h1 := abs_le.1 (h.abs_tie_sub_le i j)
  have h2 : ∀ i j, 10 ^ 20 * table4 i j ≤ 100 * (tieNumerator i j : ℤ) + 998 * 10 ^ 17 ∧
      100 * (tieNumerator i j : ℤ) ≤ 10 ^ 20 * table4 i j + 998 * 10 ^ 17 := by
    decide +kernel
  have h3 : (10 ^ 20 * table4 i j : ℝ) ≤ 100 * tieNumerator i j + 998 * 10 ^ 17 := by
    exact_mod_cast (h2 i j).1
  have h4 : (100 * tieNumerator i j : ℝ) ≤ 10 ^ 20 * table4 i j + 998 * 10 ^ 17 := by
    exact_mod_cast (h2 i j).2
  rw [abs_le]
  norm_num at h1 h3 h4 ⊢
  constructor <;> linarith

/-- **Table 4, the margins** (`holland1981:table:4:margins`), p. 45: `p̂_{i+} = X_{i+}` and
`p̂_{+j} = X_{+j}`. -/
theorem table4_margins {t : Tables 18} (h : IsFit (H₃ 18) sampson t) :
    (∀ i, ∑ j, (t.m i j + t.a i j) = outDegree sampson i) ∧
      ∀ j, ∑ i, (t.m i j + t.a i j) = inDegree sampson j := by
  obtain ⟨t', h1, ⟨-, h2, h3⟩, -⟩ := cycle_tendsto sampson
  obtain rfl : t = t' := h.unique (by simp) h1
  exact ⟨fun i ↦ (h2 i).symm, fun j ↦ (h3 j).symm⟩

/-- The entries of **Table 5** (`holland1981:table:5`), p. 46: `100 r_ij`, where
`r_ij = X_ij - p̂_ij`. -/
def table5 : Matrix (Fin 18) (Fin 18) ℤ :=
  !![0, 53, 71, -12, 71, -12, -12, -47, -29, -47, -12, -12, -38, -5, 88, -16, -12, -20;
    0, 0, 77, -12, 77, 88, -12, -33, -23, -33, -12, -12, -28, -6, -12, -19, -12, -18;
    0, 67, 0, -12, -22, -12, 88, 67, -22, -33, -12, -12, -28, -6, -12, -18, -12, -17;
    0, 66, 78, 0, 78, -10, -10, -34, -22, -34, -10, -10, -28, -5, -10, -16, -10, -16;
    0, 67, -22, 88, 0, 88, -12, -33, -22, -33, -12, -12, -28, -6, -12, -18, -12, -17;
    0, 66, -22, -10, -22, 0, 90, -34, -22, -34, 90, -10, -28, -5, -10, -16, -10, -16;
    0, -34, 78, 90, 78, -10, 0, -34, -22, -34, -10, -10, -28, -5, -10, -16, -10, -16;
    0, -33, -23, -12, -23, -12, -12, 0, 77, 67, -12, -12, 72, -6, -12, -19, -12, -18;
    0, -33, -22, -12, -22, -12, -12, 67, 0, -33, 88, -12, -28, -6, -12, 82, -12, -17;
    0, -33, -23, -12, -23, -12, -12, 67, 77, 0, -12, -12, 72, -6, -12, -19, -12, -18;
    0, -34, -22, -10, -22, -10, -10, 66, 78, -34, 0, 90, -28, -5, -10, -16, -10, -16;
    0, -34, -22, -10, -22, -10, -10, 66, -22, 66, -10, 0, 72, -5, -10, -16, -10, -16;
    0, -33, -23, -12, -23, -12, -12, 67, -23, 67, -12, -12, 0, 94, -12, -19, -12, -18;
    0, -35, -21, -9, -21, -9, -9, -35, -21, 65, -9, 91, 72, 0, -9, -14, -9, -15;
    0, 66, -22, -10, -22, -10, -10, -34, -22, -34, -10, -10, 72, -5, 0, -16, -10, 84;
    0, -43, -30, -15, -30, -15, -15, -43, 70, -43, -15, -15, -36, -8, 85, 0, 85, 77;
    0, -34, -22, -10, -22, -10, -10, -34, -22, 66, -10, -10, -28, -5, -10, 84, 0, 84;
    0, -33, -22, -11, -22, -11, -11, -33, -22, 67, -11, -11, -27, -5, -11, 82, 89, 0]

/-- The entries of Table 4, as a function of the two nodes. -/
private def entry4 (i j : Fin 18) : ℤ := table4 i j

/-- The entries of Table 5, as a function of the two nodes. -/
private def entry5 (i j : Fin 18) : ℤ := table5 i j

/-- **Table 5** (`holland1981:table:5:values`), p. 46: the residuals are computed from Figure 5 and
from the entries of Table 4. -/
theorem table5_eq (i j : Fin 18) : table5 i j = 100 * entry sampson i j - table4 i j := by
  have h : ∀ i j, entry5 i j = 100 * entry sampson i j - entry4 i j := by decide +kernel
  exact h i j

/-- **Table 6** (`holland1981:table:6`), p. 46: the numbers of residuals of Table 5 with each tenths
digit, from 9 down to -4, and their percentages, rounded, which add up to 101. No positive residual
has a digit below 5, and the digit 0 belongs to the 22 negative residuals above -.10. -/
theorem table6 :
    (fun d : Fin 10 ↦ #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ 10 * (d : ℤ) ≤ table5 e.1 e.2 ∧
        table5 e.1 e.2 < 10 * d + 10 ∧ table5 e.1 e.2 ≠ 0}) = ![0, 0, 0, 0, 0, 1, 17, 18, 14, 6] ∧
      (fun d : Fin 5 ↦ #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ table5 e.1 e.2 ≤ -10 * (d : ℤ) ∧
        -10 * (d : ℤ) - 10 < table5 e.1 e.2 ∧ table5 e.1 e.2 ≠ 0}) = ![22, 126, 48, 32, 5] ∧
      #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ table5 e.1 e.2 ≠ 0} = 289 ∧
      (fun k ↦ round (100 * (![6, 14, 18, 17, 1, 22, 126, 48, 32, 5] : Fin 10 → ℚ) k / 289)) =
        ![2, 5, 6, 6, 0, 8, 44, 17, 11, 2] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The nodes `j` that **Figure 6** (`holland1981:fig:6`), p. 46, marks with `+` in the row of
`i`. -/
def figure6 : Fin 18 → List (Fin 18) :=
  ![[2, 4, 14], [2, 4, 5], [6], [2, 4], [3, 5], [6, 10], [2, 3, 4], [8, 12], [10, 15], [8, 12],
    [8, 11], [12], [13], [11, 12], [12, 17], [8, 14, 16, 17], [15, 17], [15, 16]]

/-- **Figure 6** (`holland1981:fig:6:codes`), p. 46: the coded residuals of Table 5. The residuals
that are .70 or larger are coded `+`, and none is -.70 or smaller. -/
theorem figure6_codes :
    (∀ i j, i ≠ j → (70 ≤ table5 i j ↔ j ∈ figure6 i)) ∧ ∀ i j, i ≠ j → -70 < table5 i j := by
  have h : (∀ i j, i ≠ j → (70 ≤ entry5 i j ↔ j ∈ figure6 i)) ∧
      ∀ i j, i ≠ j → -70 < entry5 i j := by
    decide +kernel
  exact h

/-- **p. 44** (`holland1981:fig:6:most`): most of the relational ties are "unexpected": 38 of the 56
ties have a residual of .70 or larger in Table 5. -/
theorem most_ties_unexpected :
    edges sampson < 2 * #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ 70 ≤ table5 e.1 e.2} := by
  decide +kernel

/-- The six most unexpected ties (p. 44): (6, 7), (6, 11), (7, 4), (11, 12), (13, 14) and
(14, 12). -/
def unexpectedTies : Finset (Fin 18 × Fin 18) :=
  {(5, 6), (5, 10), (6, 3), (10, 11), (12, 13), (13, 11)}

/-- **p. 44** (`holland1981:table:5:unexpected`): the residuals of Table 5 range from .94 down to
-.47, the bulk of them are negative, and six of them, those of the unexpected ties, are .90 or
larger. -/
theorem table5_unexpected :
    (∀ i j, i ≠ j → table5 i j ∈ Set.Icc (-47) 94) ∧ table5 12 13 = 94 ∧ table5 0 7 = -47 ∧
      289 < 2 * #{e : Fin 18 × Fin 18 | e.1 ≠ e.2 ∧ table5 e.1 e.2 < 0} ∧
      ∀ i j, i ≠ j → (90 ≤ table5 i j ↔ (i, j) ∈ unexpectedTies) := by
  have h1 : ∀ i j, i ≠ j → -47 ≤ entry5 i j ∧ entry5 i j ≤ 94 := by decide +kernel
  have h2 : ∀ i j, i ≠ j → (90 ≤ entry5 i j ↔ (i, j) ∈ unexpectedTies) := by decide +kernel
  exact ⟨h1, by decide +kernel, by decide +kernel, by decide +kernel, h2⟩

/-- The blocks of White, Boorman and Breiger, shown by the dashed lines of **Figure 5**
(`holland1981:fig:5:blocks`), p. 45. -/
def sampsonBlock (i : Fin 18) : Fin 3 := if i.1 < 7 then 0 else if i.1 < 14 then 1 else 2

/-- **Figure 5, the caption** (`holland1981:fig:5:block-ties`), p. 45: the numbers of ties from
block to block. The blocks have high densities of ties, 19/42, 20/42 and 8/12, and the densities
between blocks are at most 4/28. -/
theorem sampson_block_ties :
    (fun r s ↦ #{e : Fin 18 × Fin 18 | sampsonBlock e.1 = r ∧ sampsonBlock e.2 = s ∧
        sampson.1 e.1 e.2 = true} : Fin 3 → Fin 3 → ℕ) = !![19, 2, 1; 0, 20, 1; 1, 4, 8] := by
  have h : ∀ r s : Fin 3, #{e : Fin 18 × Fin 18 | sampsonBlock e.1 = r ∧ sampsonBlock e.2 = s ∧
      sampson.1 e.1 e.2 = true} =
        ![![19, 2, 1], ![0, 20, 1], ![1, 4, 8]] r s := by
    decide +kernel
  exact funext₂ h

/-- **p. 45** (`holland1981:table:5:blocks`): except for (6, 11), the six unexpected ties are within
the blocks, and except for (13, 14) they are not reciprocated. -/
theorem unexpectedTies_blocks (e : Fin 18 × Fin 18) (he : e ∈ unexpectedTies) :
    sampson.1 e.1 e.2 = true ∧ (sampsonBlock e.1 = sampsonBlock e.2 ↔ e ≠ (5, 10)) ∧
      (sampson.1 e.2 e.1 = true ↔ e = (12, 13)) := by
  revert e
  decide +kernel

/-- The residuals at the member of the certificate, in units of `10⁻²⁰`. -/
private abbrev residual (i j : Fin 18) : ℤ := 10 ^ 20 * entry sampson i j - tieNumerator i j

/-- The residuals of the maximum likelihood estimates (`holland1981:table:5:exact`), without the
truncation of Table 4. The residuals of the six unexpected ties are the largest. Those of (13, 14)
and (14, 12) are above .90, and the other four are .893. The ties marked in Figure 6 are those with
a residual of at least .70, but for (16, 9), whose residual is .698. -/
theorem residuals_sampson {t : Tables 18} (h : IsFit (H₃ 18) sampson t) :
    (∀ i j, i ≠ j → (i, j) ∉ unexpectedTies → entry sampson i j - (t.m i j + t.a i j) < 0.89) ∧
      (∀ e ∈ unexpectedTies, 0.89 < entry sampson e.1 e.2 - (t.m e.1 e.2 + t.a e.1 e.2)) ∧
      (∀ e ∈ unexpectedTies, 0.9 ≤ entry sampson e.1 e.2 - (t.m e.1 e.2 + t.a e.1 e.2) ↔
        e = (12, 13) ∨ e = (13, 11)) ∧
      (∀ i j, i ≠ j → (0.7 ≤ entry sampson i j - (t.m i j + t.a i j) ↔
        j ∈ figure6 i ∧ (i, j) ≠ (15, 8))) ∧
      ∀ i j, i ≠ j → entry sampson i j - (t.m i j + t.a i j) ∈ Set.Icc (-0.477) 0.937 := by
  have key (i j : Fin 18) : |entry sampson i j - (t.m i j + t.a i j) - residual i j / 10 ^ 20| ≤
      1.1e-5 := by
    have h1 := h.abs_tie_sub_le i j
    rw [abs_sub_comm] at h1
    refine le_trans (le_of_eq (congrArg _ ?_)) h1
    simp only [residual]
    push_cast
    ring
  have lower {i j : Fin 18} {c : ℤ} (hc : c ≤ residual i j) :
      (c / 10 ^ 20 : ℝ) - 1.1e-5 ≤ entry sampson i j - (t.m i j + t.a i j) := by
    have h1 := abs_le.1 (key i j)
    have h2 : (c / 10 ^ 20 : ℝ) ≤ residual i j / 10 ^ 20 := by gcongr
    linarith
  have upper {i j : Fin 18} {c : ℤ} (hc : residual i j ≤ c) :
      entry sampson i j - (t.m i j + t.a i j) ≤ (c / 10 ^ 20 : ℝ) + 1.1e-5 := by
    have h1 := abs_le.1 (key i j)
    have h2 : (residual i j / 10 ^ 20 : ℝ) ≤ c / 10 ^ 20 := by gcongr
    linarith
  refine ⟨fun i j hij he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩,
    fun i j hij ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · have h1 : ∀ i j, i ≠ j → (i, j) ∉ unexpectedTies → residual i j ≤ 88990 * 10 ^ 15 := by
      decide +kernel
    refine (upper (h1 i j hij he)).trans_lt ?_
    norm_num
  · have h1 : ∀ e ∈ unexpectedTies, 89010 * 10 ^ 15 ≤ residual e.1 e.2 := by decide +kernel
    refine lt_of_lt_of_le ?_ (lower (h1 e he))
    norm_num
  · by_contra h2
    have h3 : ∀ e ∈ unexpectedTies, ¬ (e = (12, 13) ∨ e = (13, 11)) →
        residual e.1 e.2 ≤ 89990 * 10 ^ 15 := by decide +kernel
    have h4 := h1.trans (upper (h3 e he h2))
    norm_num at h4
  · have h3 : ∀ e ∈ unexpectedTies, e = (12, 13) ∨ e = (13, 11) →
        90010 * 10 ^ 15 ≤ residual e.1 e.2 := by decide +kernel
    refine le_trans ?_ (lower (h3 e he h1))
    norm_num
  · by_contra h2
    have h3 : ∀ i j, i ≠ j → ¬ (j ∈ figure6 i ∧ (i, j) ≠ (15, 8)) →
        residual i j ≤ 69990 * 10 ^ 15 := by decide +kernel
    have h4 := h1.trans (upper (h3 i j hij h2))
    norm_num at h4
  · have h3 : ∀ i j, i ≠ j → j ∈ figure6 i ∧ (i, j) ≠ (15, 8) →
        70010 * 10 ^ 15 ≤ residual i j := by decide +kernel
    refine le_trans ?_ (lower (h3 i j hij h1))
    norm_num
  · have h1 : ∀ i j, i ≠ j → -47690 * 10 ^ 15 ≤ residual i j := by decide +kernel
    refine le_trans ?_ (lower (h1 i j hij))
    norm_num
  · have h1 : ∀ i j, i ≠ j → residual i j ≤ 93690 * 10 ^ 15 := by decide +kernel
    refine (upper (h1 i j hij)).trans ?_
    norm_num

/-! ### Reciprocity -/

/-- **p. 47** (`holland1981:eq:66:sampson`): for Sampson's data the estimate of Eq. (66) is 2.30,
and the odds ratio is 9.94, printed 10.0. -/
theorem equation66_sampson :
    mutuals sampson = 15 ∧ asymmetrics sampson = 26 ∧ nulls sampson = 112 ∧
      |Real.log (4 * 15 * 112 / 26 ^ 2) - 2.30| ≤ 0.005 ∧
      |(4 * 15 * 112 / 26 ^ 2 : ℝ) - 9.94| ≤ 0.005 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · have e (y : ℝ) : Real.exp (2 + y) = Real.exp 1 ^ 2 * Real.exp y := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    have h1 : 2.295 ≤ Real.log (4 * 15 * 112 / 26 ^ 2) := by
      rw [Real.le_log_iff_exp_le (by norm_num), show (2.295 : ℝ) = 2 + 0.295 by norm_num, e]
      have h2 := Real.exp_bound' (x := 0.295) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      have h3 : Real.exp 0.295 ≤ 1.3432 := h2.trans (by norm_num [sum_range_succ, Nat.factorial])
      have h4 : Real.exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := by
        gcongr
        exact Real.exp_one_lt_d9.le
      refine (mul_le_mul h4 h3 (Real.exp_pos _).le (by positivity)).trans ?_
      norm_num
    have h2 : Real.log (4 * 15 * 112 / 26 ^ 2) ≤ 2.305 := by
      rw [Real.log_le_iff_le_exp (by norm_num), show (2.305 : ℝ) = 2 + 0.305 by norm_num, e]
      have h3 := Real.sum_le_exp_of_nonneg (x := 0.305) (by norm_num) 4
      have h4 : 1.356 ≤ Real.exp 0.305 :=
        le_trans (by norm_num [sum_range_succ, Nat.factorial]) h3
      have h5 : 2.7182818283 ^ 2 ≤ Real.exp 1 ^ 2 := by
        gcongr
        exact Real.exp_one_gt_d9.le
      refine le_trans ?_ (mul_le_mul h5 h4 (by norm_num) (by positivity))
      norm_num
    rw [abs_le]
    constructor <;> linarith
  · norm_num [abs_le]

/-- **p. 47** (`holland1981:llr:sampson`): the value of the log-likelihood ratio statistic for the
test of `H₁` against `H₃` is 30.41. -/
theorem llr_sampson :
    |-2 * Real.log (likelihoodRatio (H₁ 18) (H₃ 18) sampson) - 30.41| ≤ 0.005 := by
  obtain ⟨⟨t, π, h⟩, t', π', h'⟩ := exists_isSampsonFit
  have e {H : Set (Params 18)} {t : Tables 18} {π : Params 18} (h : IsSampsonFit H t π) :
      sSup ((fun π ↦ p1 π sampson) '' H) = Certificate.lik π := by
    obtain ⟨π', hπ', -⟩ := h.isFit.exists_tendsto
    rw [h.isFit.isLUB.csSup_eq ⟨_, π' 0, hπ' 0, rfl⟩, h.eq_limitTables, Certificate.lik]
  obtain ⟨h1, -, -, h2⟩ := h.near₃
  obtain ⟨h3, -, -, h4⟩ := h'.near₁
  have h5 := Real.log_le_log (Certificate.lik_pos _) h1
  have h6 := Real.log_le_log (Certificate.lik_pos _) h3
  obtain ⟨h7, h8⟩ := Certificate.log_lik_sub_log_lik
  rw [likelihoodRatio, e h, e h',
    Real.log_div (Certificate.lik_pos _).ne' (Certificate.lik_pos _).ne', abs_le]
  norm_num at h2 h4 h7 h8 ⊢
  constructor <;> linarith

/-- The tail of the chi-squared distribution with one degree of freedom is at most the one of the
exponential distribution with the density `e^(-x/2)`, on the values that are at least 1. -/
private lemma chiSquared_one_real_Ici_le {c : ℝ} (hc : 1 ≤ c) :
    (chiSquared 1).real (Set.Ici c) ≤ 2 * Real.exp (-(c / 2)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) (Set.Ioi c) :=
    integrableOn_exp_mul_Ioi (by norm_num) _
  have h1 : chiSquared 1 (Set.Ici c) ≤
      ENNReal.ofReal (∫ x in Set.Ioi c, Real.exp (-(1 / 2) * x)) := by
    rw [chiSquared, Nat.cast_one, gammaMeasure, withDensity_apply _ measurableSet_Ici,
      setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
    have hx1 : 1 ≤ x := hc.trans (Set.mem_Ioi.1 hx).le
    rw [gammaPDFReal, ite_eq_left (zero_le_one.trans hx1), Real.Gamma_one_half_eq]
    have h2 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h3 : x ^ ((1 : ℝ) / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have h4 : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
    have h5 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) / √Real.pi ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h2.trans h4
    rw [neg_mul]
    refine mul_le_of_le_one_left (Real.exp_pos _).le
      ((mul_le_of_le_one_left (by positivity) h5).trans h3)
  have h3 : ∫ x in Set.Ioi c, Real.exp (-(1 / 2) * x) = 2 * Real.exp (-(c / 2)) := by
    rw [integral_exp_mul_Ioi (by norm_num)]
    norm_num
    ring_nf
  rw [h3] at h1
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- **p. 47** (`holland1981:llr:sampson:significance`): referred to the chi-squared distribution
with one degree of freedom, this value is significant at the usual levels: the values from 30.40 on
have a probability below .001. -/
theorem chiSquared_one_llr : (chiSquared 1).real (Set.Ici 30.40) < 0.001 := by
  refine (chiSquared_one_real_Ici_le (by norm_num)).trans_lt ?_
  have h1 : 2.7 ^ 15 ≤ Real.exp (30.40 / 2) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by norm_num : ((15 : ℕ) : ℝ) * 1 ≤ 30.40 / 2))
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  norm_num at h1 ⊢
  linarith

/-- **p. 44** (`holland1981:table:3:intran`): the value `τ(intran) = -4.92` is significantly
negative: the standard normal distribution gives the values up to it a probability below .0001. -/
theorem table3_intran : (gaussianReal 0 1).real (Set.Iic (-4.92)) < 0.0001 := by
  have h : (gaussianReal 0 1).real (Set.Iic (-4.92)) ≤
      (chiSquared 1).real (Set.Ici (4.92 ^ 2)) := by
    rw [chiSquared, Nat.cast_one, ← map_sq_gaussianReal, map_measureReal_apply (by fun_prop)
      measurableSet_Ici]
    refine measureReal_mono fun x hx ↦ ?_
    have hx : x ≤ -4.92 := hx
    show (4.92 : ℝ) ^ 2 ≤ x ^ 2
    nlinarith
  refine (h.trans (chiSquared_one_real_Ici_le (by norm_num))).trans_lt ?_
  have h1 : 2.7 ^ 12 ≤ Real.exp (4.92 ^ 2 / 2) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by norm_num : ((12 : ℕ) : ℝ) * 1 ≤ 4.92 ^ 2 / 2))
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  norm_num at h1 ⊢
  linarith

/-! ### The triad census -/

/-- **Table 8, the triad census** (`holland1981:table:8:census`), p. 47. -/
theorem triadCensus_sampson : triadCensus sampson =
    ![293, 257, 155, 7, 13, 20, 27, 13, 3, 1, 9, 7, 1, 3, 5, 2] := by
  have h : ∀ k, (∑ i, ∑ j with i < j, ∑ l with j < l,
      if triadType (sampson.1 i j) (sampson.1 j i) (sampson.1 j l) (sampson.1 l j) (sampson.1 i l)
        (sampson.1 l i) = k then 1 else 0) =
        ![293, 257, 155, 7, 13, 20, 27, 13, 3, 1, 9, 7, 1, 3, 5, 2] k := by
    decide +kernel
  exact funext fun k ↦ (triadCensus_eq_sum sampson k).trans (h k)

/-- The expected values of **Table 8** (`holland1981:table:8:expected`), p. 47, from the method of
Holland and Leinhardt (1975). -/
def table8Expected : Fin 16 → ℚ :=
  ![307.82, 231.16, 140.53, 9.99, 17.35, 23.64, 38.71, 21.05, 2.66, 0.62, 14.42, 1.98, 1.00, 2.48,
    2.37, 0.23]

/-- **Table 8, the differences** (`holland1981:table:8:differences`), p. 47: the differences between
the observed and the expected triad counts. That of the triad 030C is .38, printed .36. -/
theorem table8_differences : (fun k ↦ triadCensus sampson k - table8Expected k) =
    ![-14.82, 25.84, 14.47, -2.99, -4.35, -3.64, -11.71, -8.05, 0.34, 0.38, -5.42, 5.02, 0, 0.52,
      2.63, 1.77] := by
  rw [triadCensus_sampson]
  funext k
  fin_cases k <;> norm_num [table8Expected]

/-- The tail of the chi-squared distribution with ten degrees of freedom,
`P(χ²₁₀ ≥ c) = e^(-c/2) ∑_{k < 5} (c/2)^k / k!`. -/
private lemma chiSquared_ten_real_Ici {c : ℝ} (hc : 0 ≤ c) : (chiSquared 10).real (Set.Ici c) =
    Real.exp (-(c / 2)) * ∑ k ∈ range 5, (c / 2) ^ k / k.factorial := by
  let G : ℝ → ℝ := fun x ↦
    1 + x / 2 + (x / 2) ^ 2 / 2 + (x / 2) ^ 3 / 6 + (x / 2) ^ 4 / 24
  let F : ℝ → ℝ := fun x ↦ -(Real.exp (-(x / 2)) * G x)
  have hF (x : ℝ) : HasDerivAt F (x ^ 4 / 768 * Real.exp (-(x / 2))) x := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x / 2))) (Real.exp (-(x / 2)) * -(1 / 2)) x :=
      h1.fun_neg.exp
    have h3 : HasDerivAt G (1 / 2 + x / 2 / 2 + (x / 2) ^ 2 / 4 + (x / 2) ^ 3 / 12) x := by
      have := ((((h1.const_add 1).fun_add ((h1.fun_pow 2).div_const 2)).fun_add
        ((h1.fun_pow 3).div_const 6)).fun_add ((h1.fun_pow 4).div_const 24))
      refine this.congr_deriv ?_
      norm_num
      ring
    refine (h2.fun_mul h3).fun_neg.congr_deriv ?_
    simp only [G]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
    have h2 (n : ℕ) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h1
    have h3 := ((((h2 0).add (h2 1)).add ((h2 2).div_const 2)).add ((h2 3).div_const 6)).add
      ((h2 4).div_const 24)
    have h4 := h3.neg
    simp only [zero_div, add_zero, neg_zero] at h4
    refine h4.congr fun x ↦ ?_
    simp only [Function.comp, F, G]
    ring
  have hpos (x : ℝ) : 0 ≤ x ^ 4 / 768 * Real.exp (-(x / 2)) := by positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' (a := c) (fun x _ ↦ hF x) (fun x _ ↦ hpos x) hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (fun x _ ↦ hF x) hint hlim
  have hG : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h1 : chiSquared 10 (Set.Ici c) =
      ENNReal.ofReal (∫ x in Set.Ioi c, x ^ 4 / 768 * Real.exp (-(x / 2))) := by
    rw [chiSquared, gammaMeasure, withDensity_apply _ measurableSet_Ici,
      setLIntegral_congr Ioi_ae_eq_Ici.symm,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall hpos)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg ENNReal.ofReal ?_
    have hx0 : 0 ≤ x := hc.trans (Set.mem_Ioi.1 hx).le
    have e1 : ((10 : ℕ) : ℝ) / 2 = 5 := by norm_num
    have e2 : (1 / 2 : ℝ) ^ (5 : ℝ) = 1 / 32 := by
      rw [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have e3 : x ^ ((5 : ℝ) - 1) = x ^ 4 := by
      rw [show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    rw [gammaPDFReal, ite_eq_left hx0, e1, e2, e3, hG, one_div_mul_eq_div]
    ring
  rw [measureReal_def, h1, ENNReal.toReal_ofReal (integral_nonneg hpos), hval]
  norm_num [F, G, sum_range_succ, Nat.factorial]

/-- **pp. 44 and 47** (`holland1981:table:8:tau`): from the values `τ(intran) = -4.92` and
`τ²(max) = 38.37` of Table 3, `τ²(intran)` is 24.21, the ratio of the two is .63, and `τ²(max)`
exceeds the .005 cut-off level of the chi-squared distribution with 10 degrees of freedom. -/
theorem table8_tau :
    |(-4.92 : ℝ) ^ 2 - 24.21| ≤ 0.005 ∧ |(-4.92 : ℝ) ^ 2 / 38.37 - 0.63| ≤ 0.005 ∧
      (chiSquared 10).real (Set.Ici 38.37) < 0.005 := by
  refine ⟨by norm_num [abs_le], by norm_num [abs_le], ?_⟩
  rw [chiSquared_ten_real_Ici (by norm_num)]
  have h1 : 2.7 ^ 19 ≤ Real.exp (38.37 / 2) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (by norm_num : ((19 : ℕ) : ℝ) * 1 ≤ 38.37 / 2))
    rw [Real.exp_natCast_mul]
    gcongr
    linarith [Real.exp_one_gt_d9]
  rw [Real.exp_neg, inv_mul_eq_div, div_lt_iff₀ (Real.exp_pos _)]
  norm_num [sum_range_succ, Nat.factorial] at h1 ⊢
  linarith

end Holland1981
