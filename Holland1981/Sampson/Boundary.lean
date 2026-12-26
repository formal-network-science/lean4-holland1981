module

public import Holland1981.IterativeScaling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The `p₁` distribution with one attractiveness parameter equal to `-∞`

If the in-degree of the node `z` is zero, the estimate of `β_z` is `-∞`. The dyads with `z` then
have two values only, and the likelihood is that of a family with the other parameters. This module
describes that family: its arrays of probabilities, its likelihood, which is the least upper bound
of the likelihoods of the `p₁` distributions with the same other parameters, and the difference of
its log-likelihood between two members, in terms of the relative entropies of the dyads. -/

@[expose] public section

namespace Holland1981.Boundary

open Finset Filter Topology

variable {g : ℕ} (z : Fin g) (π : Params g)

/-- `log (a_ij / n_ij) = θ + α_i + β_j`, and 0 for `j = z`. -/
noncomputable def logOdds (i j : Fin g) : ℝ := if j = z then 0 else π.θ + π.α i + π.β j

/-- `a_ij / n_ij`, which is zero for `j = z`. -/
noncomputable def odds (i j : Fin g) : ℝ := if j = z then 0 else Real.exp (π.θ + π.α i + π.β j)

/-- `k_ij`, Eq. (25), with `β_z = -∞`. -/
noncomputable def limitKappa (i j : Fin g) : ℝ :=
  1 + odds z π i j + odds z π j i + Real.exp π.ρ * (odds z π i j * odds z π j i)

/-- The probabilities of the dyads, Eqs. (22)–(24), with `β_z = -∞`. -/
noncomputable def limitTables : Tables g where
  m i j := if i = j then 0 else Real.exp π.ρ * (odds z π i j * odds z π j i) / limitKappa z π i j
  a i j := if i = j then 0 else odds z π i j / limitKappa z π i j
  n i j := if i = j then 0 else 1 / limitKappa z π i j

theorem odds_nonneg (i j : Fin g) : 0 ≤ odds z π i j := by
  unfold odds
  split_ifs <;> positivity

theorem odds_eq_exp {i j : Fin g} (hj : j ≠ z) : odds z π i j = Real.exp (logOdds z π i j) := by
  simp [odds, logOdds, hj]

theorem limitKappa_pos (i j : Fin g) : 0 < limitKappa z π i j := by
  have h1 := odds_nonneg z π i j
  have h2 := odds_nonneg z π j i
  unfold limitKappa
  positivity

theorem limitKappa_comm (i j : Fin g) : limitKappa z π i j = limitKappa z π j i := by
  unfold limitKappa
  ring

theorem isDyadLaw_limitTables : IsDyadLaw (limitTables z π) where
  m_comm i j := by
    simp only [limitTables, limitKappa_comm z π i j, eq_comm (a := i), mul_comm (odds z π i j)]
  n_comm i j := by simp only [limitTables, limitKappa_comm z π i j, eq_comm (a := i)]
  diag i := by simp [limitTables]
  nonneg i j := by
    have := limitKappa_pos z π i j
    have h1 := odds_nonneg z π i j
    have h2 := odds_nonneg z π j i
    simp only [limitTables]
    split_ifs
    · simp
    · exact ⟨by positivity, by positivity, by positivity⟩
  sum_eq_one i j hij := by
    have h := limitKappa_pos z π i j
    simp only [limitTables, ite_eq_right hij, ite_eq_right hij.symm, limitKappa_comm z π j i,
      ← add_div]
    rw [div_eq_one_iff_eq h.ne', limitKappa]
    ring

/-! ### The limit `β_z → -∞` -/

/-- The arrays of the `p₁` distributions tend to those of the limit as `β_z → -∞`. -/
theorem tendsto_tables :
    TendsToTables (fun s : ℝ ↦ tables { π with β := Function.update π.β z s }) atBot
      (limitTables z π) := by
  have ho (i j : Fin g) : Tendsto (fun s : ℝ ↦ Real.exp (π.θ + π.α i + Function.update π.β z s j))
      atBot (𝓝 (odds z π i j)) := by
    rcases eq_or_ne j z with rfl | hj
    · simp only [Function.update_self, odds, ite_true]
      exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ tendsto_id)
    · simp only [Function.update_of_ne hj, odds, ite_eq_right hj]
      exact tendsto_const_nhds
  have e (s : ℝ) (i j : Fin g) : Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j +
      Function.update π.β z s i + Function.update π.β z s j) = Real.exp π.ρ *
        (Real.exp (π.θ + π.α i + Function.update π.β z s j) *
          Real.exp (π.θ + π.α j + Function.update π.β z s i)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hm (i j : Fin g) := ((ho i j).mul (ho j i)).const_mul (Real.exp π.ρ)
  have hk (i j : Fin g) : Tendsto (fun s : ℝ ↦ kappa { π with β := Function.update π.β z s } i j)
      atBot (𝓝 (limitKappa z π i j)) := by
    simp only [kappa, e]
    exact ((tendsto_const_nhds.add (ho i j)).add (ho j i)).add (hm i j)
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · simp [tables, limitTables]
  · have hne := (limitKappa_pos z π i j).ne'
    simp only [tables, limitTables, ite_eq_right hij, e]
    exact ⟨(hm i j).div (hk i j) hne, (ho i j).div (hk i j) hne,
      tendsto_const_nhds.div (hk i j) hne⟩

/-- The probability of an adjacency matrix is a continuous function of the arrays. -/
theorem tendsto_dyadProb {κ : Type*} {T : κ → Tables g} {l : Filter κ} {t : Tables g}
    (h : TendsToTables T l t) (x : AdjMatrix g) :
    Tendsto (fun k ↦ dyadProb (T k) x) l (𝓝 (dyadProb t x)) := by
  unfold dyadProb
  refine ((tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ (h i j).1.pow _).mul
    (tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ (h i j).2.1.pow _)).mul
    (tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ (h i j).2.2.pow _)

/-! ### The likelihood -/

section Likelihood

variable {z} {x : AdjMatrix g}

private lemma entry_eq_false (hx : inDegree x z = 0) (i : Fin g) : x.1 i z = false := by
  have h := (sum_eq_zero_iff.1 hx) i (mem_univ i)
  cases h' : x.1 i z
  · rfl
  · simp [entry, h'] at h

/-- The logarithm of the probability of the observed value of a dyad, as an exponential. -/
private lemma cell_eq_exp (hx : inDegree x z = 0) {i j : Fin g} (hij : i ≠ j) :
    (limitTables z π).cell i j (x.1 i j) (x.1 j i) =
      Real.exp (π.ρ * (entry x i j * entry x j i) + logOdds z π i j * entry x i j +
        logOdds z π j i * entry x j i - Real.log (limitKappa z π i j)) := by
  have hk := limitKappa_pos z π i j
  rw [Real.exp_sub, Real.exp_log hk]
  have h1 : x.1 i j = true → j ≠ z := by
    rintro h rfl
    simp [entry_eq_false hx] at h
  have h2 : x.1 j i = true → i ≠ z := by
    rintro h rfl
    simp [entry_eq_false hx] at h
  cases h : x.1 i j <;> cases h' : x.1 j i <;>
    simp only [entry, Tables.cell, limitTables, ite_eq_right hij, ite_eq_right hij.symm, h, h',
      Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, add_zero,
      zero_add, Real.exp_zero, limitKappa_comm z π j i, Real.exp_add]
  · rw [odds_eq_exp z π (h2 h')]
  · rw [odds_eq_exp z π (h1 h)]
  · rw [odds_eq_exp z π (h1 h), odds_eq_exp z π (h2 h'), mul_assoc]

theorem dyadProb_limitTables_pos (hx : inDegree x z = 0) : 0 < dyadProb (limitTables z π) x := by
  rw [dyadProb_eq_prod]
  refine prod_pos fun i _ ↦ prod_pos fun j hj ↦ ?_
  rw [cell_eq_exp π hx (by simpa using (mem_filter_univ _ |>.1 hj).ne)]
  exact Real.exp_pos _

/-- The log-likelihood as a sum over the dyads. -/
theorem log_dyadProb_limitTables (hx : inDegree x z = 0) :
    Real.log (dyadProb (limitTables z π) x) = ∑ i, ∑ j with i < j,
      (π.ρ * (entry x i j * entry x j i) + logOdds z π i j * entry x i j +
        logOdds z π j i * entry x j i - Real.log (limitKappa z π i j)) := by
  rw [dyadProb_eq_prod, prod_lt_congr fun i j hij ↦ cell_eq_exp π hx hij.ne]
  simp only [← Real.exp_sum, Real.log_exp]

/-- The log-likelihood in terms of the statistics. -/
private lemma log_dyadProb_eq (hx : inDegree x z = 0) :
    Real.log (dyadProb (limitTables z π) x) =
      π.ρ * mutuals x + (π.θ * edges x + ∑ i, π.α i * outDegree x i + ∑ j, π.β j * inDegree x j) -
        (∑ i, ∑ j with j ≠ i, Real.log (limitKappa z π i j)) / 2 := by
  have h1 : ∑ i, ∑ j with j ≠ i, logOdds z π i j * (entry x i j : ℝ) =
      π.θ * edges x + ∑ i, π.α i * outDegree x i + ∑ j, π.β j * inDegree x j := by
    have h2 (i j : Fin g) :
        logOdds z π i j * (entry x i j : ℝ) = (π.θ + π.α i + π.β j) * entry x i j := by
      unfold logOdds
      split_ifs with hj
      · subst hj
        simp [entry, entry_eq_false hx]
      · rfl
    simp only [h2]
    rw [← sum_mul_entry_eq]
    simp only [edges, outDegree, inDegree, add_mul, sum_add_distrib, mul_sum, Nat.cast_sum]
    rw [sum_comm (f := fun j i ↦ π.β j * (entry x i j : ℝ))]
  have h3 : ∑ i, ∑ j with j ≠ i, Real.log (limitKappa z π i j) =
      2 * ∑ i, ∑ j with i < j, Real.log (limitKappa z π i j) := by
    rw [sum_ne_eq_sum_lt]
    simp only [mul_sum]
    exact sum_lt_congr fun i j _ ↦ by rw [limitKappa_comm z π j i, two_mul]
  rw [log_dyadProb_limitTables π hx, ← h1, h3, mul_div_cancel_left₀ _ two_ne_zero,
    sum_ne_eq_sum_lt]
  simp only [mutuals, Nat.cast_sum, Nat.cast_mul, mul_sum, sum_sub_distrib, sum_add_distrib]
  ring

/-- The likelihood does not change when the parameters of nodes with the same degrees are
exchanged. -/
theorem dyadProb_limitTables_comp (hx : inDegree x z = 0) {σ : Equiv.Perm (Fin g)} (hσ : σ z = z)
    (hout : ∀ i, outDegree x (σ i) = outDegree x i) (hin : ∀ j, inDegree x (σ j) = inDegree x j) :
    dyadProb (limitTables z ⟨π.ρ, π.θ, π.α ∘ σ, π.β ∘ σ⟩) x = dyadProb (limitTables z π) x := by
  refine Real.log_injOn_pos (dyadProb_limitTables_pos _ hx) (dyadProb_limitTables_pos _ hx) ?_
  rw [log_dyadProb_eq _ hx, log_dyadProb_eq _ hx]
  have h1 : ∑ i, (π.α ∘ σ) i * (outDegree x i : ℝ) = ∑ i, π.α i * (outDegree x i : ℝ) := by
    rw [← Equiv.sum_comp σ fun i ↦ π.α i * (outDegree x i : ℝ)]
    simp only [Function.comp, hout]
  have h2 : ∑ j, (π.β ∘ σ) j * (inDegree x j : ℝ) = ∑ j, π.β j * (inDegree x j : ℝ) := by
    rw [← Equiv.sum_comp σ fun j ↦ π.β j * (inDegree x j : ℝ)]
    simp only [Function.comp, hin]
  have hz (j : Fin g) : σ j = z ↔ j = z := by
    rw [← σ.injective.eq_iff (a := j), hσ]
  have h3 (i j : Fin g) : limitKappa z ⟨π.ρ, π.θ, π.α ∘ σ, π.β ∘ σ⟩ i j =
      limitKappa z π (σ i) (σ j) := by
    simp only [limitKappa, odds, hz, Function.comp]
  have h4 : ∑ i, ∑ j with j ≠ i, Real.log (limitKappa z π (σ i) (σ j)) =
      ∑ i, ∑ j with j ≠ i, Real.log (limitKappa z π i j) := by
    rw [← Equiv.sum_comp σ (fun i ↦ ∑ j with j ≠ i, Real.log (limitKappa z π i j))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_filter, sum_filter,
      ← Equiv.sum_comp σ (fun j ↦ if j ≠ σ i then Real.log (limitKappa z π (σ i) j) else 0)]
    simp only [ne_eq, σ.injective.eq_iff]
  simp only [h1, h2, h3, h4]

/-- The likelihood of a `p₁` distribution is at most its value for `β_z = -∞`, when the in-degree of
`z` is zero. -/
theorem p1_le_dyadProb_limitTables (hx : inDegree x z = 0) :
    p1 π x ≤ dyadProb (limitTables z π) x := by
  have ho (i j : Fin g) : odds z π i j ≤ Real.exp (π.θ + π.α i + π.β j) := by
    unfold odds
    split_ifs
    · positivity
    · exact le_rfl
  rw [p1_eq_dyadProb, dyadProb_eq_prod, dyadProb_eq_prod]
  have hcell (i j : Fin g) (hij : i < j) : 0 ≤ (tables π).cell i j (x.1 i j) (x.1 j i) ∧
      (tables π).cell i j (x.1 i j) (x.1 j i) ≤
        (limitTables z π).cell i j (x.1 i j) (x.1 j i) := by
    have hk := limitKappa_pos z π i j
    have h1 : x.1 i j = true → j ≠ z := by
      rintro h rfl
      simp [entry_eq_false hx] at h
    have h2 : x.1 j i = true → i ≠ z := by
      rintro h rfl
      simp [entry_eq_false hx] at h
    have e : Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j) = Real.exp π.ρ *
        (Real.exp (π.θ + π.α i + π.β j) * Real.exp (π.θ + π.α j + π.β i)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    have hle : limitKappa z π i j ≤ kappa π i j := by
      have h3 := odds_nonneg z π i j
      have h4 := odds_nonneg z π j i
      rw [limitKappa, kappa, e]
      gcongr <;> exact ho _ _
    have hpos := tables_pos π hij.ne
    have hpos' := tables_pos π hij.ne'
    constructor
    · cases x.1 i j <;> cases x.1 j i <;> simp only [Tables.cell]
      exacts [hpos.2.2.le, hpos'.2.1.le, hpos.2.1.le, hpos.1.le]
    · cases h : x.1 i j <;> cases h' : x.1 j i <;>
        simp only [Tables.cell, tables, limitTables, ite_eq_right hij.ne, ite_eq_right hij.ne',
          limitKappa_comm z π j i, kappa_comm π j i, e]
      · gcongr
      · rw [odds, ite_eq_right (h2 h')]
        gcongr
      · rw [odds, ite_eq_right (h1 h)]
        gcongr
      · rw [odds, odds, ite_eq_right (h1 h), ite_eq_right (h2 h')]
        gcongr
  exact prod_le_prod₀ (fun i _ ↦ prod_nonneg fun j hj ↦ (hcell i j ((mem_filter_univ _).1 hj)).1)
    fun i _ ↦ prod_le_prod₀ (fun j hj ↦ (hcell i j ((mem_filter_univ _).1 hj)).1)
      fun j hj ↦ (hcell i j ((mem_filter_univ _).1 hj)).2

/-- The arrays of Eqs. (22)–(24) are those of a member of `H₃`. -/
theorem exists_mem_H₃_tables_eq (hg : 0 < g) (π : Params g) :
    ∃ π' ∈ H₃ g, π'.ρ = π.ρ ∧ tables π' = tables π := by
  have hg' : (g : ℝ) ≠ 0 := by positivity
  refine ⟨⟨π.ρ, π.θ + (∑ i, π.α i) / g + (∑ j, π.β j) / g, fun i ↦ π.α i - (∑ i, π.α i) / g,
    fun j ↦ π.β j - (∑ j, π.β j) / g⟩, ⟨?_, ?_⟩, rfl, ?_⟩
  · simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · have e (c a b s t : ℝ) : c + s + t + (a - s) + (b - t) = c + a + b := by ring
    have e' (r c a b a' b' s t : ℝ) :
        r + 2 * (c + s + t) + (a - s) + (a' - s) + (b - t) + (b' - t) =
          r + 2 * c + a + a' + b + b' := by ring
    simp only [tables, kappa, e, e']

/-- The least upper bound of the likelihoods of the `p₁` distributions with `ρ` in `C` is attained
at the arrays with `β_z = -∞` that maximize the likelihood among such arrays. -/
theorem isFit_limitTables (hg : 0 < g) (hx : inDegree x z = 0) {H : Set (Params g)} {C : Set ℝ}
    (hH : ∀ π, π ∈ H ↔ π ∈ H₃ g ∧ π.ρ ∈ C) {π : Params g} (hρ : π.ρ ∈ C)
    (hmax : ∀ π' : Params g, π'.ρ ∈ C →
      dyadProb (limitTables z π') x ≤ dyadProb (limitTables z π) x) :
    IsFit H x (limitTables z π) := by
  choose f hf₁ hf₂ hf₃ using exists_mem_H₃_tables_eq hg
  let F (s : ℝ) : Params g := f { π with β := Function.update π.β z s }
  have hF (s : ℝ) : F s ∈ H := (hH _).2 ⟨hf₁ _, by simpa only [F, hf₂] using hρ⟩
  have hlim : TendsToTables (fun s ↦ tables (F s)) atBot (limitTables z π) := by
    simpa only [F, hf₃] using tendsto_tables z π
  refine ⟨isDyadLaw_limitTables z π, ⟨fun k ↦ F (-k), fun k ↦ hF _, fun i j ↦ ?_⟩, ?_, ?_⟩
  · have h : Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    exact ⟨(hlim i j).1.comp h, (hlim i j).2.1.comp h, (hlim i j).2.2.comp h⟩
  · rintro _ ⟨π', hπ', rfl⟩
    exact (p1_le_dyadProb_limitTables π' hx).trans (hmax π' ((hH π').1 hπ').2)
  · intro b hb
    refine le_of_tendsto (tendsto_dyadProb hlim x) (.of_forall fun s ↦ ?_)
    rw [← p1_eq_dyadProb]
    exact hb ⟨F s, hF s, rfl⟩

/-- If the arrays with `β_z = -∞` give the least upper bound of the likelihood, they maximize the
likelihood among such arrays. -/
theorem dyadProb_limitTables_le (hg : 0 < g) {H : Set (Params g)} {C : Set ℝ}
    (hH : ∀ π, π ∈ H ↔ π ∈ H₃ g ∧ π.ρ ∈ C) {t : Tables g} (h : IsFit H x t) {π : Params g}
    (hρ : π.ρ ∈ C) : dyadProb (limitTables z π) x ≤ dyadProb t x := by
  refine le_of_tendsto (tendsto_dyadProb (tendsto_tables z π) x) (.of_forall fun s ↦ ?_)
  obtain ⟨π', h₁, h₂, h₃⟩ :=
    exists_mem_H₃_tables_eq hg { π with β := Function.update π.β z s }
  rw [← h₃, ← p1_eq_dyadProb]
  exact h.isLUB.1 ⟨π', (hH π').2 ⟨h₁, h₂ ▸ hρ⟩, rfl⟩

/-- Limits of arrays are unique. -/
theorem tendsToTables_unique {κ : Type*} {T : κ → Tables g} {l : Filter κ} [l.NeBot]
    {t t' : Tables g} (h : TendsToTables T l t) (h' : TendsToTables T l t') : t = t' := by
  ext i j
  · exact tendsto_nhds_unique (h i j).1 (h' i j).1
  · exact tendsto_nhds_unique (h i j).2.1 (h' i j).2.1
  · exact tendsto_nhds_unique (h i j).2.2 (h' i j).2.2

end Likelihood

/-! ### The relative entropies of the dyads -/

/-- The bound `e^l - 1 - l ≥ c |l| - c²`. -/
private lemma mul_abs_sub_sq_le {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) (l : ℝ) :
    c * |l| - c ^ 2 ≤ Real.exp l - 1 - l := by
  have key (b : ℝ) (hb : 0 < 1 + b) : (1 + b) * (1 + l - b) ≤ Real.exp l := by
    have h2 := Real.log_le_sub_one_of_pos hb
    have h3 := Real.add_one_le_exp (l - Real.log (1 + b))
    rw [Real.exp_sub, Real.exp_log hb, le_div_iff₀ hb] at h3
    refine le_trans ?_ h3
    rw [mul_comm]
    gcongr
    linarith
  rcases abs_cases l with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    linarith [key c (by linarith)]
  · rw [h]
    linarith [key (-c) (by linarith)]

/-- The relative entropy of the values of a dyad, with the probabilities `m`, `a`, `a'` and `n`,
with respect to the values with the probabilities multiplied by `e^(r + d + d')`, `e^d`, `e^d'` and
1 and normalized: it is at least `c` times the mean of the absolute value of the change of the
logarithm of the probability, less `c²`. -/
private lemma relEntropy_ge {m a a' n : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hn : 0 < n)
    (h1 : m + a + a' + n = 1) {c : ℝ} (h0 : 0 ≤ c) (hc : c < 1) (r d d' : ℝ) {Z : ℝ}
    (hZ : m * Real.exp (r + d + d') + a * Real.exp d + a' * Real.exp d' + n = Real.exp Z) :
    c * (m * |r + d + d' - Z| + a * |d - Z| + a' * |d' - Z| + n * |Z|) - c ^ 2 ≤
      Z - (m * r + (m + a) * d + (m + a') * d') := by
  have k1 := mul_le_mul_of_nonneg_left (mul_abs_sub_sq_le h0 hc (r + d + d' - Z)) hm
  have k2 := mul_le_mul_of_nonneg_left (mul_abs_sub_sq_le h0 hc (d - Z)) ha
  have k3 := mul_le_mul_of_nonneg_left (mul_abs_sub_sq_le h0 hc (d' - Z)) ha'
  have k4 := mul_le_mul_of_nonneg_left (mul_abs_sub_sq_le h0 hc (0 - Z)) hn.le
  have hz := Real.exp_pos Z
  have h2 : m * Real.exp (r + d + d' - Z) + a * Real.exp (d - Z) + a' * Real.exp (d' - Z) +
      n * Real.exp (0 - Z) = 1 := by
    simp only [Real.exp_sub, Real.exp_zero]
    field_simp
    exact hZ
  rw [zero_sub, abs_neg] at k4
  rw [zero_sub] at h2
  linear_combination k1 + k2 + k3 + k4 + h2 + (c ^ 2 + Z - 1) * h1

/-- The relative entropy of the dyad `(i, j)` at the parameters `π₀` with respect to `π`. -/
noncomputable def relEntropy (z : Fin g) (π π₀ : Params g) (i j : Fin g) : ℝ :=
  Real.log (limitKappa z π i j / limitKappa z π₀ i j) -
    ((limitTables z π₀).m i j * (π.ρ - π₀.ρ) +
      ((limitTables z π₀).m i j + (limitTables z π₀).a i j) *
        (logOdds z π i j - logOdds z π₀ i j) +
      ((limitTables z π₀).m i j + (limitTables z π₀).a j i) *
        (logOdds z π j i - logOdds z π₀ j i))

/-- The bound of `relEntropy_ge` for the dyad `(i, j)`. -/
private lemma relEntropy_ge' (z : Fin g) (π π₀ : Params g) {i j : Fin g} (hij : i ≠ j) {c : ℝ}
    (h0 : 0 ≤ c) (hc : c < 1) : ∃ Z,
    c * ((limitTables z π₀).m i j * |(π.ρ - π₀.ρ) + (logOdds z π i j - logOdds z π₀ i j) +
        (logOdds z π j i - logOdds z π₀ j i) - Z| +
      (limitTables z π₀).a i j * |(logOdds z π i j - logOdds z π₀ i j) - Z| +
      (limitTables z π₀).a j i * |(logOdds z π j i - logOdds z π₀ j i) - Z| +
      (limitTables z π₀).n i j * |Z|) - c ^ 2 ≤ relEntropy z π π₀ i j := by
  have hk := limitKappa_pos z π i j
  have hk₀ := limitKappa_pos z π₀ i j
  have h := isDyadLaw_limitTables z π₀
  have ho (i j : Fin g) :
      odds z π₀ i j * Real.exp (logOdds z π i j - logOdds z π₀ i j) = odds z π i j := by
    unfold odds logOdds
    split_ifs
    · simp
    · rw [← Real.exp_add]
      ring_nf
  refine ⟨_, relEntropy_ge (h.nonneg i j).1 (h.nonneg i j).2.1 (h.nonneg j i).2.1 ?_
    (h.sum_eq_one i j hij) h0 hc _ _ _ ?_⟩
  · simp only [limitTables, ite_eq_right hij]
    positivity
  · rw [Real.exp_log (div_pos hk hk₀)]
    simp only [limitTables, ite_eq_right hij, ite_eq_right hij.symm, limitKappa_comm z π₀ j i]
    have e : Real.exp π.ρ = Real.exp π₀.ρ * Real.exp (π.ρ - π₀.ρ) := by
      rw [← Real.exp_add]
      ring_nf
    have e' : limitKappa z π i j = 1 +
        odds z π₀ i j * Real.exp (logOdds z π i j - logOdds z π₀ i j) +
        odds z π₀ j i * Real.exp (logOdds z π j i - logOdds z π₀ j i) +
        Real.exp π₀.ρ * Real.exp (π.ρ - π₀.ρ) *
          (odds z π₀ i j * Real.exp (logOdds z π i j - logOdds z π₀ i j) *
            (odds z π₀ j i * Real.exp (logOdds z π j i - logOdds z π₀ j i))) := by
      rw [ho, ho, ← e, limitKappa]
    rw [Real.exp_add, Real.exp_add, e']
    field_simp
    ring

theorem relEntropy_comm (z : Fin g) (π π₀ : Params g) (i j : Fin g) :
    relEntropy z π π₀ i j = relEntropy z π π₀ j i := by
  rw [relEntropy, relEntropy, limitKappa_comm z π i j, limitKappa_comm z π₀ i j,
    (isDyadLaw_limitTables z π₀).m_comm i j]
  ring

theorem relEntropy_nonneg (z : Fin g) (π π₀ : Params g) {i j : Fin g} (hij : i ≠ j) :
    0 ≤ relEntropy z π π₀ i j := by
  obtain ⟨Z, h⟩ := relEntropy_ge' z π π₀ hij le_rfl one_pos
  simpa using h

/-- If the probabilities of `(1, 0)` and `(0, 0)` are not small, a change of `log (a_ij / n_ij)`
costs relative entropy. -/
theorem mul_abs_logOdds_sub_le (z : Fin g) (π π₀ : Params g) {i j : Fin g} (hij : i ≠ j) {c q : ℝ}
    (h0 : 0 ≤ c) (hc : c < 1) (hq : 0 ≤ q) (ha : q ≤ (limitTables z π₀).a i j)
    (hn : q ≤ (limitTables z π₀).n i j) :
    c * q * |logOdds z π i j - logOdds z π₀ i j| - c ^ 2 ≤ relEntropy z π π₀ i j := by
  obtain ⟨Z, h⟩ := relEntropy_ge' z π π₀ hij h0 hc
  refine le_trans (sub_le_sub_right ?_ _) h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  set d := logOdds z π i j - logOdds z π₀ i j
  have h1 : |d| ≤ |d - Z| + |Z| := by simpa using abs_add_le (d - Z) Z
  have h2 := isDyadLaw_limitTables z π₀
  have h3 := mul_nonneg (h2.nonneg i j).1 (abs_nonneg ((π.ρ - π₀.ρ) + d +
    (logOdds z π j i - logOdds z π₀ j i) - Z))
  have h4 := mul_nonneg (h2.nonneg j i).2.1 (abs_nonneg ((logOdds z π j i - logOdds z π₀ j i) - Z))
  have h5 := mul_le_mul_of_nonneg_right ha (abs_nonneg (d - Z))
  have h6 := mul_le_mul_of_nonneg_right hn (abs_nonneg Z)
  have h7 := mul_le_mul_of_nonneg_left h1 hq
  linarith

/-- If the probabilities of the four values are not small, a change of `ρ` costs relative entropy.
-/
theorem mul_abs_rho_sub_le (z : Fin g) (π π₀ : Params g) {i j : Fin g} (hij : i ≠ j) {c q : ℝ}
    (h0 : 0 ≤ c) (hc : c < 1) (hq : 0 ≤ q) (hm : q ≤ (limitTables z π₀).m i j)
    (ha : q ≤ (limitTables z π₀).a i j) (ha' : q ≤ (limitTables z π₀).a j i)
    (hn : q ≤ (limitTables z π₀).n i j) :
    c * q * |π.ρ - π₀.ρ| - c ^ 2 ≤ relEntropy z π π₀ i j := by
  obtain ⟨Z, h⟩ := relEntropy_ge' z π π₀ hij h0 hc
  refine le_trans (sub_le_sub_right ?_ _) h
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  set d := logOdds z π i j - logOdds z π₀ i j
  set d' := logOdds z π j i - logOdds z π₀ j i
  set r := π.ρ - π₀.ρ
  have h1 : |r| ≤ |r + d + d' - Z| + |d - Z| + |d' - Z| + |Z| := by
    have h2 := abs_add_le (r + d + d' - Z - (d - Z)) (Z - (d' - Z) - Z)
    have h3 := abs_sub (r + d + d' - Z) (d - Z)
    have h4 : |Z - (d' - Z) - Z| = |d' - Z| := by
      rw [← abs_neg]
      ring_nf
    have h5 : r + d + d' - Z - (d - Z) + (Z - (d' - Z) - Z) = r + Z := by ring
    have h6 := abs_sub (r + Z) Z
    rw [add_sub_cancel_right] at h6
    rw [h4, h5] at h2
    linarith
  have h3 := mul_le_mul_of_nonneg_right hm (abs_nonneg (r + d + d' - Z))
  have h4 := mul_le_mul_of_nonneg_right ha (abs_nonneg (d - Z))
  have h5 := mul_le_mul_of_nonneg_right ha' (abs_nonneg (d' - Z))
  have h6 := mul_le_mul_of_nonneg_right hn (abs_nonneg Z)
  have h7 := mul_le_mul_of_nonneg_left h1 hq
  linarith

/-- The log-likelihood at `π` less that at `π₀`: a term linear in the differences between the
statistics and their expected values at `π₀`, less the sum of the relative entropies of the dyads.
-/
theorem log_dyadProb_sub {z : Fin g} {x : AdjMatrix g} (hx : inDegree x z = 0) (π π₀ : Params g) :
    Real.log (dyadProb (limitTables z π) x) - Real.log (dyadProb (limitTables z π₀) x) =
      (π.ρ - π₀.ρ) * (mutuals x - ∑ i, ∑ j with i < j, (limitTables z π₀).m i j) +
        ∑ i, ∑ j, (logOdds z π i j - logOdds z π₀ i j) *
          (entry x i j - ((limitTables z π₀).m i j + (limitTables z π₀).a i j)) -
        ∑ i, ∑ j with i < j, relEntropy z π π₀ i j := by
  have h1 : ∑ i, ∑ j, (logOdds z π i j - logOdds z π₀ i j) *
      (entry x i j - ((limitTables z π₀).m i j + (limitTables z π₀).a i j)) =
      ∑ i, ∑ j with j ≠ i, (logOdds z π i j - logOdds z π₀ i j) *
        (entry x i j - ((limitTables z π₀).m i j + (limitTables z π₀).a i j)) := by
    refine sum_congr rfl fun i _ ↦ (sum_filter_of_ne ?_).symm
    rintro j - hj rfl
    simp [entry, x.2, limitTables] at hj
  rw [log_dyadProb_limitTables π hx, log_dyadProb_limitTables π₀ hx, h1, sum_ne_eq_sum_lt]
  simp only [mutuals, Nat.cast_sum, Nat.cast_mul, mul_sub, mul_sum, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_lt_congr fun i j hij ↦ ?_
  rw [relEntropy, Real.log_div (limitKappa_pos z π i j).ne' (limitKappa_pos z π₀ i j).ne',
    (isDyadLaw_limitTables z π₀).m_comm j i]
  ring

end Holland1981.Boundary
