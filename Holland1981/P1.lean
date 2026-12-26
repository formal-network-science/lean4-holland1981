module

public import Holland1981.DyadModel

/-! # Section 2.1: the `p₁` distribution

The derivation of the `p₁` distribution from the distributions with independent dyads by the
restrictions of Eqs. (19) and (20), the formula for its normalizing constant, and its parameters. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Ω → AdjMatrix g} {P : Measure Ω}
  {t : Tables g}

/-- The restrictions of Eqs. (19) and (20) (`holland1981:eq:19`), p. 37: `ρ_ij = ρ` for `i < j`,
and `θ_ij = θ + α_i + β_j` for `i ≠ j`. -/
structure Tables.IsRestricted (t : Tables g) (π : Params g) : Prop where
  rho : ∀ i j, i < j → rhoOf t i j = π.ρ
  theta : ∀ i j, i ≠ j → thetaOf t i j = π.θ + π.α i + π.β j

/-- **Eq. (21)** (`holland1981:eq:21`), p. 37: under the restrictions of Eqs. (19) and (20) the
distribution of Eq. (14) is `p₁`, with the normalizing constant `∏_{i < j} n_ij`. -/
theorem equation21 (ht : IsDyadLaw t) (hpos : t.IsPositive) {π : Params g}
    (h : t.IsRestricted π) (x : AdjMatrix g) :
    dyadProb t x = weight π x * ∏ i, ∏ j with i < j, t.n i j ∧ dyadProb t x = p1 π x := by
  have h1 : ∀ x, dyadProb t x = weight π x * ∏ i, ∏ j with i < j, t.n i j := fun x ↦ by
    rw [equation14 ht hpos, ← Real.exp_log (show 0 < weight π x from Real.exp_pos _), log_weight,
      Fintype.sum_lt_congr fun i j hij ↦ by rw [h.rho i j hij],
      Fintype.sum_ne_congr fun i j hij ↦ by rw [h.theta i j hij]]
  have h2 : (∑ x, weight π x) * ∏ i, ∏ j with i < j, t.n i j = 1 := by
    rw [sum_mul, ← sum_dyadProb fun i j hij ↦ ht.sum_eq_one i j hij.ne]
    exact sum_congr rfl fun x _ ↦ (h1 x).symm
  exact ⟨h1 x, by rw [h1, p1, normalizer, eq_inv_of_mul_eq_one_right h2]⟩

/-- **p. 37, on Eq. (20)** (`holland1981:odds-factors`): the odds of Eq. (18) are the product of a
factor for node `i` and another factor for node `j`. -/
theorem exp_thetaOf_eq_mul {π : Params g} (h : t.IsRestricted π) :
    ∃ u v : Fin g → ℝ, (∀ i, 0 < u i ∧ 0 < v i) ∧
      ∀ i j, i ≠ j → Real.exp (thetaOf t i j) = u i * v j := by
  refine ⟨fun i ↦ Real.exp (π.θ + π.α i), fun j ↦ Real.exp (π.β j),
    fun i ↦ ⟨Real.exp_pos _, Real.exp_pos _⟩, fun i j hij ↦ ?_⟩
  rw [h.theta i j hij, Real.exp_add]

/-- The arrays of Eqs. (22)–(24) satisfy the restrictions of Eqs. (19) and (20). -/
theorem isRestricted_tables (π : Params g) : (tables π).IsRestricted π where
  rho i j hij := by rw [rhoOf, tables_odds_ratio π hij.ne, Real.log_exp]
  theta i j hij := by rw [thetaOf, tables_odds π hij, Real.log_exp]

/-- The arrays of Eqs. (22)–(24) are positive. -/
theorem isPositive_tables (π : Params g) : (tables π).IsPositive := fun _ _ hij ↦ tables_pos π hij

/-- **Eqs. (22)–(25)** (`holland1981:eq:22:solve`), p. 37: the restrictions of Eqs. (19) and (20)
solved for `m_ij`, `a_ij` and `n_ij`. -/
theorem equation22 (ht : IsDyadLaw t) (hpos : t.IsPositive) (π : Params g) :
    t.IsRestricted π ↔ t = tables π := by
  refine ⟨fun h ↦ ht.eq_of_natural hpos (isDyadLaw_tables π) (isPositive_tables π)
    fun i j hij ↦ ⟨?_, ?_⟩, fun h ↦ h ▸ isRestricted_tables π⟩
  · have hcomm : ∀ {t : Tables g}, IsDyadLaw t → ∀ i j, rhoOf t i j = rhoOf t j i := by
      intro t ht i j
      rw [rhoOf, rhoOf, ht.m_comm, ht.n_comm, mul_comm (t.a i j)]
    rcases hij.lt_or_gt with h' | h'
    · rw [h.rho i j h', (isRestricted_tables π).rho i j h']
    · rw [hcomm ht, hcomm (isDyadLaw_tables π), h.rho j i h', (isRestricted_tables π).rho j i h']
  · rw [h.theta i j hij, (isRestricted_tables π).theta i j hij]

/-- **p. 37, after Eq. (25)** (`holland1981:normalizer`): the formula for the normalizing constant
`K` of Eq. (8). -/
theorem normalizer_eq (π : Params g) :
    normalizer π = ∏ i, ∏ j with i < j, (tables π).n i j ∧
      normalizer π = ∏ i, ∏ j with i < j, (kappa π i j)⁻¹ := by
  have h : normalizer π = ∏ i, ∏ j with i < j, (tables π).n i j := by
    obtain ⟨h1, h2⟩ := equation21 (isDyadLaw_tables π) (isPositive_tables π)
      (isRestricted_tables π) ⟨fun _ _ ↦ false, fun _ ↦ rfl⟩
    exact (mul_left_cancel₀ (Real.exp_pos _).ne' (h1.symm.trans h2)).symm
  refine ⟨h, h.trans (Fintype.prod_lt_congr fun i j hij ↦ ?_)⟩
  simp only [tables, ite_eq_right hij.ne, one_div]

/-- **p. 36** (`holland1981:p1-dyads`): a random adjacency matrix has the distribution `p₁` if and
only if its dyads are independent with the probabilities of Eqs. (22)–(24). -/
theorem p1_iff_hasDyads [IsProbabilityMeasure P] (hX : Measurable X) (π : Params g) :
    (∀ x, P.real {ω | X ω = x} = p1 π x) ↔ HasDyads X P (tables π) := by
  have h : ∀ x, p1 π x = dyadProb (tables π) x := fun x ↦
    (equation21 (isDyadLaw_tables π) (isPositive_tables π) (isRestricted_tables π) x).2.symm
  simp only [h]
  exact (hasDyads_iff hX (isDyadLaw_tables π)).symm

/-- The distribution of Eq. (13) determines the probabilities of the dyads. -/
theorem IsDyadLaw.eq_of_dyadProb {t' : Tables g} (ht : IsDyadLaw t) (ht' : IsDyadLaw t')
    (h : dyadProb t = dyadProb t') : t = t' := by
  have key : ∀ i j, i < j → ∀ φ : Bool → Bool → ℝ,
      t.m i j * φ true true + t.a i j * φ true false + t.a j i * φ false true +
          t.n i j * φ false false =
        t'.m i j * φ true true + t'.a i j * φ true false + t'.a j i * φ false true +
          t'.n i j * φ false false := by
    intro i j hij φ
    rw [← sum_dyadProb_mul (fun i j hij ↦ ht.sum_eq_one i j hij.ne) hij, h,
      sum_dyadProb_mul (fun i j hij ↦ ht'.sum_eq_one i j hij.ne) hij]
  have hlt : ∀ i j, i < j →
      t.m i j = t'.m i j ∧ t.a i j = t'.a i j ∧ t.a j i = t'.a j i ∧ t.n i j = t'.n i j := by
    intro i j hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using key i j hij fun k l ↦ if k = true ∧ l = true then 1 else 0
    · simpa using key i j hij fun k l ↦ if k = true ∧ l = false then 1 else 0
    · simpa using key i j hij fun k l ↦ if k = false ∧ l = true then 1 else 0
    · simpa using key i j hij fun k l ↦ if k = false ∧ l = false then 1 else 0
  have hall : ∀ i j, t.m i j = t'.m i j ∧ t.a i j = t'.a i j ∧ t.n i j = t'.n i j := by
    intro i j
    rcases lt_trichotomy i j with h' | rfl | h'
    · exact ⟨(hlt i j h').1, (hlt i j h').2.1, (hlt i j h').2.2.2⟩
    · obtain ⟨h1, h2, h3⟩ := ht.diag i
      obtain ⟨h1', h2', h3'⟩ := ht'.diag i
      simp only [h1, h2, h3, h1', h2', h3', and_self]
    · rw [ht.m_comm, ht'.m_comm, ht.n_comm, ht'.n_comm]
      exact ⟨(hlt j i h').1, (hlt j i h').2.2.1, (hlt j i h').2.2.2⟩
  ext i j
  exacts [(hall i j).1, (hall i j).2.1, (hall i j).2.2]

/-- Two sets of parameters give the same probabilities of the dyads when they give the same natural
parameters. -/
theorem tables_congr {π π' : Params g} (hρ : π.ρ = π'.ρ)
    (h : ∀ i j, i ≠ j → π.θ + π.α i + π.β j = π'.θ + π'.α i + π'.β j) : tables π = tables π' :=
  (equation22 (isDyadLaw_tables π) (isPositive_tables π) π').1
    { rho := fun i j hij ↦ ((isRestricted_tables π).rho i j hij).trans hρ
      theta := fun i j hij ↦ ((isRestricted_tables π).theta i j hij).trans (h i j hij) }

/-- **p. 37, on Eq. (14)** (`holland1981:more-general`): the distributions of Eq. (14) are a more
general family than those of Eq. (8). With at least three nodes, some distributions with independent
dyads are not `p₁` distributions; `p1_iff_hasDyads` is the inclusion. -/
theorem exists_not_p1 (hg : 3 ≤ g) :
    ∃ t : Tables g, IsDyadLaw t ∧ t.IsPositive ∧ ∀ π, dyadProb t ≠ p1 π := by
  obtain ⟨t, ⟨ht, hpos, h⟩, -⟩ := natural_parameters (g := g)
    (fun i j ↦ if i.1 + j.1 = 1 then 1 else 0) (fun _ _ ↦ 0) fun i j ↦ by rw [add_comm]
  refine ⟨t, ht, hpos, fun π hπ ↦ ?_⟩
  have h1 : t = tables π :=
    ht.eq_of_dyadProb (isDyadLaw_tables π) (hπ.trans (funext fun x ↦ p1_eq_dyadProb π x))
  have h2 := (equation22 ht hpos π).2 h1
  let i₀ : Fin g := ⟨0, by omega⟩
  let i₁ : Fin g := ⟨1, by omega⟩
  let i₂ : Fin g := ⟨2, by omega⟩
  have h01 : i₀ < i₁ := Nat.zero_lt_one
  have h02 : i₀ < i₂ := Nat.zero_lt_two
  have h3 := (h2.rho _ _ h01).trans (h2.rho _ _ h02).symm
  rw [(h _ _ h01.ne).1, (h _ _ h02.ne).1] at h3
  simp [i₀, i₁, i₂] at h3

/-- With two nodes the distributions of Eq. (14) are not a more general family: each is a `p₁`
distribution. -/
theorem exists_p1_eq_two {t : Tables 2} (ht : IsDyadLaw t) (hpos : t.IsPositive) :
    ∃ π ∈ H₃ 2, p1 π = dyadProb t := by
  let u := thetaOf t 0 1
  let v := thetaOf t 1 0
  refine ⟨⟨rhoOf t 0 1, (u + v) / 2, ![(u - v) / 2, -((u - v) / 2)], 0⟩, by simp [H₃],
    funext fun x ↦ ((equation21 ht hpos ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ x).2).symm⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all [u, v] <;> ring

/-- The parameters with `α_+ = β_+ = 0` and the same distribution: the means of `{α_i}` and `{β_j}`
are subtracted from them and added to `θ`. -/
noncomputable def Params.centered (π : Params g) : Params g where
  ρ := π.ρ
  θ := π.θ + (∑ i, π.α i) / g + (∑ j, π.β j) / g
  α i := π.α i - (∑ i, π.α i) / g
  β j := π.β j - (∑ j, π.β j) / g

/-- The parameters `π.centered` satisfy the constraint `α_+ = β_+ = 0`. -/
theorem centered_mem_H₃ (π : Params g) : π.centered ∈ H₃ g := by
  have h : ∀ c : Fin g → ℝ, ∑ i, (c i - (∑ i, c i) / g) = 0 := by
    intro c
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · have : (g : ℝ) ≠ 0 := by positivity
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ this, sub_self]
  exact ⟨h _, h _⟩

/-- The constraint `α_+ = β_+ = 0` does not restrict the arrays. -/
theorem tables_centered (π : Params g) : tables π.centered = tables π :=
  tables_congr rfl fun i j _ ↦ by simp only [Params.centered]; ring

/-- The constraint `α_+ = β_+ = 0` does not restrict the exponent of Eq. (8). -/
theorem weight_centered (π : Params g) : weight π.centered = weight π := by
  funext x
  simp only [weight, Params.centered, sub_mul, sum_sub_distrib, ← mul_sum, sum_cast_outDegree,
    sum_cast_inDegree]
  congr 1
  ring

set_option linter.unusedVariables false in
/-- **p. 36, after Eq. (8)** (`holland1981:constraint`): the constraint `α_+ = β_+ = 0` excludes no
distribution. -/
theorem exists_mem_H₃ (hg : 0 < g) (π : Params g) : ∃ π' ∈ H₃ g, π'.ρ = π.ρ ∧ p1 π' = p1 π := by
  refine ⟨π.centered, centered_mem_H₃ π, rfl, funext fun x ↦ ?_⟩
  rw [p1_eq_dyadProb, p1_eq_dyadProb, tables_centered]

/-- **p. 36, after Eq. (8)** (`holland1981:identifying`): the constraint `α_+ = β_+ = 0` identifies
the parameters, for digraphs with at least three nodes. -/
theorem p1_injOn (hg : 3 ≤ g) : Set.InjOn p1 (H₃ g) := by
  intro π hπ π' hπ' h
  have h1 : tables π = tables π' := by
    refine (isDyadLaw_tables π).eq_of_dyadProb (isDyadLaw_tables π') ?_
    funext x
    rw [← p1_eq_dyadProb, ← p1_eq_dyadProb, h]
  have h2 := (equation22 (isDyadLaw_tables π) (isPositive_tables π) π').2 h1
  have hθ : ∀ i j, i ≠ j → π.θ + π.α i + π.β j = π'.θ + π'.α i + π'.β j := fun i j hij ↦
    ((isRestricted_tables π).theta i j hij).symm.trans (h2.theta i j hij)
  have hthird : ∀ i k : Fin g, ∃ j, j ≠ i ∧ j ≠ k := by
    intro i k
    have hc : #{i, k} < #(univ : Finset (Fin g)) := by
      rw [card_univ, Fintype.card_fin]
      exact card_le_two.trans_lt hg
    obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hc
    exact ⟨j, by simpa using hj⟩
  have hconst : ∀ f : Fin g → ℝ, ∑ i, f i = 0 → (∀ i k, f i = f k) → ∀ i, f i = 0 := by
    intro f hf hc i
    rw [sum_congr rfl fun k _ ↦ hc k i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hf
    exact (mul_eq_zero.1 hf).resolve_left (by norm_cast; omega)
  have hα : ∀ i, π.α i - π'.α i = 0 := by
    refine hconst _ (by rw [sum_sub_distrib, hπ.1, hπ'.1, sub_zero]) fun i k ↦ ?_
    obtain ⟨j, hji, hjk⟩ := hthird i k
    linarith [hθ i j hji.symm, hθ k j hjk.symm]
  have hβ : ∀ j, π.β j - π'.β j = 0 := by
    refine hconst _ (by rw [sum_sub_distrib, hπ.2, hπ'.2, sub_zero]) fun i k ↦ ?_
    obtain ⟨j, hji, hjk⟩ := hthird i k
    linarith [hθ j i hji, hθ j k hjk]
  let i₀ : Fin g := ⟨0, by omega⟩
  let i₁ : Fin g := ⟨1, by omega⟩
  have h01 : i₀ < i₁ := Nat.zero_lt_one
  refine Params.ext ?_ ?_ (funext fun i ↦ sub_eq_zero.1 (hα i))
    (funext fun j ↦ sub_eq_zero.1 (hβ j))
  · exact ((isRestricted_tables π).rho _ _ h01).symm.trans (h2.rho _ _ h01)
  · linarith [hθ _ _ h01.ne, hα i₀, hβ i₁]

/-- With two nodes the constraint `α_+ = β_+ = 0` does not identify the parameters. -/
theorem not_injOn_p1_two : ¬ Set.InjOn p1 (H₃ 2) := by
  intro h
  have h1 : (⟨0, 0, ![1, -1], ![1, -1]⟩ : Params 2) = ⟨0, 0, 0, 0⟩ := by
    refine h (by simp [H₃]) (by simp [H₃]) (funext fun x ↦ ?_)
    rw [p1_eq_dyadProb, p1_eq_dyadProb]
    congr 1
    refine tables_congr rfl fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  simpa using congrFun (congrArg Params.α h1) 0

end Holland1981
