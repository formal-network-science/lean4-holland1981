module

public import Holland1981.Dyads
public import Mathlib.Probability.ConditionalProbability

/-! # Section 2.1: directed graphs with independent dyads

The distribution of a random adjacency matrix with independent dyads, its exponential form and its
natural parameters, Eqs. (9)–(18). -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Ω → AdjMatrix g} {P : Measure Ω}
  {t : Tables g}

/-- The probabilities of the dyads are positive, as the logarithms of Eqs. (15) and (16) need. -/
def Tables.IsPositive (t : Tables g) : Prop :=
  ∀ i j, i ≠ j → 0 < t.m i j ∧ 0 < t.a i j ∧ 0 < t.n i j

/-! ### Random matrices with finitely many values -/

/-- Finitely many random variables with countably many values are independent if and only if their
joint probability function is the product of their probability functions. -/
theorem iIndepFun_iff_measureReal_eq_prod {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ i, Countable (β i)] [∀ i, MeasurableSingletonClass (β i)]
    [IsProbabilityMeasure P] {f : ∀ i, Ω → β i} (hf : ∀ i, Measurable (f i)) :
    iIndepFun f P ↔
      ∀ b : ∀ i, β i, P.real {ω | ∀ i, f i ω = b i} = ∏ i, P.real {ω | f i ω = b i} := by
  have hf' : Measurable fun ω i ↦ f i ω := measurable_pi_iff.2 hf
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hf i).aemeasurable, Measure.ext_iff_singleton]
  refine forall_congr' fun b ↦ ?_
  have h1 : P.map (fun ω i ↦ f i ω) {b} = P {ω | ∀ i, f i ω = b i} := by
    rw [Measure.map_apply hf' (measurableSet_singleton b)]
    congr 1
    ext ω
    simp [funext_iff]
  have h2 : ∀ i, P.map (f i) {b i} = P {ω | f i ω = b i} := fun i ↦
    Measure.map_apply (hf i) (measurableSet_singleton (b i))
  simp only [Measure.pi_singleton, h1, h2, measureReal_def, ← ENNReal.toReal_prod]
  rw [ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _)]

/-- The probability of an event for the random adjacency matrix `X` is a sum over `G`. -/
theorem measureReal_setOf_eq_sum [IsFiniteMeasure P] (hX : Measurable X) (Q : AdjMatrix g → Prop)
    [DecidablePred Q] : P.real {ω | Q (X ω)} = ∑ x with Q x, P.real {ω | X ω = x} := by
  have h := sum_measureReal_preimage_singleton (μ := P) (univ.filter Q) (f := X)
    fun y _ ↦ hX (measurableSet_singleton y)
  rw [coe_filter_univ] at h
  exact h.symm

/-- The entries of a random adjacency matrix are random variables. -/
theorem measurable_entry (hX : Measurable X) (i j : Fin g) : Measurable fun ω ↦ (X ω).1 i j :=
  (measurable_pi_iff.1 (measurable_pi_iff.1 (measurable_subtypeVal.comp hX) i) j)

/-! ### Independent dyads -/

/-- The probabilities of the four values of a dyad, Eqs. (9)–(11). -/
theorem HasDyads.prob_cell (h : HasDyads X P t) {i j : Fin g} (hij : i < j) (k l : Bool) :
    P.real {ω | (X ω).1 i j = k ∧ (X ω).1 j i = l} = t.cell i j k l := by
  cases k <;> cases l
  · exact h.prob_null i j hij
  · simpa only [and_comm, Tables.cell] using h.prob_asymmetric j i hij.ne'
  · exact h.prob_asymmetric i j hij.ne
  · exact h.prob_mutual i j hij

/-- **Eq. (12)** (`holland1981:eq:12:sum`), p. 36: `m_ij + a_ij + a_ji + n_ij = 1`. -/
theorem equation12 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t) {i j : Fin g}
    (hij : i < j) : t.m i j + t.a i j + t.a j i + t.n i j = 1 := by
  have h1 := sum_measureReal_preimage_singleton (μ := P) (univ : Finset (Bool × Bool))
    (f := fun ω ↦ ((X ω).1 i j, (X ω).1 j i)) fun y _ ↦
      ((measurable_entry hX i j).prodMk (measurable_entry hX j i)) (measurableSet_singleton y)
  have h2 : ∀ p : Bool × Bool, P.real ((fun ω ↦ ((X ω).1 i j, (X ω).1 j i)) ⁻¹' {p}) =
      t.cell i j p.1 p.2 := fun p ↦ by
    rw [← h.prob_cell hij]
    congr 1
    ext ω
    simp [Prod.ext_iff]
  simp only [h2, coe_univ, Set.preimage_univ, probReal_univ] at h1
  simpa [h1] using (t.sum_cell i j fun _ _ ↦ 1).symm

/-- **Eq. (13)** (`holland1981:eq:13:law`), p. 36: the probability distribution of a random
adjacency matrix with independent dyads. -/
theorem equation13 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (x : AdjMatrix g) : P.real {ω | X ω = x} = dyadProb t x := by
  have h1 := (iIndepFun_iff_measureReal_eq_prod fun e : {e : Fin g × Fin g // e.1 < e.2} ↦
    (measurable_entry hX e.1.1 e.1.2).prodMk (measurable_entry hX e.1.2 e.1.1)).1 h.indep
    (dyadEquiv g false x)
  have h2 : ∀ ω, (∀ e : {e : Fin g × Fin g // e.1 < e.2},
      ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1) = dyadEquiv g false x e) ↔ X ω = x := fun ω ↦
    funext_iff.symm.trans (dyadEquiv g false).injective.eq_iff
  simp only [h2] at h1
  rw [h1, dyadProb_eq_prod, prod_lt_eq_prod_subtype]
  refine Fintype.prod_congr _ _ fun e ↦ ?_
  rw [← h.prob_cell e.2]
  simp only [dyadEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]

/-- **p. 36, before Eq. (9)** (`holland1981:dyads-specify`): the values of `m_ij`, `a_ij` and `n_ij`
specify the distribution of `X` completely. A random adjacency matrix has independent dyads with
these probabilities if and only if its distribution is that of Eq. (13). -/
theorem hasDyads_iff [IsProbabilityMeasure P] (hX : Measurable X) (ht : IsDyadLaw t) :
    HasDyads X P t ↔ ∀ x, P.real {ω | X ω = x} = dyadProb t x := by
  refine ⟨equation13 hX, fun h ↦ ?_⟩
  have hsum : ∀ i j, i < j → t.m i j + t.a i j + t.a j i + t.n i j = 1 := fun i j hij ↦
    ht.sum_eq_one i j hij.ne
  have hcell : ∀ i j, i < j → ∀ k l,
      P.real {ω | (X ω).1 i j = k ∧ (X ω).1 j i = l} = t.cell i j k l := by
    intro i j hij k l
    rw [measureReal_setOf_eq_sum hX fun x ↦ x.1 i j = k ∧ x.1 j i = l]
    simp only [h, sum_filter]
    have := sum_dyadProb_mul hsum hij fun k' l' ↦ if k' = k ∧ l' = l then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [this]
    cases k <;> cases l <;> simp [Tables.cell]
  refine ⟨?_, fun i j hij ↦ hcell i j hij true true, fun i j hij ↦ ?_,
    fun i j hij ↦ hcell i j hij false false⟩
  · refine (iIndepFun_iff_measureReal_eq_prod fun e : {e : Fin g × Fin g // e.1 < e.2} ↦
      (measurable_entry hX e.1.1 e.1.2).prodMk (measurable_entry hX e.1.2 e.1.1)).2 fun d ↦ ?_
    obtain ⟨x, rfl⟩ := (dyadEquiv g false).surjective d
    have h2 : ∀ ω, (∀ e : {e : Fin g × Fin g // e.1 < e.2},
        ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1) = dyadEquiv g false x e) ↔ X ω = x := fun ω ↦
      funext_iff.symm.trans (dyadEquiv g false).injective.eq_iff
    simp only [h2]
    rw [h, dyadProb_eq_prod, prod_lt_eq_prod_subtype]
    refine Fintype.prod_congr _ _ fun e ↦ ?_
    rw [← hcell _ _ e.2]
    simp only [dyadEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  · rcases hij.lt_or_gt with h' | h'
    · exact hcell i j h' true false
    · simpa only [and_comm, Tables.cell] using hcell j i h' false true

/-- **Eq. (14)** (`holland1981:eq:14`), p. 36: the exponential form of Eq. (13). -/
theorem equation14 (ht : IsDyadLaw t) (hpos : t.IsPositive) (x : AdjMatrix g) :
    dyadProb t x = Real.exp (∑ i, ∑ j with i < j, rhoOf t i j * (entry x i j * entry x j i) +
      ∑ i, ∑ j with j ≠ i, thetaOf t i j * entry x i j) * ∏ i, ∏ j with i < j, t.n i j := by
  have hn : 0 < ∏ i, ∏ j with i < j, t.n i j :=
    prod_pos fun i _ ↦ prod_pos fun j hj ↦ (hpos i j (ne_of_lt (by simpa using hj))).2.2
  rw [dyadProb_eq_prod, sum_ne_eq_sum_lt, ← sum_add_distrib]
  simp only [← sum_add_distrib, Real.exp_sum, ← prod_mul_distrib]
  refine prod_lt_congr fun i j hij ↦ ?_
  obtain ⟨hm, ha, hn⟩ := hpos i j hij.ne
  obtain ⟨-, ha', -⟩ := hpos j i hij.ne'
  have h1 : Real.exp (rhoOf t i j) = t.m i j * t.n i j / (t.a i j * t.a j i) :=
    Real.exp_log (by positivity)
  have h2 : Real.exp (thetaOf t i j) = t.a i j / t.n i j := Real.exp_log (by positivity)
  have h3 : Real.exp (thetaOf t j i) = t.a j i / t.n i j := by
    rw [thetaOf, ht.n_comm j i]
    exact Real.exp_log (by positivity)
  cases hx : x.1 i j <;> cases hx' : x.1 j i <;>
    simp only [entry, hx, hx', Tables.cell, Real.exp_add, h1, h2, h3, Bool.toNat_true,
      Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, Real.exp_zero, one_mul] <;>
    field_simp

/-- Eqs. (15) and (16) solved for `n_ij`, `a_ij` and `m_ij` with Eq. (12). -/
theorem IsDyadLaw.solve (ht : IsDyadLaw t) (hpos : t.IsPositive) {i j : Fin g} (hij : i ≠ j) :
    t.n i j = 1 / (1 + Real.exp (thetaOf t i j) + Real.exp (thetaOf t j i) +
        Real.exp (rhoOf t i j + thetaOf t i j + thetaOf t j i)) ∧
      t.a i j = Real.exp (thetaOf t i j) * t.n i j ∧
      t.m i j = Real.exp (rhoOf t i j + thetaOf t i j + thetaOf t j i) * t.n i j := by
  obtain ⟨hm, ha, hn⟩ := hpos i j hij
  obtain ⟨-, ha', -⟩ := hpos j i hij.symm
  have h1 : Real.exp (rhoOf t i j) = t.m i j * t.n i j / (t.a i j * t.a j i) :=
    Real.exp_log (by positivity)
  have h2 : Real.exp (thetaOf t i j) = t.a i j / t.n i j := Real.exp_log (by positivity)
  have h3 : Real.exp (thetaOf t j i) = t.a j i / t.n i j := by
    rw [thetaOf, ht.n_comm j i]
    exact Real.exp_log (by positivity)
  have h4 := ht.sum_eq_one i j hij
  rw [Real.exp_add, Real.exp_add, h1, h2, h3]
  refine ⟨?_, by field_simp, by field_simp⟩
  field_simp
  linarith

/-- The natural parameters determine the original parameters. -/
theorem IsDyadLaw.eq_of_natural {t' : Tables g} (ht : IsDyadLaw t) (hpos : t.IsPositive)
    (ht' : IsDyadLaw t') (hpos' : t'.IsPositive)
    (h : ∀ i j, i ≠ j → rhoOf t i j = rhoOf t' i j ∧ thetaOf t i j = thetaOf t' i j) : t = t' := by
  have key : ∀ i j, t.m i j = t'.m i j ∧ t.a i j = t'.a i j ∧ t.n i j = t'.n i j := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨h1, h2, h3⟩ := ht.diag i
      obtain ⟨h1', h2', h3'⟩ := ht'.diag i
      simp only [h1, h2, h3, h1', h2', h3', and_self]
    · obtain ⟨h1, h2, h3⟩ := ht.solve hpos hij
      obtain ⟨h1', h2', h3'⟩ := ht'.solve hpos' hij
      rw [(h i j hij).1, (h i j hij).2, (h j i hij.symm).2] at h1 h3
      rw [(h i j hij).2] at h2
      have hn : t.n i j = t'.n i j := h1.trans h1'.symm
      exact ⟨by rw [h3, h3', hn], by rw [h2, h2', hn], hn⟩
  ext i j
  exacts [(key i j).1, (key i j).2.1, (key i j).2.2]

/-- **p. 36, after Eq. (16)** (`holland1981:natural-parameters`): the natural parameters `ρ_ij` and
`θ_ij` are equivalent to the original parameters `m_ij`, `a_ij` and `n_ij` subject to Eq. (12): all
the values of the natural parameters occur, each for one set of original parameters. -/
theorem natural_parameters (ρ θ : Fin g → Fin g → ℝ) (hρ : ∀ i j, ρ i j = ρ j i) :
    ∃! t : Tables g, IsDyadLaw t ∧ t.IsPositive ∧
      ∀ i j, i ≠ j → rhoOf t i j = ρ i j ∧ thetaOf t i j = θ i j := by
  let k : Fin g → Fin g → ℝ := fun i j ↦
    1 + Real.exp (θ i j) + Real.exp (θ j i) + Real.exp (ρ i j + θ i j + θ j i)
  have hk : ∀ i j, 0 < k i j := fun i j ↦ by positivity
  have hk' : ∀ i j, k i j = k j i := fun i j ↦ by
    simp only [k, hρ j i, add_right_comm (ρ i j) (θ j i), add_right_comm (1 : ℝ) (Real.exp (θ j i))]
  let t : Tables g :=
    { m := fun i j ↦ if i = j then 0 else Real.exp (ρ i j + θ i j + θ j i) / k i j
      a := fun i j ↦ if i = j then 0 else Real.exp (θ i j) / k i j
      n := fun i j ↦ if i = j then 0 else 1 / k i j }
  have ht : IsDyadLaw t :=
    { m_comm := fun i j ↦ by
        simp only [t, hk' i j, hρ i j, eq_comm (a := i), add_right_comm (ρ j i) (θ i j)]
      n_comm := fun i j ↦ by simp only [t, hk' i j, eq_comm (a := i)]
      diag := fun i ↦ by simp [t]
      nonneg := fun i j ↦ by
        have := hk i j
        simp only [t]
        split_ifs
        · simp
        · exact ⟨by positivity, by positivity, by positivity⟩
      sum_eq_one := fun i j hij ↦ by
        simp only [t, ite_eq_right hij, ite_eq_right hij.symm, hk' j i, ← add_div]
        rw [div_eq_one_iff_eq (hk i j).ne']
        ring }
  have hpos : t.IsPositive := fun i j hij ↦ by
    have := hk i j
    simp only [t, ite_eq_right hij]
    exact ⟨by positivity, by positivity, by positivity⟩
  have hnat : ∀ i j, i ≠ j → rhoOf t i j = ρ i j ∧ thetaOf t i j = θ i j := by
    intro i j hij
    have := hk i j
    constructor
    · rw [rhoOf, ← Real.log_exp (ρ i j)]
      simp only [t, ite_eq_right hij, ite_eq_right hij.symm, hk' j i, Real.exp_add]
      congr 1
      field_simp
    · rw [thetaOf, ← Real.log_exp (θ i j)]
      simp only [t, ite_eq_right hij]
      congr 1
      field_simp
  refine ⟨t, ⟨ht, hpos, hnat⟩, fun t' ⟨ht', hpos', hnat'⟩ ↦ ?_⟩
  refine ht'.eq_of_natural hpos' ht hpos fun i j hij ↦ ?_
  rw [(hnat i j hij).1, (hnat i j hij).2]
  exact hnat' i j hij

/-- `P(X_ij = k | X_ji = l)` in terms of the probabilities of the dyad. -/
private theorem cond_entry [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (ht : IsDyadLaw t) {i j : Fin g} (hij : i ≠ j) (k l : Bool) :
    (cond P {ω | (X ω).1 j i = l}).real {ω | (X ω).1 i j = k} =
      t.cell i j k l / (t.cell i j true l + t.cell i j false l) := by
  have hcell : ∀ k l, P.real {ω | (X ω).1 i j = k ∧ (X ω).1 j i = l} = t.cell i j k l := by
    intro k l
    rcases hij.lt_or_gt with h' | h'
    · exact h.prob_cell h' k l
    · have h1 := h.prob_cell h' l k
      simp only [and_comm] at h1 ⊢
      rw [h1]
      cases k <;> cases l <;> simp [Tables.cell, ht.m_comm i j, ht.n_comm i j]
  have hm : ∀ i j l, MeasurableSet {ω | (X ω).1 i j = l} := fun i j l ↦
    measurable_entry hX i j (measurableSet_singleton l)
  have hsum : P.real {ω | (X ω).1 j i = l} = t.cell i j true l + t.cell i j false l := by
    rw [← measureReal_inter_add_sdiff (hm i j true), ← hcell, ← hcell]
    congr 2 <;> ext ω <;> simp [and_comm]
  have hinter : {ω | (X ω).1 j i = l} ∩ {ω | (X ω).1 i j = k} =
      {ω | (X ω).1 i j = k ∧ (X ω).1 j i = l} := by
    ext ω
    simp [and_comm]
  rw [measureReal_def, cond_apply (hm j i l), ENNReal.toReal_mul, ENNReal.toReal_inv, hinter,
    ← measureReal_def, ← measureReal_def, hcell, hsum, inv_mul_eq_div]

/-- **Eq. (17)** (`holland1981:eq:17`), p. 36: `exp ρ_ij` is the ratio of the odds of `X_ij = 1`
given `X_ji = 1` to those given `X_ji = 0`. -/
theorem equation17 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (ht : IsDyadLaw t) (hpos : t.IsPositive) {i j : Fin g} (hij : i ≠ j) :
    Real.exp (rhoOf t i j) =
      ((cond P {ω | (X ω).1 j i = true}).real {ω | (X ω).1 i j = true} /
        (cond P {ω | (X ω).1 j i = true}).real {ω | (X ω).1 i j = false}) /
      ((cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = true} /
        (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = false}) := by
  obtain ⟨hm, ha, hn⟩ := hpos i j hij
  obtain ⟨-, ha', -⟩ := hpos j i hij.symm
  simp only [cond_entry hX h ht hij, Tables.cell]
  rw [rhoOf, Real.exp_log (by positivity)]
  field_simp

/-- **p. 36, after Eq. (17)** (`holland1981:force-of-reciprocation`): `ρ_ij` is positive if and only
if `X_ij = 1` is more likely given `X_ji = 1` than given `X_ji = 0`. -/
theorem rhoOf_pos_iff [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (ht : IsDyadLaw t) (hpos : t.IsPositive) {i j : Fin g} (hij : i ≠ j) :
    0 < rhoOf t i j ↔ (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = true} <
      (cond P {ω | (X ω).1 j i = true}).real {ω | (X ω).1 i j = true} := by
  obtain ⟨hm, ha, hn⟩ := hpos i j hij
  obtain ⟨-, ha', -⟩ := hpos j i hij.symm
  -- the conditional probabilities of `X_ij = 1` and `X_ij = 0` are positive and add up to 1
  have hcell : ∀ k l, 0 < t.cell i j k l := by
    rintro (_ | _) (_ | _)
    exacts [hn, ha', ha, hm]
  have hprob : ∀ k l, 0 < (cond P {ω | (X ω).1 j i = l}).real {ω | (X ω).1 i j = k} := by
    intro k l
    rw [cond_entry hX h ht hij]
    exact div_pos (hcell k l) (add_pos (hcell true l) (hcell false l))
  have hadd : ∀ l, (cond P {ω | (X ω).1 j i = l}).real {ω | (X ω).1 i j = false} =
      1 - (cond P {ω | (X ω).1 j i = l}).real {ω | (X ω).1 i j = true} := by
    intro l
    rw [cond_entry hX h ht hij, cond_entry hX h ht hij, eq_sub_iff_add_eq, ← add_div, add_comm]
    exact div_self (add_pos (hcell true l) (hcell false l)).ne'
  have h0 := hprob false true
  have h1 := hprob false false
  rw [← Real.one_lt_exp_iff, equation17 hX h ht hpos hij,
    one_lt_div (div_pos (hprob true false) h1), div_lt_div_iff₀ h1 h0, hadd, hadd]
  constructor <;> intro h <;> linarith

/-- **Eq. (18)** (`holland1981:eq:18`), p. 36: `exp θ_ij` is the odds of `X_ij = 1` given
`X_ji = 0`. -/
theorem equation18 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (ht : IsDyadLaw t) (hpos : t.IsPositive) {i j : Fin g} (hij : i ≠ j) :
    Real.exp (thetaOf t i j) =
      (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = true} /
        (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = false} := by
  obtain ⟨hm, ha, hn⟩ := hpos i j hij
  simp only [cond_entry hX h ht hij, Tables.cell]
  rw [thetaOf, Real.exp_log (by positivity)]
  field_simp

end Holland1981
