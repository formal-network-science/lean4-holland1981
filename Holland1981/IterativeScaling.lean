module

public import Holland1981.IterativeScaling.Ties
public import Holland1981.LikelihoodEquations
public import Mathlib.Topology.Instances.Matrix

/-! # Section 3.1: an iterative scaling algorithm

The two algorithms of Section 3.1 converge to the maximum likelihood estimates of the
probabilities of the dyads, also when some of the estimates of the parameters are infinite. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology

variable {g : ℕ}

/-- `t` holds the maximum likelihood estimates `m̂_ij`, `â_ij` and `n̂_ij` under the hypothesis
`H`: `t` is a limit of the arrays of members of `H`, and gives the observed `x` the least upper
bound of the likelihood. The estimates of the parameters may be infinite, and some of the entries of
`t` are then zero (p. 39). -/
structure IsFit (H : Set (Params g)) (x : AdjMatrix g) (t : Tables g) : Prop where
  isDyadLaw : IsDyadLaw t
  exists_tendsto : ∃ π : ℕ → Params g, (∀ k, π k ∈ H) ∧ TendsToTables (fun k ↦ tables (π k)) atTop t
  isLUB : IsLUB ((fun π ↦ p1 π x) '' H) (dyadProb t x)

/-- Each of the hypotheses `H₀`, …, `H₃` is a submodel with the constraint `α_+ = β_+ = 0`. -/
private theorem exists_eq_submodel {H : Set (Params g)}
    (hH : H ∈ ({H₀ g, H₁ g, H₂ g, H₃ g} : Set (Set (Params g)))) :
    ∃ B R, H = H₃ g ∩ submodel g B R := by
  rcases hH with rfl | rfl | rfl | rfl
  · exact ⟨False, False, Set.ext fun π ↦ ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2.2, fun _ ↦ h.2.1⟩,
      fun h ↦ ⟨h.1, h.2.2 id, h.2.1 id⟩⟩⟩
  · exact ⟨True, False, by ext; simp [H₁, submodel]⟩
  · exact ⟨False, True, by ext; simp [H₂, submodel]⟩
  · exact ⟨True, True, by ext; simp [submodel]⟩

/-- The maximum likelihood estimates are the limits of members of the submodel that have the
observed values of its statistics: the likelihood equations, for estimates that may be infinite. -/
private theorem isFit_iff {B R : Prop} {x : AdjMatrix g} {t : Tables g} :
    IsFit (H₃ g ∩ submodel g B R) x t ↔ (∃ π, IsLimitOf B R π t) ∧ HasMargins x B R t := by
  have h1 : ∀ π : Params g, p1 π.centered x = p1 π x := fun π ↦ by
    rw [p1_eq_dyadProb, tables_centered, ← p1_eq_dyadProb]
  constructor
  · rintro ⟨-, ⟨π, hπ, hlim⟩, hx⟩
    have h : IsLimitOf B R π t := ⟨fun k ↦ (hπ k).2, hlim⟩
    exact ⟨⟨π, h⟩, h.hasMargins fun π' hπ' ↦ (h1 π').symm.trans_le
      (hx.1 ⟨_, ⟨centered_mem_H₃ π', centered_mem_submodel hπ'⟩, rfl⟩)⟩
  · rintro ⟨⟨π, h⟩, hx⟩
    refine ⟨h.isDyadLaw, ⟨fun k ↦ (π k).centered, fun k ↦ ⟨centered_mem_H₃ _,
      centered_mem_submodel (h.1 k)⟩, ?_⟩, ?_, fun b hb ↦ ?_⟩
    · simp only [tables_centered]
      exact h.2
    · rintro _ ⟨π', hπ', rfl⟩
      exact h.p1_le hx hπ'.2
    · exact le_of_tendsto' (h.tendsto_p1 x) fun k ↦ (h1 (π k)).symm.trans_le
        (hb ⟨_, ⟨centered_mem_H₃ _, centered_mem_submodel (h.1 k)⟩, rfl⟩)

/-- The estimates of the probabilities of the dyads are unique. -/
theorem IsFit.unique {H : Set (Params g)}
    (hH : H ∈ ({H₀ g, H₁ g, H₂ g, H₃ g} : Set (Set (Params g))))
    {x : AdjMatrix g} {t t' : Tables g} (h : IsFit H x t) (h' : IsFit H x t') : t = t' := by
  obtain ⟨B, R, rfl⟩ := exists_eq_submodel hH
  obtain ⟨⟨π, hπ⟩, hx⟩ := isFit_iff.1 h
  obtain ⟨⟨π', hπ'⟩, hx'⟩ := isFit_iff.1 h'
  exact hπ.unique hπ' hx hx'

/-- If the parameters have a maximum likelihood estimate `π̂`, then `m̂_ij`, `â_ij` and `n̂_ij` are
given by Eqs. (22)–(24) with `π̂` in place of `π` (p. 39). -/
theorem IsMLE.isFit {H : Set (Params g)} {x : AdjMatrix g} {π : Params g} (h : IsMLE H x π) :
    IsFit H x (tables π) := by
  refine ⟨isDyadLaw_tables π, ⟨fun _ ↦ π, fun _ ↦ h.1, fun i j ↦
    ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩⟩, ?_⟩
  rw [← p1_eq_dyadProb]
  exact IsGreatest.isLUB ⟨⟨π, h.1, rfl⟩, by
    rintro _ ⟨π', hπ', rfl⟩
    exact h.2 π' hπ'⟩

/-! ### The algorithm for the full `p₁` distribution -/

/-- **The algorithms with the steps `s 0, s 1, …`**, among them the row step and the normalizing
step, converge to the maximum likelihood estimates for the submodel that the steps fit, from every
start in the submodel. The column step belongs to the parameters `β_j`, the mutual step to `ρ`. -/
private theorem exists_isFit_cycleOf (x : AdjMatrix g) {k : ℕ} (s : Fin k → ScalingStep)
    {m₀ : Fin k} (hm₀ : s m₀ = .normalizing) (hrow : .row ∈ Set.range s) {B R : Prop}
    (hB : .column ∈ Set.range s ↔ B) (hR : .mutual ∈ Set.range s ↔ R) :
    ∃ t, IsFit (H₃ g ∩ submodel g B R) x t ∧ HasMargins x B R t ∧
      ∀ π₀ ∈ submodel g B R,
        TendsToTables (fun k ↦ (ScalingStep.cycleOf x s)^[k] (tables π₀)) atTop t := by
  have h1 : ∀ π₀ ∈ submodel g B R, ∃ t, (∃ π, IsLimitOf B R π t) ∧ HasMargins x B R t ∧
      TendsToTables (fun k ↦ (ScalingStep.cycleOf x s)^[k] (tables π₀)) atTop t := by
    intro π₀ hπ₀
    rw [← hB, ← hR] at hπ₀ ⊢
    obtain ⟨t, -, hx, hlim, π, hπ, hπt⟩ := exists_tendsto_cycleOf x s hm₀ hrow hπ₀
    exact ⟨t, ⟨π, hπ, hπt⟩, hx, hlim⟩
  obtain ⟨t, ⟨π, hπ⟩, hx, -⟩ := h1 ⟨0, 0, 0, 0⟩ ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨t, isFit_iff.2 ⟨⟨π, hπ⟩, hx⟩, hx, fun π₀ hπ₀ ↦ ?_⟩
  obtain ⟨t', ⟨π', hπ'⟩, hx', hlim⟩ := h1 π₀ hπ₀
  rwa [hπ.unique hπ' hx hx']

/-- **p. 40** (`holland1981:scaling:start`): the initial values `m_ij = a_ij = n_ij = .25` satisfy
Eqs. (22)–(24) with all the parameters zero. -/
theorem tables_zero (g : ℕ) : tables (⟨0, 0, 0, 0⟩ : Params g) =
    ⟨fun i j ↦ if i = j then 0 else 0.25, fun i j ↦ if i = j then 0 else 0.25,
      fun i j ↦ if i = j then 0 else 0.25⟩ := by
  ext i j <;> simp only [tables, kappa] <;> split_ifs <;> norm_num

/-- **p. 40** (`holland1981:scaling`): the algorithm of Eqs. (31)–(41) converges to the maximum
likelihood estimates, from every start that satisfies Eqs. (22)–(24). The limits satisfy the
likelihood equations (28)–(30).

Departure from the paper: the paper refers to the methods of Darroch and Ratcliff (1972), whose
theorem needs a positive solution of the constraints. A digraph need not give them one, so the
proof uses the observed digraph itself, denominators that may exceed the current values, and the
divergence of a cluster point from the iterates (`GeneralizedIterativeScaling`). -/
theorem cycle_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₃ g) x t ∧
    (mutuals x = ∑ i, ∑ j with i < j, t.m i j ∧ (∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)) ∧
      ∀ j, inDegree x j = ∑ i, (t.m i j + t.a i j)) ∧
    ∀ π₀ : Params g, TendsToTables (fun k ↦ (cycle x)^[k] (tables π₀)) atTop t := by
  obtain ⟨t, ht, hx, hlim⟩ := exists_isFit_cycleOf x ![.row, .column, .mutual, .normalizing]
    (m₀ := 3) rfl ⟨0, rfl⟩ (B := True) (R := True) (iff_true_intro ⟨1, rfl⟩)
    (iff_true_intro ⟨2, rfl⟩)
  have hH : H₃ g ∩ submodel g True True = H₃ g := by ext; simp [submodel]
  exact ⟨t, hH ▸ ht, ⟨hx.mutuals_eq trivial, hx.outDegree_eq, hx.inDegree_eq trivial⟩,
    fun π₀ ↦ hlim π₀ ⟨fun h ↦ absurd trivial h, fun h ↦ absurd trivial h⟩⟩

/-- **p. 39** (`holland1981:scaling:zeros`): when `X_{+j} = 0`, so that `β̂_j = -∞`, the entries
`m_ij` and `a_ij` are zero from the first cycle on: iterative scaling adjusts for this. -/
theorem cycle_eq_zero_of_inDegree {x : AdjMatrix g} {j : Fin g} (hj : inDegree x j = 0)
    (t : Tables g) (i : Fin g) : (cycle x t).m i j = 0 ∧ (cycle x t).a i j = 0 := by
  simp [cycle, normalizingStep, mutualStep, columnStep, hj]

/-- **p. 39** (`holland1981:scaling:zeros:fit`): when `X_{+j} = 0`, the estimates `m̂_ij` and `â_ij`
are zero. -/
theorem IsFit.eq_zero_of_inDegree {x : AdjMatrix g} {t : Tables g} (h : IsFit (H₃ g) x t)
    {j : Fin g} (hj : inDegree x j = 0) (i : Fin g) : t.m i j = 0 ∧ t.a i j = 0 := by
  have hH : H₃ g ∩ submodel g True True = H₃ g := by ext; simp [submodel]
  have h1 := (isFit_iff.1 (hH.symm ▸ h)).2.inDegree_eq trivial j
  have h2 := h.isDyadLaw.nonneg
  rw [hj, Nat.cast_zero, eq_comm, sum_eq_zero_iff_of_nonneg fun i _ ↦
    add_nonneg (h2 i j).1 (h2 i j).2.1] at h1
  exact (add_eq_zero_iff_of_nonneg (h2 i j).1 (h2 i j).2.1).1 (h1 i (mem_univ i))

/-! ### The algorithms for the submodels -/

/-- **p. 40** (`holland1981:scaling:H1`): without the mutual step, the algorithm converges to the
maximum likelihood estimates for the submodel `ρ = 0`, from every start in the submodel.

Departure from the paper: as for `cycle_tendsto`. -/
theorem cycle_H₁_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₁ g) x t ∧
    ((∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)) ∧
      ∀ j, inDegree x j = ∑ i, (t.m i j + t.a i j)) ∧
    ∀ π₀ : Params g, π₀.ρ = 0 → TendsToTables
      (fun k ↦ (fun t ↦ normalizingStep (columnStep x (rowStep x t)))^[k] (tables π₀)) atTop t := by
  obtain ⟨t, ht, hx, hlim⟩ := exists_isFit_cycleOf x ![.row, .column, .normalizing]
    (m₀ := 2) rfl ⟨0, rfl⟩ (B := True) (R := False) (iff_true_intro ⟨1, rfl⟩)
    (iff_false_intro (by simp))
  have hH : H₃ g ∩ submodel g True False = H₁ g := by ext; simp [submodel, H₁]
  exact ⟨t, hH ▸ ht, ⟨hx.outDegree_eq, hx.inDegree_eq trivial⟩,
    fun π₀ hπ₀ ↦ hlim π₀ ⟨fun h ↦ absurd trivial h, fun _ ↦ hπ₀⟩⟩

/-- **p. 41** (`holland1981:scaling:H2`): without the column step, the algorithm converges to the
maximum likelihood estimates for the submodel `β_j = 0`, from every start in the submodel, the
values `m_ij = a_ij = n_ij = .25` among them.

Departure from the paper: as for `cycle_tendsto`. -/
theorem cycle_H₂_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₂ g) x t ∧
    (mutuals x = ∑ i, ∑ j with i < j, t.m i j ∧ ∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)) ∧
    ∀ π₀ : Params g, π₀.β = 0 → TendsToTables
      (fun k ↦ (fun t ↦ normalizingStep (mutualStep x (rowStep x t)))^[k] (tables π₀)) atTop t := by
  obtain ⟨t, ht, hx, hlim⟩ := exists_isFit_cycleOf x ![.row, .mutual, .normalizing]
    (m₀ := 2) rfl ⟨0, rfl⟩ (B := False) (R := True)
    (iff_false_intro (by simp)) (iff_true_intro ⟨1, rfl⟩)
  have hH : H₃ g ∩ submodel g False True = H₂ g := by ext; simp [submodel, H₂]
  exact ⟨t, hH ▸ ht, ⟨hx.mutuals_eq trivial, hx.outDegree_eq⟩,
    fun π₀ hπ₀ ↦ hlim π₀ ⟨fun _ j ↦ congrFun hπ₀ j, fun h ↦ absurd trivial h⟩⟩

/-- **Eqs. (42) and (43)** (`holland1981:eq:43`), p. 40: `q_ij = 1 - p_ij`. -/
theorem tiesOf_q {t : Tables g} (ht : IsDyadLaw t) {i j : Fin g} (hij : i ≠ j) :
    (tiesOf t).q i j = 1 - (tiesOf t).p i j :=
  eq_sub_of_add_eq' (ht.sum_ties hij)

/-- **Eq. (44)** (`holland1981:eq:44`), p. 40: when `ρ = 0`, `log (p_ij / q_ij) = θ + α_i + β_j`. -/
theorem equation44 {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    Real.log ((tiesOf (tables π)).p i j / (tiesOf (tables π)).q i j) = π.θ + π.α i + π.β j := by
  obtain ⟨h1, h2⟩ := ties_of_rho_eq_zero hπ hij
  have h3 : 0 < 1 + Real.exp (π.θ + π.α i + π.β j) := by positivity
  simp only [tiesOf, h1, h2]
  rw [div_div_div_cancel_right₀ h3.ne', div_one, Real.log_exp]

/-- **p. 40** (`holland1981:eq:44:indep`): when `ρ = 0`, the entries `X_ij` are independent. -/
theorem p1_eq_prod_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) (x : AdjMatrix g) :
    p1 π x = ∏ i, ∏ j with j ≠ i,
      if x.1 i j then (tiesOf (tables π)).p i j else (tiesOf (tables π)).q i j := by
  rw [p1_eq_dyadProb]
  exact dyadProb_eq_prod_ne (fun i j _ ↦ tables_eq_ties hπ i j) x

/-- The probability of `x` in terms of the estimates `p̂_ij` and `q̂_ij = 1 - p̂_ij` of the submodel
`ρ = 0`. -/
theorem dyadProb_eq_prod_ties {x : AdjMatrix g} {t : Tables g} (h : IsFit (H₁ g) x t) :
    dyadProb t x = ∏ i, ∏ j with j ≠ i,
      if x.1 i j then (tiesOf t).p i j else 1 - (tiesOf t).p i j := by
  obtain ⟨π, hπ, hlim⟩ := h.exists_tendsto
  have hp : ∀ i j, Tendsto (fun k ↦ (tiesOf (tables (π k))).p i j) atTop (𝓝 ((tiesOf t).p i j)) :=
    fun i j ↦ (hlim i j).1.add (hlim i j).2.1
  have hq : ∀ i j, Tendsto (fun k ↦ (tiesOf (tables (π k))).q i j) atTop (𝓝 ((tiesOf t).q i j)) :=
    fun i j ↦ (hlim i j).2.2.add (hlim j i).2.1
  have h1 := fun k ↦ tables_eq_ties (hπ k).2
  rw [dyadProb_eq_prod_ne (p := (tiesOf t).p) (q := (tiesOf t).q) (fun i j _ ↦
    ⟨tendsto_nhds_unique (hlim i j).1 (((hp i j).mul (hp j i)).congr fun k ↦ (h1 k i j).1.symm),
      tendsto_nhds_unique (hlim i j).2.1
        (((hp i j).mul (hq j i)).congr fun k ↦ (h1 k i j).2.1.symm),
      tendsto_nhds_unique (hlim i j).2.2
        (((hq i j).mul (hq j i)).congr fun k ↦ (h1 k i j).2.2.symm)⟩) x]
  exact Fintype.prod_ne_congr fun i j hij ↦ by rw [tiesOf_q h.isDyadLaw hij]

/-- **p. 41** (`holland1981:scaling:ties:start`): the initial values `p_ij = q_ij = .50` are those
of the parameters zero. -/
theorem tiesOf_tables_zero (g : ℕ) : tiesOf (tables (⟨0, 0, 0, 0⟩ : Params g)) =
    ⟨fun i j ↦ if i = j then 0 else 0.5, fun i j ↦ if i = j then 0 else 0.5⟩ := by
  ext i j <;> simp only [tables_zero, tiesOf, eq_comm (a := j)] <;> split_ifs <;> norm_num

/-- **p. 40** (`holland1981:scaling:ties`): the algorithm of Eqs. (47)–(53) converges to the
estimates `p̂_ij` and `q̂_ij` of the submodel `ρ = 0`, from every start in the submodel.

Departure from the paper: as for `cycle_tendsto`. -/
theorem tieCycle_tendsto (x : AdjMatrix g) : ∃ t, IsFit (H₁ g) x t ∧
    ∀ π₀ : Params g, π₀.ρ = 0 → ∀ i j,
      Tendsto (fun k ↦ ((tieCycle x)^[k] (tiesOf (tables π₀))).p i j) atTop
        (𝓝 ((tiesOf t).p i j)) ∧
      Tendsto (fun k ↦ ((tieCycle x)^[k] (tiesOf (tables π₀))).q i j) atTop
        (𝓝 ((tiesOf t).q i j)) := by
  have hH : H₃ g ∩ submodel g True False = H₁ g := by ext; simp [submodel, H₁]
  obtain ⟨t, π, hπ, hx, -⟩ := exists_tendsto_tieCycle x (π₀ := ⟨0, 0, 0, 0⟩) rfl
  refine ⟨t, hH ▸ isFit_iff.2 ⟨⟨π, hπ⟩, hx⟩, fun π₀ hπ₀ ↦ ?_⟩
  obtain ⟨t', π', hπ', hx', hlim⟩ := exists_tendsto_tieCycle x hπ₀
  rw [hπ.unique hπ' hx hx']
  exact hlim

/-! ### The submodels in which a tie depends on one of its two nodes only -/

/-- The digraph with every edge reversed. -/
def reversed (x : AdjMatrix g) : AdjMatrix g := ⟨fun i j ↦ x.1 j i, fun i ↦ x.2 i⟩

/-- The arrays of the dyads of the reversed digraph. -/
def Tables.reversed (t : Tables g) : Tables g := ⟨t.m, fun i j ↦ t.a j i, t.n⟩

/-- The parameters with productivity and attractiveness exchanged. -/
def Params.reversed (π : Params g) : Params g := ⟨π.ρ, π.θ, π.β, π.α⟩

/-- Exchanging the `α_i` with the `β_j` reverses the digraph. -/
theorem tables_reversed (π : Params g) : tables π.reversed = (tables π).reversed := by
  have h : ∀ i j, kappa ⟨π.ρ, π.θ, π.β, π.α⟩ i j = kappa π i j := fun i j ↦ by
    simp only [kappa]
    ring_nf
  ext i j <;> simp only [tables, h, Tables.reversed, Params.reversed, kappa_comm π j i,
    eq_comm (a := j)] <;> ring_nf

/-- The probability of the reversed digraph with the arrays of its dyads. -/
theorem dyadProb_reversed (t : Tables g) (x : AdjMatrix g) :
    dyadProb t.reversed (reversed x) = dyadProb t x := by
  have h : ∀ i j, entry (reversed x) i j = entry x j i := fun _ _ ↦ rfl
  simp only [dyadProb, Tables.reversed, h, prod_filter]
  congr 1
  · congr 1
    · simp only [mul_comm]
    · rw [Finset.prod_comm (f := fun i j ↦ if j ≠ i then _ else _)]
      simp only [ne_comm]
  · simp only [mul_comm]

/-- The estimates for the reversed digraph. -/
theorem IsFit.reversed {H : Set (Params g)} {x : AdjMatrix g} {t : Tables g} (h : IsFit H x t) :
    IsFit (Params.reversed ⁻¹' H) (Holland1981.reversed x) t.reversed := by
  have hp : ∀ π : Params g, p1 π.reversed (Holland1981.reversed x) = p1 π x := fun π ↦ by
    rw [p1_eq_dyadProb, tables_reversed, dyadProb_reversed, ← p1_eq_dyadProb]
  obtain ⟨ht, ⟨π, hπ, hlim⟩, hx⟩ := h
  refine ⟨⟨ht.m_comm, ht.n_comm, ht.diag, fun i j ↦ ⟨(ht.nonneg i j).1, (ht.nonneg j i).2.1,
    (ht.nonneg i j).2.2⟩, fun i j hij ↦ ?_⟩, ⟨fun k ↦ (π k).reversed, hπ, fun i j ↦ ?_⟩, ?_⟩
  · have := ht.sum_eq_one i j hij
    simp only [Tables.reversed]
    linarith
  · simp only [tables_reversed]
    exact ⟨(hlim i j).1, (hlim j i).2.1, (hlim i j).2.2⟩
  · rw [dyadProb_reversed]
    convert hx using 1
    ext y
    exact ⟨fun ⟨π, hπ, e⟩ ↦ ⟨π.reversed, hπ, (hp π.reversed).symm.trans e⟩,
      fun ⟨π, hπ, e⟩ ↦ ⟨π.reversed, hπ, (hp π).trans e⟩⟩

/-- **Eq. (54)** (`holland1981:eq:54:limits`), p. 41, for every digraph: the estimated probability
of a tie from `i` under `H₀` is `X_{i+} / (g - 1)`, also when it is 0 or 1 and the estimate of `α_i`
is infinite. -/
theorem IsFit.tie_H₀ {x : AdjMatrix g} {t : Tables g} (h : IsFit (H₀ g) x t) {i j : Fin g}
    (hij : i ≠ j) : t.m i j + t.a i j = outDegree x i / (g - 1) := by
  have hH : H₀ g = H₃ g ∩ submodel g False False :=
    Set.ext fun π ↦ ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2.2, fun _ ↦ h.2.1⟩,
      fun h ↦ ⟨h.1, h.2.2 id, h.2.1 id⟩⟩
  rw [hH] at h
  obtain ⟨⟨π, hπ, hlim⟩, hx⟩ := isFit_iff.1 h
  have h1 : ∀ k, i ≠ k → t.m i k + t.a i k = t.m i j + t.a i j := fun k hik ↦ by
    refine tendsto_nhds_unique ((hlim i k).1.add (hlim i k).2.1) ?_
    refine ((hlim i j).1.add (hlim i j).2.1).congr fun n ↦ ?_
    have hβ := (hπ n).1 id
    have hρ := (hπ n).2 id
    rw [(ties_of_rho_eq_zero hρ hij).1, (ties_of_rho_eq_zero hρ hik).1, hβ, hβ]
  have hg : (g : ℝ) - 1 ≠ 0 := by
    have : 2 ≤ g := by have := i.2; have := j.2; have := Fin.val_ne_of_ne hij; omega
    have : (2 : ℝ) ≤ g := by exact_mod_cast this
    linarith
  rw [eq_div_iff hg, hx.outDegree_eq i, ← add_sum_erase _ _ (mem_univ i),
    sum_congr rfl fun k hk ↦ h1 k (ne_of_mem_erase hk).symm]
  have h4 := h.isDyadLaw.diag i
  rw [h4.1, h4.2.1, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pred i.pos]
  ring

/-- The estimated probability of a tie to `j` under `ρ = 0` and `α_i = 0` is `X_{+j} / (g - 1)`, by
the reversal of the digraph. -/
theorem IsFit.tie_columns {x : AdjMatrix g} {t : Tables g}
    (h : IsFit {π | π ∈ H₁ g ∧ ∀ i, π.α i = 0} x t) {i j : Fin g} (hij : i ≠ j) :
    t.m i j + t.a i j = inDegree x j / (g - 1) := by
  have h1 : Params.reversed ⁻¹' {π | π ∈ H₁ g ∧ ∀ i, π.α i = 0} = H₀ g := Set.ext fun π ↦
    ⟨fun ⟨⟨⟨h, h'⟩, hρ⟩, hα⟩ ↦ ⟨⟨h', h⟩, hρ, hα⟩, fun ⟨⟨h, h'⟩, hρ, hα⟩ ↦ ⟨⟨⟨h', h⟩, hρ⟩, hα⟩⟩
  have h2 := IsFit.tie_H₀ (h1 ▸ h.reversed) hij.symm
  rw [h.isDyadLaw.m_comm i j]
  exact h2

/-- There are estimates of the probabilities under `ρ = 0` and `α_i = 0`. -/
theorem exists_isFit_columns (x : AdjMatrix g) :
    ∃ t, IsFit {π | π ∈ H₁ g ∧ ∀ i, π.α i = 0} x t := by
  obtain ⟨t, h, -⟩ := exists_isFit_cycleOf (reversed x) ![.row, .normalizing] (m₀ := 1) rfl ⟨0, rfl⟩
    (B := False) (R := False) (by simp) (by simp)
  have h1 : Params.reversed ⁻¹' (H₃ g ∩ submodel g False False) =
      {π | π ∈ H₁ g ∧ ∀ i, π.α i = 0} := Set.ext fun π ↦
    ⟨fun ⟨⟨h, h'⟩, hα, hρ⟩ ↦ ⟨⟨⟨h', h⟩, hρ id⟩, hα id⟩,
      fun ⟨⟨⟨h, h'⟩, hρ⟩, hα⟩ ↦ ⟨⟨h', h⟩, fun _ ↦ hα, fun _ ↦ hρ⟩⟩
  exact ⟨t.reversed, h1 ▸ h.reversed⟩

/-! ### The second algorithm as iterative proportional fitting -/

/-- **p. 40 and p. 41** (`holland1981:scaling:ties:three-way`): the second algorithm is the
iterative proportional fitting of the model of "no three-factor interaction" in the three-way table
with the entries `f i j k`, for the value `k` of `X_ij`: a cycle fits in turn the observed margins
of `(i, k)`, of `(j, k)` and of `(i, j)`. -/
theorem tieCycle_eq_proportionalFitting (x : AdjMatrix g) (t : TieTables g) {i j : Fin g}
    (hij : i ≠ j) :
    let N := observedTable x
    let f := fitPairs N (fitColumns N (fitRows N t.threeWay))
    (tieCycle x t).p i j = f i j true ∧ (tieCycle x t).q i j = f i j false :=
  ⟨threeWay_tieCycle x t hij true, threeWay_tieCycle x t hij false⟩

end Holland1981
