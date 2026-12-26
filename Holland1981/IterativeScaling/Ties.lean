module

public import Holland1981.IterativeScaling.Likelihood

/-! # The second algorithm of Section 3.1

The algorithm of Eqs. (47)–(53) as iterative proportional fitting of the three-way table with an
entry for each pair of nodes and each value of `X_ij`, and its convergence. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology

variable {g : ℕ}

/-! ### Iterative proportional fitting -/

/-- The three-way table of the observed `x`: the entry `(i, j, k)`, for `i ≠ j`, is 1 if `X_ij = k`
and 0 otherwise. The entries with `i = j` are zero. -/
def observedTable (x : AdjMatrix g) (i j : Fin g) (k : Bool) : ℝ :=
  if i ≠ j ∧ x.1 i j = k then 1 else 0

/-- The tables `(p_ij)` and `(q_ij)` as one three-way table: the entry `(i, j, k)` is the
probability that `X_ij = k`. -/
def TieTables.threeWay (t : TieTables g) (i j : Fin g) (k : Bool) : ℝ :=
  bif k then t.p i j else t.q i j

/-- The step of iterative proportional fitting that gives the table `f` the margin of `(i, k)` of
the table `N`. -/
noncomputable def fitRows (N f : Fin g → Fin g → Bool → ℝ) (i j : Fin g) (k : Bool) : ℝ :=
  f i j k * ((∑ j', N i j' k) / ∑ j', f i j' k)

/-- The step of iterative proportional fitting that gives the table `f` the margin of `(j, k)` of
the table `N`. -/
noncomputable def fitColumns (N f : Fin g → Fin g → Bool → ℝ) (i j : Fin g) (k : Bool) : ℝ :=
  f i j k * ((∑ i', N i' j k) / ∑ i', f i' j k)

/-- The step of iterative proportional fitting that gives the table `f` the margin of `(i, j)` of
the table `N`. -/
noncomputable def fitPairs (N f : Fin g → Fin g → Bool → ℝ) (i j : Fin g) (k : Bool) : ℝ :=
  f i j k * ((∑ k', N i j k') / ∑ k', f i j k')

/-- The entry of the observed table for `X_ij = 1`. -/
theorem observedTable_true (x : AdjMatrix g) (i j : Fin g) :
    observedTable x i j true = entry x i j := by
  by_cases hij : i = j
  · subst hij
    simp [observedTable, entry, x.2]
  · cases h : x.1 i j <;> simp [observedTable, entry, hij, h]

/-- The entry of the observed table for `X_ij = 0`. -/
theorem observedTable_false (x : AdjMatrix g) (i j : Fin g) :
    observedTable x i j false = (1 - if i = j then 1 else 0) - entry x i j := by
  by_cases hij : i = j
  · subst hij
    simp [observedTable, entry, x.2]
  · cases h : x.1 i j <;> simp [observedTable, entry, hij, h]

/-- The entries of the observed table with `i = j` are zero. -/
theorem observedTable_self (x : AdjMatrix g) (i : Fin g) (k : Bool) :
    observedTable x i i k = 0 := by
  simp [observedTable]

/-- The entries of the observed table are nonnegative. -/
theorem observedTable_nonneg (x : AdjMatrix g) (i j : Fin g) (k : Bool) :
    0 ≤ observedTable x i j k := by
  unfold observedTable
  split_ifs <;> simp

/-- The observed margin of `(i, j)` is 1. -/
theorem sum_observedTable {x : AdjMatrix g} {i j : Fin g} (hij : i ≠ j) :
    ∑ k, observedTable x i j k = 1 := by
  rw [Fintype.sum_bool, observedTable_true, observedTable_false, ite_eq_right hij]
  ring

/-- A cycle of the second algorithm fits the three margins in turn. -/
theorem threeWay_tieCycle (x : AdjMatrix g) (t : TieTables g) {i j : Fin g} (hij : i ≠ j)
    (k : Bool) : (tieCycle x t).threeWay i j k = fitPairs (observedTable x)
      (fitColumns (observedTable x) (fitRows (observedTable x) t.threeWay)) i j k := by
  have h1 : ∀ i, ∑ j, observedTable x i j true = outDegree x i := fun i ↦ by
    simp only [observedTable_true, outDegree, Nat.cast_sum]
  have h2 : ∀ i, ∑ j, observedTable x i j false = g - 1 - outDegree x i := fun i ↦ by
    simp [observedTable_false, outDegree, sum_sub_distrib]
  have h3 : ∀ j, ∑ i, observedTable x i j true = inDegree x j := fun j ↦ by
    simp only [observedTable_true, inDegree, Nat.cast_sum]
  have h4 : ∀ j, ∑ i, observedTable x i j false = g - 1 - inDegree x j := fun j ↦ by
    simp [observedTable_false, inDegree, sum_sub_distrib]
  cases k <;> simp only [fitPairs, sum_observedTable hij, fitColumns, fitRows, h1, h2, h3, h4,
    Fintype.sum_bool, TieTables.threeWay, Bool.cond_true, Bool.cond_false, tieCycle, mul_one_div]

/-! ### The three steps as generalized iterative scaling -/

/-- The cells of the three-way table: an ordered pair of distinct nodes and the value of `X_ij`. -/
abbrev TieCell (g : ℕ) : Type := {e : Fin g × Fin g // e.1 ≠ e.2} × Bool

/-- The cells of a three-way table. -/
def tieCells (f : Fin g → Fin g → Bool → ℝ) (c : TieCell g) : ℝ := f c.1.1.1 c.1.1.2 c.2

/-- The three-way table with the cells `u`. -/
def ofTieCells (u : TieCell g → ℝ) (i j : Fin g) (k : Bool) : ℝ :=
  if h : i ≠ j then u (⟨(i, j), h⟩, k) else 0

/-- The entries of `ofTieCells u` with `i = j` are zero. -/
theorem ofTieCells_self (u : TieCell g → ℝ) (i : Fin g) (k : Bool) : ofTieCells u i i k = 0 := by
  simp [ofTieCells]

/-- The three-way table `ofTieCells u` has the cells `u`. -/
theorem tieCells_ofTieCells (u : TieCell g → ℝ) : tieCells (ofTieCells u) = u :=
  funext fun c ↦ dite_eq_left c.1.2

/-- The constraint that the cell `(i, j, k)` has in the row step, the column step and the
normalizing step. -/
def tieConstraint (a : Fin 3) (i j : Fin g) (k : Bool) : (Fin g × Bool) ⊕ Fin g × Fin g :=
  ![.inl (i, k), .inl (j, k), .inr (i, j)] a

/-- The constraint of a cell, as two equal halves. -/
def tieHalves (a : Fin 3) (c : TieCell g) :
    ((Fin g × Bool) ⊕ Fin g × Fin g) × ((Fin g × Bool) ⊕ Fin g × Fin g) :=
  (tieConstraint a c.1.1.1 c.1.1.2 c.2, tieConstraint a c.1.1.1 c.1.1.2 c.2)

/-- The value of a constraint. -/
noncomputable def tieValue (a : Fin 3) (r : (Fin g × Bool) ⊕ Fin g × Fin g)
    (u : TieCell g → ℝ) : ℝ :=
  ∑ c, halfCoef (tieHalves a) r c * u c

/-- The value of a constraint as a sum over the three-way table. -/
theorem tieValue_cells (a : Fin 3) (r : (Fin g × Bool) ⊕ Fin g × Fin g)
    {f : Fin g → Fin g → Bool → ℝ} (hf : ∀ i k, f i i k = 0) :
    tieValue a r (tieCells f) =
      ∑ i, ∑ j, ∑ k, if r = tieConstraint a i j k then f i j k else 0 := by
  have h1 : ∀ c : TieCell g, halfCoef (tieHalves a) r c * tieCells f c =
      if r = tieConstraint a c.1.1.1 c.1.1.2 c.2 then f c.1.1.1 c.1.1.2 c.2 else 0 := by
    intro c
    by_cases h : r = tieConstraint a c.1.1.1 c.1.1.2 c.2 <;>
      simp [halfCoef, tieHalves, tieCells, h]
  rw [tieValue, sum_congr rfl fun c _ ↦ h1 c, Fintype.sum_prod_type]
  rw [← sum_subtype (univ.filter fun e : Fin g × Fin g ↦ e.1 ≠ e.2) (by simp)
    fun e : Fin g × Fin g ↦ ∑ k, if r = tieConstraint a e.1 e.2 k then f e.1 e.2 k else 0,
    sum_filter_of_ne, Fintype.sum_prod_type]
  rintro ⟨i, j⟩ - h h'
  obtain rfl : i = j := h'
  simp [hf] at h

/-- The constraints of the row step are the margins of `(i, k)`. -/
theorem tieValue_row {f : Fin g → Fin g → Bool → ℝ} (hf : ∀ i k, f i i k = 0) (i : Fin g)
    (k : Bool) : tieValue 0 (.inl (i, k)) (tieCells f) = ∑ j, f i j k := by
  rw [tieValue_cells _ _ hf]
  simp only [tieConstraint, Matrix.cons_val_zero, Sum.inl.injEq, Prod.mk.injEq, ite_and]
  rw [Fintype.sum_eq_single i fun i' hi' ↦ by simp [hi'.symm]]
  simp

/-- The constraints of the column step are the margins of `(j, k)`. -/
theorem tieValue_column {f : Fin g → Fin g → Bool → ℝ} (hf : ∀ i k, f i i k = 0) (j : Fin g)
    (k : Bool) : tieValue 1 (.inl (j, k)) (tieCells f) = ∑ i, f i j k := by
  rw [tieValue_cells _ _ hf]
  simp only [tieConstraint, Matrix.cons_val_one, Matrix.cons_val_zero, Sum.inl.injEq,
    Prod.mk.injEq, ite_and]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single j fun j' hj' ↦ by simp [hj'.symm]]
  simp

/-- The constraints of the normalizing step are the margins of `(i, j)`. -/
theorem tieValue_pair {f : Fin g → Fin g → Bool → ℝ} (hf : ∀ i k, f i i k = 0) (i j : Fin g) :
    tieValue 2 (.inr (i, j)) (tieCells f) = ∑ k, f i j k := by
  rw [tieValue_cells _ _ hf]
  simp only [tieConstraint, Matrix.cons_val, Sum.inr.injEq, Prod.mk.injEq, ite_and]
  rw [Fintype.sum_eq_single i fun i' hi' ↦ by simp [hi'.symm],
    Fintype.sum_eq_single j fun j' hj' ↦ by simp [hj'.symm]]
  simp

/-- The step for the constraints `a` on the three-way tables. -/
theorem step_tieCells (a : Fin 3) (N f : Fin g → Fin g → Bool → ℝ) (c : TieCell g) :
    GeneralizedIterativeScaling.step (halfCoef (tieHalves a)) (fun u r ↦ tieValue a r u)
      (tieCells N) (tieCells f) c = tieCells f c *
        (tieValue a (tieConstraint a c.1.1.1 c.1.1.2 c.2) (tieCells N) /
          tieValue a (tieConstraint a c.1.1.1 c.1.1.2 c.2) (tieCells f)) := by
  rw [GeneralizedIterativeScaling.step]
  congr 1
  exact prod_rpow_halfCoef_self (tieHalves a)
    (fun r ↦ tieValue a r (tieCells N) / tieValue a r (tieCells f)) rfl

/-- A cycle of proportional fitting is a cycle of generalized iterative scaling on the cells. -/
theorem tieCells_fit {N f : Fin g → Fin g → Bool → ℝ} (hN : ∀ i k, N i i k = 0)
    (hf : ∀ i k, f i i k = 0) :
    tieCells (fitPairs N (fitColumns N (fitRows N f))) = GeneralizedIterativeScaling.cycle
      (fun a : Fin 3 ↦ halfCoef (tieHalves a)) (fun a u r ↦ tieValue a r u) (tieCells N)
      (tieCells f) := by
  have h1 : ∀ i k, fitRows N f i i k = 0 := fun i k ↦ by simp [fitRows, hf]
  have h2 : ∀ i k, fitColumns N (fitRows N f) i i k = 0 := fun i k ↦ by simp [fitColumns, h1]
  have e1 : tieCells (fitRows N f) = GeneralizedIterativeScaling.step
      (halfCoef (tieHalves 0)) (fun u r ↦ tieValue 0 r u) (tieCells N) (tieCells f) := by
    funext c
    rw [step_tieCells]
    change _ = _ * (tieValue 0 (.inl (c.1.1.1, c.2)) _ / tieValue 0 (.inl (c.1.1.1, c.2)) _)
    rw [tieValue_row hN, tieValue_row hf]
    rfl
  have e2 : tieCells (fitColumns N (fitRows N f)) = GeneralizedIterativeScaling.step
      (halfCoef (tieHalves 1)) (fun u r ↦ tieValue 1 r u) (tieCells N)
        (tieCells (fitRows N f)) := by
    funext c
    rw [step_tieCells]
    change _ = _ * (tieValue 1 (.inl (c.1.1.2, c.2)) _ / tieValue 1 (.inl (c.1.1.2, c.2)) _)
    rw [tieValue_column hN, tieValue_column h1]
    rfl
  have e3 : tieCells (fitPairs N (fitColumns N (fitRows N f))) = GeneralizedIterativeScaling.step
      (halfCoef (tieHalves 2)) (fun u r ↦ tieValue 2 r u) (tieCells N)
        (tieCells (fitColumns N (fitRows N f))) := by
    funext c
    rw [step_tieCells]
    change _ = _ * (tieValue 2 (.inr (c.1.1.1, c.1.1.2)) _ / tieValue 2 (.inr (c.1.1.1, c.1.1.2)) _)
    rw [tieValue_pair hN, tieValue_pair h2]
    rfl
  rw [e3, e2, e1]
  rfl

/-- The iterates of the second algorithm on the cells. -/
theorem tieCells_iterate (x : AdjMatrix g) {t : TieTables g} (ht : ∀ i, t.p i i = 0 ∧ t.q i i = 0)
    (n : ℕ) : (∀ i, ((tieCycle x)^[n] t).p i i = 0 ∧ ((tieCycle x)^[n] t).q i i = 0) ∧
      tieCells ((tieCycle x)^[n] t).threeWay = (GeneralizedIterativeScaling.cycle
        (fun a : Fin 3 ↦ halfCoef (tieHalves a)) (fun a u r ↦ tieValue a r u)
        (tieCells (observedTable x)))^[n] (tieCells t.threeWay) := by
  induction n with
  | zero => exact ⟨ht, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2,
      ← tieCells_fit (observedTable_self x) (f := ((tieCycle x)^[n] t).threeWay)
        fun i k ↦ by cases k <;> simp [TieTables.threeWay, ih.1 i]]
    refine ⟨fun i ↦ by simp [tieCycle, ih.1 i], funext fun c ↦ ?_⟩
    exact threeWay_tieCycle x _ c.1.2 c.2

/-! ### The submodel `ρ = 0` -/

/-- Eqs. (42) and (43) for the parameters `π` with `ρ = 0`. -/
theorem tables_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    let p : Fin g → Fin g → ℝ := fun i j ↦
      Real.exp (π.θ + π.α i + π.β j) / (1 + Real.exp (π.θ + π.α i + π.β j))
    let q : Fin g → Fin g → ℝ := fun i j ↦ 1 / (1 + Real.exp (π.θ + π.α i + π.β j))
    (tables π).m i j = p i j * p j i ∧ (tables π).a i j = p i j * q j i ∧
      (tables π).n i j = q i j * q j i := by
  have h1 : Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j) =
      Real.exp (π.θ + π.α i + π.β j) * Real.exp (π.θ + π.α j + π.β i) := by
    rw [← Real.exp_add, hπ]
    ring_nf
  have h2 : kappa π i j = (1 + Real.exp (π.θ + π.α i + π.β j)) *
      (1 + Real.exp (π.θ + π.α j + π.β i)) := by
    rw [kappa, h1]
    ring
  simp only [tables, ite_eq_right hij, h1, h2, div_mul_div_comm, mul_one, and_self]

/-- `p_ij` and `q_ij` for the parameters `π` with `ρ = 0`. -/
theorem ties_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j + (tables π).a i j =
        Real.exp (π.θ + π.α i + π.β j) / (1 + Real.exp (π.θ + π.α i + π.β j)) ∧
      (tables π).n i j + (tables π).a j i = 1 / (1 + Real.exp (π.θ + π.α i + π.β j)) := by
  obtain ⟨h1, h2, h3⟩ := tables_of_rho_eq_zero hπ hij
  obtain ⟨-, h4, -⟩ := tables_of_rho_eq_zero hπ hij.symm
  have h5 : 0 < 1 + Real.exp (π.θ + π.α i + π.β j) := by positivity
  have h6 : 0 < 1 + Real.exp (π.θ + π.α j + π.β i) := by positivity
  rw [h1, h2, h3, h4]
  constructor
  · field_simp
    ring
  · field_simp

/-- `p_ij = m_ij + a_ij = P(X_ij = 1)` and `q_ij = 1 - p_ij = P(X_ij = 0)`, Eqs. (42) and (43)
(`holland1981:eq:42`), with zero diagonals. -/
def tiesOf (t : Tables g) : TieTables g where
  p i j := t.m i j + t.a i j
  q i j := t.n i j + t.a j i

/-- `p_ij + q_ij = 1`. -/
theorem IsDyadLaw.sum_ties {t : Tables g} (ht : IsDyadLaw t) {i j : Fin g} (hij : i ≠ j) :
    (tiesOf t).p i j + (tiesOf t).q i j = 1 := by
  rw [← ht.sum_eq_one i j hij]
  simp only [tiesOf]
  ring

/-- The arrays of the parameters `π` with `ρ = 0` in terms of `p_ij` and `q_ij`. -/
theorem tables_eq_ties {π : Params g} (hπ : π.ρ = 0) (i j : Fin g) :
    (tables π).m i j = (tiesOf (tables π)).p i j * (tiesOf (tables π)).p j i ∧
      (tables π).a i j = (tiesOf (tables π)).p i j * (tiesOf (tables π)).q j i ∧
      (tables π).n i j = (tiesOf (tables π)).q i j * (tiesOf (tables π)).q j i := by
  by_cases hij : i = j
  · subst hij
    simp [tiesOf, tables]
  · obtain ⟨h1, h2⟩ := ties_of_rho_eq_zero hπ hij
    obtain ⟨h3, h4⟩ := ties_of_rho_eq_zero hπ (Ne.symm hij)
    simp only [tiesOf, h1, h2, h3, h4]
    exact tables_of_rho_eq_zero hπ hij

/-- The second algorithm converges from every start in the submodel `ρ = 0`. The limit is given by
arrays `t` that have the observed degrees and are a limit of members of the submodel. -/
theorem exists_tendsto_tieCycle (x : AdjMatrix g) {π₀ : Params g} (hπ₀ : π₀.ρ = 0) :
    ∃ (t : Tables g) (π : ℕ → Params g), IsLimitOf True False π t ∧ HasMargins x True False t ∧
      ∀ i j, Tendsto (fun n ↦ ((tieCycle x)^[n] (tiesOf (tables π₀))).p i j) atTop
          (𝓝 ((tiesOf t).p i j)) ∧
        Tendsto (fun n ↦ ((tieCycle x)^[n] (tiesOf (tables π₀))).q i j) atTop
          (𝓝 ((tiesOf t).q i j)) := by
  have hdiag : ∀ {t : Tables g}, IsDyadLaw t →
      ∀ i, (tiesOf t).p i i = 0 ∧ (tiesOf t).q i i = 0 := by
    intro t ht i
    simp [tiesOf, ht.diag]
  have hdiag' : ∀ {t : Tables g}, IsDyadLaw t → ∀ i k, (tiesOf t).threeWay i i k = 0 := by
    intro t ht i k
    cases k <;> simp [TieTables.threeWay, hdiag ht]
  have h₀ := isDyadLaw_tables π₀
  have hsum : ∀ {t : Tables g}, IsDyadLaw t → ∀ r : (Fin g × Bool) ⊕ Fin g × Fin g,
      tieValue 2 r (tieCells (tiesOf t).threeWay) = tieValue 2 r (tieCells (observedTable x)) := by
    intro t ht r
    rcases r with r | ⟨i, j⟩
    · rw [tieValue_cells _ _ (hdiag' ht), tieValue_cells _ _ (observedTable_self x)]
      simp [tieConstraint]
    · rw [tieValue_pair (hdiag' ht), tieValue_pair (observedTable_self x)]
      by_cases hij : i = j
      · subst hij
        simp [hdiag' ht, observedTable_self]
      · rw [sum_observedTable hij, Fintype.sum_bool]
        exact ht.sum_ties hij
  have htotal : ∀ (a : Fin 3) (u : TieCell g → ℝ), ∑ r, tieValue a r u = ∑ c, u c := by
    intro a u
    simp only [tieValue]
    rw [sum_comm]
    simp only [← sum_mul, sum_halfCoef, one_mul]
  have hscheme : GeneralizedIterativeScaling.IsScheme (fun a : Fin 3 ↦ halfCoef (tieHalves a))
      (fun a u r ↦ tieValue a r u) (tieCells (observedTable x)) 2 :=
    { nonneg := fun _ _ _ ↦ halfCoef_nonneg _ _ _
      sum_eq_one := fun _ _ ↦ sum_halfCoef _ _
      solution_nonneg := fun _ ↦ observedTable_nonneg _ _ _ _
      le_denominator := fun _ _ _ _ _ ↦ le_rfl
      sum_denominator_le := fun a u _ hu ↦ (htotal a u).trans_le hu
      denominator_eq := fun _ _ ↦ rfl }
  have hpos : ∀ c, 0 < tieCells (tiesOf (tables π₀)).threeWay c := by
    rintro ⟨⟨⟨i, j⟩, hij⟩, k⟩
    have h1 := tables_pos π₀ hij
    have h2 := tables_pos π₀ (Ne.symm hij)
    cases k
    exacts [add_pos h1.2.2 h2.2.1, add_pos h1.1 h1.2.1]
  obtain ⟨u, hu₀, hu, hlim, p, -, hpu, hnorm, hC⟩ := exists_tendsto_halfCoef tieHalves id
    (d := fun a u r ↦ tieValue a r u) hscheme hpos
    (by rw [← htotal 2, ← htotal 2, sum_congr rfl fun r _ ↦ hsum h₀ r]) (hsum h₀)
  choose C _ hC using hC
  -- The members of the family of the start belong to the submodel.
  let π : ℕ → Params g := fun n ↦
    { ρ := 0
      θ := π₀.θ
      α := fun i ↦ π₀.α i + (C n 0 (.inl (i, true)) - C n 0 (.inl (i, false)))
      β := fun j ↦ π₀.β j + (C n 1 (.inl (j, true)) - C n 1 (.inl (j, false))) }
  have hp : ∀ n, tieCells (tiesOf (tables (π n))).threeWay = p n := by
    intro n
    funext ⟨⟨⟨i, j⟩, hij⟩, k⟩
    replace hij : i ≠ j := hij
    obtain ⟨h1, h2⟩ := ties_of_rho_eq_zero (π := π n) rfl hij
    obtain ⟨h3, h4⟩ := ties_of_rho_eq_zero hπ₀ hij
    have h5 : p n (⟨(i, j), hij⟩, true) + p n (⟨(i, j), hij⟩, false) = 1 := by
      have h6 := hnorm n (.inr (i, j))
      change tieValue 2 _ _ = tieValue 2 _ _ at h6
      rw [← tieCells_ofTieCells (p n), tieValue_pair (ofTieCells_self _),
        tieValue_pair (observedTable_self x), sum_observedTable hij, Fintype.sum_bool] at h6
      simpa only [ofTieCells, dite_eq_left hij] using h6
    have h6 : p n (⟨(i, j), hij⟩, true) = Real.exp ((π n).θ + (π n).α i + (π n).β j) *
        p n (⟨(i, j), hij⟩, false) := by
      rw [hC n, hC n]
      simp only [tieCells, TieTables.threeWay, Bool.cond_true, Bool.cond_false, tiesOf, h3, h4,
        tieHalves, tieConstraint, Fin.sum_univ_three, Matrix.cons_val, add_self_div_two,
        div_mul_eq_mul_div, mul_div_assoc', ← Real.exp_add, one_mul]
      congr 2
      simp only [π]
      ring
    have h7 : 0 < 1 + Real.exp ((π n).θ + (π n).α i + (π n).β j) := by positivity
    have h8 : p n (⟨(i, j), hij⟩, false) =
        1 / (1 + Real.exp ((π n).θ + (π n).α i + (π n).β j)) := by
      rw [eq_div_iff h7.ne']
      linear_combination h5 - h6
    cases k
    · exact h2.trans h8.symm
    · refine h1.trans ?_
      change _ = p n (⟨(i, j), hij⟩, true)
      rw [h6, h8, mul_one_div]
  -- The limit.
  let F := ofTieCells u
  have hF : ∀ i j k,
      Tendsto (fun n ↦ (tiesOf (tables (π n))).threeWay i j k) atTop (𝓝 (F i j k)) := by
    intro i j k
    by_cases hij : i = j
    · subst hij
      simp only [hdiag' (isDyadLaw_tables _), F, ofTieCells_self, tendsto_const_nhds]
    · have h1 := tendsto_pi_nhds.1 hpu (⟨(i, j), hij⟩, k)
      simp only [← hp] at h1
      simp only [F, ofTieCells, dite_eq_left hij]
      exact h1
  have hFsum : ∀ i j, i ≠ j → F i j true + F i j false = 1 := by
    intro i j hij
    have h1 := hu 2 (.inr (i, j))
    change tieValue 2 _ _ = tieValue 2 _ _ at h1
    rwa [← tieCells_ofTieCells u, tieValue_pair (ofTieCells_self _),
      tieValue_pair (observedTable_self x), sum_observedTable hij, Fintype.sum_bool] at h1
  let t : Tables g :=
    { m := fun i j ↦ F i j true * F j i true
      a := fun i j ↦ F i j true * F j i false
      n := fun i j ↦ F i j false * F j i false }
  have ht : ∀ i j, (tiesOf t).p i j = F i j true ∧ (tiesOf t).q i j = F i j false := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [tiesOf, t, F, ofTieCells_self]
    · have h1 := hFsum j i (Ne.symm hij)
      simp only [tiesOf, t]
      constructor
      · rw [← mul_add, h1, mul_one]
      · rw [mul_comm (F j i true), ← mul_add, add_comm, h1, mul_one]
  refine ⟨t, π, ⟨fun n ↦ ⟨fun h ↦ absurd trivial h, fun _ ↦ rfl⟩, fun i j ↦ ?_⟩, ⟨fun i ↦ ?_,
    fun _ j ↦ ?_, fun h ↦ h.elim⟩, fun i j ↦ ?_⟩
  · simp only [fun n ↦ (tables_eq_ties (π := π n) rfl i j).1,
      fun n ↦ (tables_eq_ties (π := π n) rfl i j).2.1,
      fun n ↦ (tables_eq_ties (π := π n) rfl i j).2.2]
    exact ⟨(hF i j true).mul (hF j i true), (hF i j true).mul (hF j i false),
      (hF i j false).mul (hF j i false)⟩
  · have h1 := hu 0 (.inl (i, true))
    change tieValue 0 _ _ = tieValue 0 _ _ at h1
    rw [← tieCells_ofTieCells u, tieValue_row (ofTieCells_self _),
      tieValue_row (observedTable_self x)] at h1
    simp only [observedTable_true] at h1
    rw [outDegree, Nat.cast_sum, ← h1]
    exact sum_congr rfl fun j _ ↦ (ht i j).1.symm
  · have h1 := hu 1 (.inl (j, true))
    change tieValue 1 _ _ = tieValue 1 _ _ at h1
    rw [← tieCells_ofTieCells u, tieValue_column (ofTieCells_self _),
      tieValue_column (observedTable_self x)] at h1
    simp only [observedTable_true] at h1
    rw [inDegree, Nat.cast_sum, ← h1]
    exact sum_congr rfl fun i _ ↦ (ht i j).1.symm
  · have h1 := tieCells_iterate x (hdiag h₀)
    have h2 : ∀ k, Tendsto (fun n ↦ ((tieCycle x)^[n] (tiesOf (tables π₀))).threeWay i j k) atTop
        (𝓝 (F i j k)) := by
      intro k
      by_cases hij : i = j
      · subst hij
        have h3 : ∀ n, ((tieCycle x)^[n] (tiesOf (tables π₀))).threeWay i i k = 0 := fun n ↦ by
          cases k <;> simp [TieTables.threeWay, (h1 n).1 i]
        simp only [h3, F, ofTieCells_self, tendsto_const_nhds]
      · have h3 := tendsto_pi_nhds.1 hlim (⟨(i, j), hij⟩, k)
        have h4 : ∀ n, _ = _ := fun n ↦ congrFun (h1 n).2 (⟨(i, j), hij⟩, k)
        simp only [F, ofTieCells, dite_eq_left hij]
        exact h3.congr fun n ↦ (h4 n).symm
    rw [(ht i j).1, (ht i j).2]
    exact ⟨h2 true, h2 false⟩

end Holland1981
