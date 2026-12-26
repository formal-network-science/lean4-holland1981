module

public import Holland1981.IterativeScaling.Steps
import Holland1981.P1

/-! # The limits of the algorithms on the arrays

The members of the log-linear family of the start `tables π₀` that are normalized are arrays of
Eqs. (22)–(24): the row step changes `θ` and the `α_i`, the column step `θ` and the `β_j`, the
mutual step `ρ`. So the iterates converge to a limit of members of the family of the start. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology GeneralizedIterativeScaling

variable {g k : ℕ}

/-- The parameters of the submodels of Section 3.1 without the constraint `α_+ = β_+ = 0`: the `β_j`
are zero unless `B` holds, and `ρ` is zero unless `R` holds. -/
def submodel (g : ℕ) (B R : Prop) : Set (Params g) :=
  {π | (¬B → ∀ j, π.β j = 0) ∧ (¬R → π.ρ = 0)}

/-- The arrays `t` have the values of the sufficient statistics that belong to the submodel. -/
structure HasMargins (x : AdjMatrix g) (B R : Prop) (t : Tables g) : Prop where
  outDegree_eq : ∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)
  inDegree_eq : B → ∀ j, inDegree x j = ∑ i, (t.m i j + t.a i j)
  mutuals_eq : R → (mutuals x : ℝ) = ∑ i, ∑ j with i < j, t.m i j

/-- The parameters with `α_+ = β_+ = 0` and the same arrays. -/
noncomputable def Params.centered (π : Params g) : Params g where
  ρ := π.ρ
  θ := π.θ + (∑ i, π.α i) / g + (∑ j, π.β j) / g
  α i := π.α i - (∑ i, π.α i) / g
  β j := π.β j - (∑ j, π.β j) / g

/-- The constraint `α_+ = β_+ = 0` does not restrict the arrays. -/
theorem tables_centered (π : Params g) : tables π.centered = tables π :=
  tables_congr rfl fun i j _ ↦ by simp only [Params.centered]; ring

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

/-- The parameters `π.centered` belong to the submodels of `π`. -/
theorem centered_mem_submodel {B R : Prop} {π : Params g} (h : π ∈ submodel g B R) :
    π.centered ∈ submodel g B R := by
  refine ⟨fun hB j ↦ ?_, h.2⟩
  simp [Params.centered, h.1 hB]

/-! ### The log-linear family of the start -/

/-- The parameters to which the parameters `C` of the four sets of constraints move `π`. -/
noncomputable def Params.move (π : Params g) (C : ScalingStep → Constraint g → ℝ) : Params g where
  ρ := π.ρ + (C .mutual (.inr (.inl true)) - C .mutual (.inr (.inl false)))
  θ := π.θ - C .row (.inl none) / 2 - C .column (.inl none) / 2
  α i := π.α i + C .row (.inl (some i)) / 2
  β j := π.β j + C .column (.inl (some j)) / 2

/-- A sum over the four steps. -/
theorem sum_scalingStep (f : ScalingStep → ℝ) :
    ∑ a, f a = f .row + f .column + f .mutual + f .normalizing := by
  rw [show (univ : Finset ScalingStep) = {.row, .column, .mutual, .normalizing} from rfl]
  simp [add_assoc]

/-- A normalized member of the log-linear family of `tables π` is the array of the parameters
`π.move C`. -/
theorem cells_tables_move (π : Params g) (C : ScalingStep → Constraint g → ℝ) {p : Cell g → ℝ}
    (hp : ∀ c, p c = (tables π).cells c * Real.exp
      (∑ a : ScalingStep, (C a (a.cellHalves c).1 + C a (a.cellHalves c).2) / 2))
    (hnorm : ∀ i j, i ≠ j → ScalingStep.normalizing.value (.inr (.inr (i, j))) p = 1 / 2) :
    (tables (π.move C)).cells = p := by
  -- The factor of the null dyads.
  let S : Fin g → Fin g → ℝ := fun i j ↦ C .row (.inl none) + C .column (.inl none) +
    C .mutual (.inr (.inl false)) +
      (C .normalizing (.inr (.inr (i, j))) + C .normalizing (.inr (.inr (j, i)))) / 2
  have hS : ∀ i j, S i j = S j i := fun i j ↦ by simp only [S]; ring
  have hκ := kappa_pos π
  let L : Fin g → Fin g → ℝ := fun i j ↦ Real.exp (S i j) / kappa π i j
  have hL : ∀ i j, L i j = L j i := fun i j ↦ by simp only [L, hS i j, kappa_comm π i j]
  -- The member of the family is `L i j` times the exponentials of Eqs. (22)–(24).
  let q : Tables g :=
    { m := fun i j ↦ if i = j then 0 else L i j * Real.exp ((π.move C).ρ + 2 * (π.move C).θ +
        (π.move C).α i + (π.move C).α j + (π.move C).β i + (π.move C).β j)
      a := fun i j ↦ if i = j then 0 else
        L i j * Real.exp ((π.move C).θ + (π.move C).α i + (π.move C).β j)
      n := fun i j ↦ if i = j then 0 else L i j }
  have hq : p = q.cells := by
    funext ⟨⟨⟨i, j⟩, hij⟩, c⟩
    replace hij : i ≠ j := hij
    rw [hp]
    simp only [sum_scalingStep]
    cases c <;> simp only [Tables.cells, Tables.get, tables, q, ite_eq_right hij, L,
      ScalingStep.cellHalves, ScalingStep.halves, mul_assoc, div_mul_eq_mul_div, ← Real.exp_add,
      one_mul] <;> congr 3 <;> simp only [S, Params.move] <;> ring
  have hqs : q.IsSymm := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ by simp only [q, hL i j, eq_comm (a := i)], fun i ↦ by simp [q]⟩
    simp only [q, hL i j, eq_comm (a := i)]
    congr 3
    ring
  have hLκ : ∀ i j, i ≠ j → L i j = 1 / kappa (π.move C) i j := by
    intro i j hij
    have h1 := hnorm i j hij
    rw [hq, ScalingStep.value_normalizing hqs] at h1
    simp only [q, ite_eq_right hij, ite_eq_right hij.symm, hL j i] at h1
    rw [eq_div_iff (kappa_pos _ i j).ne', kappa]
    linarith
  rw [hq]
  congr 1
  ext i j <;> simp only [tables, q] <;> split_ifs with hij
  · rfl
  · rw [hLκ i j hij]; ring
  · rfl
  · rw [hLκ i j hij]; ring
  · rfl
  · rw [hLκ i j hij]

/-! ### Convergence -/

/-- The arrays of Eqs. (22)–(24) are possible starts of the algorithms. -/
theorem ScalingStep.isState_tables (x : AdjMatrix g) (π : Params g) :
    ScalingStep.IsState x (tables π) :=
  ⟨(isDyadLaw_tables π).isSymm, Tables.cells_nonneg (isDyadLaw_tables π).nonneg,
    by rw [(isDyadLaw_tables π).sum_cells, (isDyadLaw_observed x).sum_cells]⟩

/-- The cells of the arrays of Eqs. (22)–(24) are positive. -/
theorem cells_tables_pos (π : Params g) (c : Cell g) : 0 < (tables π).cells c := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, c⟩ := c
  refine mul_pos c.base_pos ?_
  cases c
  exacts [(tables_pos π hij).1, (tables_pos π hij).2.1, (tables_pos π hij).2.2]

/-- The normalizing constraints have the same values for all the arrays that satisfy Eq. (12). -/
theorem IsDyadLaw.value_normalizing_eq {t t' : Tables g} (ht : IsDyadLaw t) (ht' : IsDyadLaw t')
    (r : Constraint g) :
    ScalingStep.normalizing.value r t.cells = ScalingStep.normalizing.value r t'.cells := by
  rcases r with r | r | ⟨i, j⟩
  · simp [ScalingStep.value_cells, ht.isSymm, ht'.isSymm, ScalingStep.halves]
  · simp [ScalingStep.value_cells, ht.isSymm, ht'.isSymm, ScalingStep.halves]
  · rw [ScalingStep.value_normalizing ht.isSymm, ScalingStep.value_normalizing ht'.isSymm]
    by_cases hij : i = j
    · subst hij
      simp [ht.diag, ht'.diag]
    · rw [ht.sum_eq_one i j hij, ht'.sum_eq_one i j hij]

/-- The algorithm with the steps `s 0, s 1, …`, among them the row step and the normalizing step,
converges from every start in the submodel that the steps preserve. The limit has the values of the
statistics of the submodel, and is a limit of members of the submodel. -/
theorem exists_tendsto_cycleOf (x : AdjMatrix g) (s : Fin k → ScalingStep) {m₀ : Fin k}
    (hm₀ : s m₀ = .normalizing) (hrow : .row ∈ Set.range s) {π₀ : Params g}
    (hπ₀ : π₀ ∈ submodel g (.column ∈ Set.range s) (.mutual ∈ Set.range s)) :
    ∃ t : Tables g, IsDyadLaw t ∧
      HasMargins x (.column ∈ Set.range s) (.mutual ∈ Set.range s) t ∧
      (∀ i j, Tendsto (fun n ↦ ((ScalingStep.cycleOf x s)^[n] (tables π₀)).m i j) atTop
          (𝓝 (t.m i j)) ∧
        Tendsto (fun n ↦ ((ScalingStep.cycleOf x s)^[n] (tables π₀)).a i j) atTop (𝓝 (t.a i j)) ∧
        Tendsto (fun n ↦ ((ScalingStep.cycleOf x s)^[n] (tables π₀)).n i j) atTop
          (𝓝 (t.n i j))) ∧
      ∃ π : ℕ → Params g,
        (∀ n, π n ∈ submodel g (.column ∈ Set.range s) (.mutual ∈ Set.range s)) ∧
        ∀ i j, Tendsto (fun n ↦ (tables (π n)).m i j) atTop (𝓝 (t.m i j)) ∧
          Tendsto (fun n ↦ (tables (π n)).a i j) atTop (𝓝 (t.a i j)) ∧
          Tendsto (fun n ↦ (tables (π n)).n i j) atTop (𝓝 (t.n i j)) := by
  have hx := isDyadLaw_observed x
  have hstate := ScalingStep.isState_tables x π₀
  obtain ⟨u, -, hu, hlim, p, -, hpu, hnorm, hC⟩ := exists_tendsto_halfCoef
    (fun a : ScalingStep ↦ a.cellHalves) s (ScalingStep.isScheme x s hm₀)
    (cells_tables_pos π₀) hstate.sum_le (by
      rw [hm₀]
      exact (isDyadLaw_tables π₀).value_normalizing_eq hx)
  rw [hm₀] at hnorm
  choose C hC₀ hC using hC
  -- The members of the family of the start are arrays of the submodel.
  have hp : ∀ n, (tables (π₀.move (C n))).cells = p n := fun n ↦
    cells_tables_move π₀ (C n) (hC n) fun i j hij ↦ by
      refine (hnorm n _).trans ((hx.value_normalizing_eq hx _).trans ?_)
      rw [ScalingStep.value_normalizing hx.isSymm, hx.sum_eq_one i j hij, mul_one]
  have hsub : ∀ n, π₀.move (C n) ∈
      submodel g (.column ∈ Set.range s) (.mutual ∈ Set.range s) := fun n ↦
    ⟨fun h j ↦ by simp [Params.move, hC₀ n _ h, hπ₀.1 h j],
      fun h ↦ by simp [Params.move, hC₀ n _ h, hπ₀.2 h]⟩
  -- The limit.
  have hus : (ofCells u).IsSymm := by
    have h1 : ∀ c, Tendsto (fun n ↦ (tables (π₀.move (C n))).cells c) atTop (𝓝 (u c)) := by
      simpa only [hp] using tendsto_pi_nhds.1 hpu
    have h2 : ∀ (c : DyadKind) (i j : Fin g) (hij : i ≠ j),
        (∀ n, (tables (π₀.move (C n))).get c i j = (tables (π₀.move (C n))).get c j i) →
        u (⟨(i, j), hij⟩, c) = u (⟨(j, i), hij.symm⟩, c) := fun c i j hij h ↦
      tendsto_nhds_unique (h1 (⟨(i, j), hij⟩, c)) (by
        simpa only [Tables.cells, h] using h1 (⟨(j, i), hij.symm⟩, c))
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ by simp [ofCells]⟩
    · by_cases hij : i = j
      · rw [hij]
      · simp only [ofCells, dite_eq_left hij, dite_eq_left (Ne.symm hij),
          h2 .mutual i j hij fun n ↦ (isDyadLaw_tables _).m_comm i j]
    · by_cases hij : i = j
      · rw [hij]
      · simp only [ofCells, dite_eq_left hij, dite_eq_left (Ne.symm hij),
          h2 .null i j hij fun n ↦ (isDyadLaw_tables _).n_comm i j]
  have htables := (tendsto_cells_iff (T := fun n ↦ tables (π₀.move (C n)))
    (fun n ↦ (isDyadLaw_tables _).isSymm) hus).1 (by simpa only [hp, cells_ofCells] using hpu)
  have ht : IsDyadLaw (ofCells u) := IsDyadLaw.of_tendsto (fun n ↦ isDyadLaw_tables _) htables
  -- The values of the statistics.
  have hvalue : ∀ a ∈ Set.range s, ∀ r,
      a.value r (ofCells u).cells = a.value r (observed x).cells := by
    rintro _ ⟨m, rfl⟩ r
    rw [cells_ofCells]
    exact hu m r
  have hmargins : HasMargins x (.column ∈ Set.range s) (.mutual ∈ Set.range s) (ofCells u) := by
    refine ⟨fun i ↦ ?_, fun h j ↦ ?_, fun h ↦ ?_⟩
    · have h1 := hvalue _ hrow (.inl (some i))
      rw [ScalingStep.value_row_some hus, ScalingStep.value_row_some hx.isSymm,
        sum_observed_row] at h1
      linarith
    · have h1 := hvalue _ h (.inl (some j))
      rw [ScalingStep.value_column_some hus, ScalingStep.value_column_some hx.isSymm,
        sum_observed_column] at h1
      linarith
    · have h1 := hvalue _ h (.inr (.inl true))
      rw [ScalingStep.value_mutual_true hus, ScalingStep.value_mutual_true hx.isSymm,
        half_sum_observed_mutual] at h1
      rw [sum_lt_eq_half hus.m_comm fun i ↦ (hus.diag i).1, h1]
  refine ⟨ofCells u, ht, hmargins, ?_, fun n ↦ π₀.move (C n), hsub, htables⟩
  have hiter := ScalingStep.cells_iterate x s hm₀ hstate
  refine (tendsto_cells_iff (fun n ↦ (hiter n).1.isSymm) hus).1 ?_
  simpa only [(hiter _).2, cells_ofCells] using hlim

end Holland1981
