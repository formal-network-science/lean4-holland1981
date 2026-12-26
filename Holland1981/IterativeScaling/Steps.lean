module

public import Holland1981.IterativeScaling.Cells

/-! # The steps of Section 3.1 as steps of generalized iterative scaling

The row, column, mutual and normalizing steps, for symmetric arrays, are steps of generalized
iterative scaling on the cells. In the mutual step, Eq. (39) divides by the number of dyads minus
the total of the mutual cells, which is at least the total of the other cells. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology GeneralizedIterativeScaling

variable {g k : ℕ}

/-! ### The sets of constraints -/

/-- The constraints of the four steps: a node or the remainder, for the row step and the column
step; the mutual dyads and the other dyads, for the mutual step; the ordered pairs of nodes, for the
normalizing step. -/
abbrev Constraint (g : ℕ) : Type := Option (Fin g) ⊕ Bool ⊕ Fin g × Fin g

/-- The steps of the algorithms of Section 3.1. -/
inductive ScalingStep
  | row | column | mutual | normalizing
  deriving DecidableEq, Fintype

namespace ScalingStep

/-- The step on the arrays, Eqs. (31)–(41). -/
noncomputable def apply (x : AdjMatrix g) : ScalingStep → Tables g → Tables g
  | .row => rowStep x
  | .column => columnStep x
  | .mutual => mutualStep x
  | .normalizing => normalizingStep

/-- The two constraints in which a cell has the weight 1/2. -/
def halves : ScalingStep → DyadKind → Fin g → Fin g → Constraint g × Constraint g
  | .row, .mutual, i, j => (.inl (some i), .inl (some j))
  | .row, .asymmetric, i, _ => (.inl (some i), .inl none)
  | .row, .null, _, _ => (.inl none, .inl none)
  | .column, .mutual, i, j => (.inl (some i), .inl (some j))
  | .column, .asymmetric, _, j => (.inl (some j), .inl none)
  | .column, .null, _, _ => (.inl none, .inl none)
  | .mutual, .mutual, _, _ => (.inr (.inl true), .inr (.inl true))
  | .mutual, .asymmetric, _, _ => (.inr (.inl false), .inr (.inl false))
  | .mutual, .null, _, _ => (.inr (.inl false), .inr (.inl false))
  | .normalizing, _, i, j => (.inr (.inr (i, j)), .inr (.inr (j, i)))

/-- The two constraints in which a cell has the weight 1/2. -/
def cellHalves (a : ScalingStep) (c : Cell g) : Constraint g × Constraint g :=
  a.halves c.2 c.1.1.1 c.1.1.2

/-- The value of a constraint. -/
noncomputable def value (a : ScalingStep) (r : Constraint g) (u : Cell g → ℝ) : ℝ :=
  ∑ c, halfCoef a.cellHalves r c * u c

/-- The value of a constraint as a sum over the pairs of nodes. -/
theorem value_cells (a : ScalingStep) (r : Constraint g) {t : Tables g} (ht : t.IsSymm) :
    a.value r t.cells = ∑ i, ∑ j,
      (((if r = (a.halves .mutual i j).1 then 1 else 0) +
          if r = (a.halves .mutual i j).2 then 1 else 0) / 2 * (t.m i j / 2) +
        ((if r = (a.halves .asymmetric i j).1 then 1 else 0) +
          if r = (a.halves .asymmetric i j).2 then 1 else 0) / 2 * t.a i j +
        ((if r = (a.halves .null i j).1 then 1 else 0) +
          if r = (a.halves .null i j).2 then 1 else 0) / 2 * (t.n i j / 2)) :=
  sum_cells (fun c i j ↦ ((if r = (a.halves c i j).1 then 1 else 0) +
    if r = (a.halves c i j).2 then 1 else 0) / 2) ht

section Values

variable {t : Tables g} (ht : t.IsSymm)
include ht

/-- The constraint of node `i` in the row step is half of `m_{i+} + a_{i+}`. -/
theorem value_row_some (i : Fin g) :
    row.value (.inl (some i)) t.cells = 1 / 2 * ∑ j, (t.m i j + t.a i j) := by
  have h : ∑ j, t.m j i = ∑ j, t.m i j := sum_congr rfl fun j _ ↦ ht.m_comm j i
  rw [value_cells _ _ ht]
  simp [halves, add_div, add_mul, sum_add_distrib, ite_div, ite_mul, ← mul_sum, ← sum_div, h]
  ring

/-- The remainder in the row step is half of `a_{++} + n_{++}`. -/
theorem value_row_none :
    row.value (.inl none) t.cells = 1 / 2 * ∑ i, ∑ j, (t.a i j + t.n i j) := by
  rw [value_cells _ _ ht]
  simp [halves, sum_add_distrib, ← mul_sum, ← sum_div]
  ring

/-- The constraint of node `j` in the column step is half of `m_{+j} + a_{+j}`. -/
theorem value_column_some (j : Fin g) :
    column.value (.inl (some j)) t.cells = 1 / 2 * ∑ i, (t.m i j + t.a i j) := by
  have h : ∑ i, t.m j i = ∑ i, t.m i j := sum_congr rfl fun i _ ↦ ht.m_comm j i
  rw [value_cells _ _ ht]
  simp [halves, add_div, add_mul, sum_add_distrib, ite_div, ite_mul, ← mul_sum, ← sum_div, h]
  ring

/-- The remainder in the column step is half of `a_{++} + n_{++}`. -/
theorem value_column_none :
    column.value (.inl none) t.cells = 1 / 2 * ∑ i, ∑ j, (t.a i j + t.n i j) := by
  rw [value_cells _ _ ht]
  simp [halves, sum_add_distrib, ← mul_sum, ← sum_div]
  ring

/-- The constraint of the mutual dyads is `m_{++} / 2`. -/
theorem value_mutual_true :
    mutual.value (.inr (.inl true)) t.cells = 1 / 2 * ∑ i, ∑ j, t.m i j := by
  rw [value_cells _ _ ht]
  simp [halves, ← sum_div]
  ring

/-- The constraint of the pair `(i, j)` in the normalizing step is half of `R_ij`, Eq. (41). -/
theorem value_normalizing (i j : Fin g) :
    normalizing.value (.inr (.inr (i, j))) t.cells =
      1 / 2 * (t.m i j + t.a i j + t.a j i + t.n i j) := by
  rw [value_cells _ _ ht]
  simp [halves, add_div, add_mul, sum_add_distrib, ite_div, ite_mul, ite_and, ht.m_comm j i,
    ht.n_comm j i]
  ring

end Values

/-- The constraints have nonnegative values on nonnegative cells. -/
theorem value_nonneg (a : ScalingStep) (r : Constraint g) {u : Cell g → ℝ} (hu : ∀ c, 0 ≤ u c) :
    0 ≤ a.value r u :=
  sum_nonneg fun c _ ↦ mul_nonneg (halfCoef_nonneg _ _ _) (hu c)

/-- The values of the constraints of a step add up to the total. -/
theorem sum_value (a : ScalingStep) (u : Cell g → ℝ) : ∑ r, a.value r u = ∑ c, u c := by
  simp only [value]
  rw [sum_comm]
  simp only [← sum_mul, sum_halfCoef, one_mul]

/-- The mutual dyads and the other dyads are the constraints of the mutual step. -/
theorem value_mutual_add (u : Cell g → ℝ) :
    mutual.value (.inr (.inl true)) u + mutual.value (.inr (.inl false)) u = ∑ c, u c := by
  rw [value, value, ← sum_add_distrib]
  refine sum_congr rfl fun ⟨e, c⟩ _ ↦ ?_
  cases c <;> simp [halfCoef, cellHalves, halves]

/-! ### The denominators -/

/-- The denominators of a step: the current values of the constraints, but for the dyads that are
not mutual, where Eq. (39) takes the number of dyads minus the value for the mutual dyads. -/
noncomputable def denominator (x : AdjMatrix g) (a : ScalingStep) (u : Cell g → ℝ)
    (r : Constraint g) : ℝ :=
  if a = .mutual ∧ r = .inr (.inl false) then
    ∑ c, (observed x).cells c - mutual.value (.inr (.inl true)) u
  else a.value r u

/-- The denominators are at least the values of the constraints. -/
theorem value_le_denominator (x : AdjMatrix g) (a : ScalingStep) {u : Cell g → ℝ}
    (hu : ∑ c, u c ≤ ∑ c, (observed x).cells c) (r : Constraint g) :
    a.value r u ≤ denominator x a u r := by
  unfold denominator
  split_ifs with h
  · rw [h.1, h.2]
    linarith [value_mutual_add u]
  · rfl

/-- The denominators of a step add up to at most the number of dyads. -/
theorem sum_denominator_le (x : AdjMatrix g) (a : ScalingStep) {u : Cell g → ℝ}
    (hu : ∑ c, u c ≤ ∑ c, (observed x).cells c) :
    ∑ r, denominator x a u r ≤ ∑ c, (observed x).cells c := by
  by_cases ha : a = .mutual
  · subst ha
    have h : ∀ r, denominator x .mutual u r = mutual.value r u +
        if r = .inr (.inl false) then ∑ c, (observed x).cells c - ∑ c, u c else 0 := by
      intro r
      unfold denominator
      by_cases hr : r = .inr (.inl false)
      · rw [ite_eq_left ⟨rfl, hr⟩, ite_eq_left hr, hr]
        linarith [value_mutual_add u]
      · rw [ite_eq_right fun h ↦ hr h.2, ite_eq_right hr, add_zero]
    simp only [h, sum_add_distrib, sum_value, sum_ite_eq', mem_univ, ite_true]
    linarith
  · simp only [denominator, ha, false_and, ite_false, sum_value]
    exact hu

/-- The steps `s 0, s 1, …`, one of which normalizes, satisfy the hypotheses of generalized
iterative scaling, for the observed dyads. -/
theorem isScheme (x : AdjMatrix g) (s : Fin k → ScalingStep) {m₀ : Fin k}
    (hm₀ : s m₀ = normalizing) :
    IsScheme (fun m ↦ halfCoef (s m).cellHalves) (fun m ↦ denominator x (s m)) (observed x).cells
      m₀ where
  nonneg m r c := halfCoef_nonneg _ _ _
  sum_eq_one m c := sum_halfCoef _ _
  solution_nonneg := Tables.cells_nonneg (isDyadLaw_observed x).nonneg
  le_denominator m u _ hu r := value_le_denominator x (s m) hu r
  sum_denominator_le m u _ hu := sum_denominator_le x (s m) hu
  denominator_eq u r := by simp [denominator, hm₀, value]

/-! ### The steps on the arrays -/

/-- The ratio by which a constraint multiplies its cells. -/
noncomputable def ratio (x : AdjMatrix g) (a : ScalingStep) (u : Cell g → ℝ) (r : Constraint g) :
    ℝ :=
  a.value r (observed x).cells / denominator x a u r

section Apply

variable {t : Tables g} (ht : t.IsSymm) (x : AdjMatrix g)
include ht

/-- The ratio of node `i` in the row step is `F_i`, Eq. (32). -/
theorem ratio_row_some (i : Fin g) :
    ratio x row t.cells (.inl (some i)) = outDegree x i / ∑ j, (t.m i j + t.a i j) := by
  rw [ratio, denominator, ite_eq_right (by simp), value_row_some ht,
    value_row_some (isDyadLaw_observed x).isSymm, sum_observed_row,
    mul_div_mul_left _ _ (by norm_num)]

/-- The ratio of the remainder in the row step is `K`, Eq. (33). -/
theorem ratio_row_none : ratio x row t.cells (.inl none) =
    (g * (g - 1) - edges x) / ∑ i, ∑ j, (t.a i j + t.n i j) := by
  rw [ratio, denominator, ite_eq_right (by simp), value_row_none ht,
    value_row_none (isDyadLaw_observed x).isSymm, sum_observed_slack,
    mul_div_mul_left _ _ (by norm_num)]

/-- The ratio of node `j` in the column step is `G_j`, Eq. (35). -/
theorem ratio_column_some (j : Fin g) :
    ratio x column t.cells (.inl (some j)) = inDegree x j / ∑ i, (t.m i j + t.a i j) := by
  rw [ratio, denominator, ite_eq_right (by simp), value_column_some ht,
    value_column_some (isDyadLaw_observed x).isSymm, sum_observed_column,
    mul_div_mul_left _ _ (by norm_num)]

/-- The ratio of the remainder in the column step is `K`, Eq. (36). -/
theorem ratio_column_none : ratio x column t.cells (.inl none) =
    (g * (g - 1) - edges x) / ∑ i, ∑ j, (t.a i j + t.n i j) := by
  rw [ratio, denominator, ite_eq_right (by simp), value_column_none ht,
    value_column_none (isDyadLaw_observed x).isSymm, sum_observed_slack,
    mul_div_mul_left _ _ (by norm_num)]

/-- The ratio of the mutual dyads is `H`, Eq. (38). -/
theorem ratio_mutual_true : ratio x .mutual t.cells (.inr (.inl true)) =
    mutuals x / (1 / 2 * ∑ i, ∑ j, t.m i j) := by
  rw [ratio, denominator, ite_eq_right (by simp), value_mutual_true ht,
    value_mutual_true (isDyadLaw_observed x).isSymm, half_sum_observed_mutual]

/-- The ratio of the other dyads in the mutual step is `L`, Eq. (39). -/
theorem ratio_mutual_false : ratio x .mutual t.cells (.inr (.inl false)) =
    (g.choose 2 - mutuals x) / (g.choose 2 - 1 / 2 * ∑ i, ∑ j, t.m i j) := by
  have h := value_mutual_add (observed x).cells
  rw [value_mutual_true (isDyadLaw_observed x).isSymm, half_sum_observed_mutual,
    (isDyadLaw_observed x).sum_cells] at h
  rw [ratio, denominator, ite_eq_left ⟨rfl, rfl⟩, value_mutual_true ht,
    (isDyadLaw_observed x).sum_cells, ← h, add_sub_cancel_left]

/-- The ratio of the pair `(i, j)` in the normalizing step is `1 / R_ij`, Eq. (40). -/
theorem ratio_normalizing {i j : Fin g} (hij : i ≠ j) :
    ratio x normalizing t.cells (.inr (.inr (i, j))) =
      1 / (t.m i j + t.a i j + t.a j i + t.n i j) := by
  rw [ratio, denominator, ite_eq_right (by simp), value_normalizing ht,
    value_normalizing (isDyadLaw_observed x).isSymm, (isDyadLaw_observed x).sum_eq_one i j hij,
    mul_div_mul_left _ _ (by norm_num)]

end Apply

/-- The steps keep the arrays symmetric. -/
theorem isSymm_apply (x : AdjMatrix g) (a : ScalingStep) {t : Tables g} (ht : t.IsSymm) :
    (a.apply x t).IsSymm := by
  cases a
  · exact ⟨fun i j ↦ by simp only [apply, rowStep, ht.m_comm i j, mul_comm],
      fun i j ↦ by simp only [apply, rowStep, ht.n_comm i j],
      fun i ↦ by simp [apply, rowStep, ht.diag]⟩
  · exact ⟨fun i j ↦ by simp only [apply, columnStep, ht.m_comm i j, mul_comm],
      fun i j ↦ by simp only [apply, columnStep, ht.n_comm i j],
      fun i ↦ by simp [apply, columnStep, ht.diag]⟩
  · exact ⟨fun i j ↦ by simp only [apply, mutualStep, ht.m_comm i j],
      fun i j ↦ by simp only [apply, mutualStep, ht.n_comm i j],
      fun i ↦ by simp [apply, mutualStep, ht.diag]⟩
  · have h : ∀ i j, t.m i j + t.a i j + t.a j i + t.n i j =
        t.m j i + t.a j i + t.a i j + t.n j i := fun i j ↦ by
      rw [ht.m_comm i j, ht.n_comm i j]
      ring
    exact ⟨fun i j ↦ by simp only [apply, normalizingStep]; rw [h i j, ht.m_comm i j],
      fun i j ↦ by simp only [apply, normalizingStep]; rw [h i j, ht.n_comm i j],
      fun i ↦ by simp [apply, normalizingStep, ht.diag]⟩

/-- A step on the arrays is a step of generalized iterative scaling on the cells. -/
theorem cells_apply (x : AdjMatrix g) (a : ScalingStep) {t : Tables g} (ht : t.IsSymm)
    (h0 : ∀ c, 0 ≤ t.cells c) (hsum : ∑ c, t.cells c ≤ ∑ c, (observed x).cells c) :
    (a.apply x t).cells =
      step (halfCoef a.cellHalves) (denominator x a) (observed x).cells t.cells := by
  have hr : ∀ r, 0 ≤ ratio x a t.cells r := fun r ↦
    div_nonneg (value_nonneg _ _ (Tables.cells_nonneg (isDyadLaw_observed x).nonneg))
      ((value_nonneg _ _ h0).trans (value_le_denominator x a hsum r))
  funext c
  have hstep : step (halfCoef a.cellHalves) (denominator x a) (observed x).cells t.cells c =
      t.cells c *
        √(ratio x a t.cells (a.cellHalves c).1 * ratio x a t.cells (a.cellHalves c).2) := by
    rw [← prod_rpow_halfCoef _ (hr _) (hr _)]
    rfl
  rw [hstep]
  obtain ⟨⟨⟨i, j⟩, hij⟩, c⟩ := c
  replace hij : i ≠ j := hij
  have hself : ∀ r, √(ratio x a t.cells r * ratio x a t.cells r) = ratio x a t.cells r := fun r ↦
    Real.sqrt_mul_self (hr r)
  cases a
  · cases c <;> simp only [cellHalves, halves, hself] <;>
      simp only [ratio_row_some ht, ratio_row_none ht, Tables.cells, Tables.get, apply, rowStep,
        mul_assoc]
  · cases c <;> simp only [cellHalves, halves, hself] <;>
      simp only [ratio_column_some ht, ratio_column_none ht, Tables.cells, Tables.get, apply,
        columnStep, mul_assoc]
  · cases c <;> simp only [cellHalves, halves, hself] <;>
      simp only [ratio_mutual_true ht, ratio_mutual_false ht, Tables.cells, Tables.get, apply,
        mutualStep, mul_assoc]
  · have h1 : ratio x normalizing t.cells (.inr (.inr (j, i))) =
        ratio x normalizing t.cells (.inr (.inr (i, j))) := by
      rw [ratio_normalizing ht x hij, ratio_normalizing ht x hij.symm, ht.m_comm i j, ht.n_comm i j]
      ring_nf
    cases c <;> simp only [cellHalves, halves, h1, hself] <;>
      simp only [ratio_normalizing ht x hij, Tables.cells, Tables.get, apply, normalizingStep,
        mul_one_div, mul_div_assoc]

/-! ### The cycles -/

/-- One cycle: the steps `s 0, s 1, …`, in this order. -/
noncomputable def cycleOf (x : AdjMatrix g) (s : Fin k → ScalingStep) (t : Tables g) : Tables g :=
  (List.finRange k).foldl (fun t m ↦ (s m).apply x t) t

variable (x : AdjMatrix g) (s : Fin k → ScalingStep)

/-- The conditions under which the steps on the arrays are steps on the cells: the arrays are
symmetric, their entries are not negative and their total is at most the number of dyads. -/
structure IsState (x : AdjMatrix g) (t : Tables g) : Prop where
  isSymm : t.IsSymm
  nonneg : ∀ c, 0 ≤ t.cells c
  sum_le : ∑ c, t.cells c ≤ ∑ c, (observed x).cells c

/-- A sequence of steps, on the arrays and on the cells. -/
theorem cells_foldl {m₀ : Fin k} (hm₀ : s m₀ = normalizing) (l : List (Fin k)) {t : Tables g}
    (ht : IsState x t) :
    IsState x (l.foldl (fun t m ↦ (s m).apply x t) t) ∧
      (l.foldl (fun t m ↦ (s m).apply x t) t).cells =
        l.foldl (fun q m ↦ step (halfCoef (s m).cellHalves) (denominator x (s m))
          (observed x).cells q) t.cells := by
  induction l generalizing t with
  | nil => exact ⟨ht, rfl⟩
  | cons m l ih =>
    have h1 := cells_apply x (s m) ht.isSymm ht.nonneg ht.sum_le
    have h2 : IsState x ((s m).apply x t) :=
      ⟨isSymm_apply x _ ht.isSymm,
        fun c ↦ by rw [h1]; exact (isScheme x s hm₀).step_nonneg ht.nonneg ht.sum_le m c,
        by rw [h1]; exact (isScheme x s hm₀).sum_step_le ht.nonneg ht.sum_le m⟩
    simpa only [List.foldl_cons, h1] using ih h2

/-- The iterated cycles, on the arrays and on the cells. -/
theorem cells_iterate {m₀ : Fin k} (hm₀ : s m₀ = normalizing) {t : Tables g} (ht : IsState x t)
    (n : ℕ) : IsState x ((cycleOf x s)^[n] t) ∧ ((cycleOf x s)^[n] t).cells =
      (GeneralizedIterativeScaling.cycle (fun m ↦ halfCoef (s m).cellHalves)
        (fun m ↦ denominator x (s m)) (observed x).cells)^[n] t.cells := by
  induction n with
  | zero => exact ⟨ht, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
    exact cells_foldl x s hm₀ _ ih.1

end ScalingStep

end Holland1981
