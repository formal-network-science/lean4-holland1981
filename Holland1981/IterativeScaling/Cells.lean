module

public import Holland1981.Dyads
public import Holland1981.IterativeScaling.Halves

/-! # The cells of the dyads and the steps of Section 3.1

The arrays `m_ij`, `a_ij` and `n_ij` as a function on cells: one cell for each kind of dyad and each
ordered pair of distinct nodes, where the entries `m_ij` and `n_ij`, which appear twice, count one
half. The total of the cells is then the number of dyads. The row, column, mutual and normalizing
steps are steps of generalized iterative scaling on the cells, for the array of the observed
dyads. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology GeneralizedIterativeScaling

variable {g : ℕ}

/-! ### Cells -/

/-- The kinds of the dyad `(X_ij, X_ji)` that the arrays distinguish: `(1, 1)`, `(1, 0)` and
`(0, 0)`. -/
inductive DyadKind
  | mutual | asymmetric | null
  deriving DecidableEq, Fintype

/-- A sum over the kinds of dyads. -/
theorem sum_dyadKind (f : DyadKind → ℝ) :
    ∑ c, f c = f .mutual + f .asymmetric + f .null := by
  rw [show (univ : Finset DyadKind) = {.mutual, .asymmetric, .null} from rfl]
  simp [add_assoc]

/-- The cells: an ordered pair of distinct nodes and the kind of the dyad. -/
abbrev Cell (g : ℕ) : Type := {e : Fin g × Fin g // e.1 ≠ e.2} × DyadKind

/-- The weights with which the entries of the arrays count: the pair `(j, i)` repeats the entries
`m_ij` and `n_ij` of the pair `(i, j)`. -/
noncomputable def DyadKind.base : DyadKind → ℝ
  | .mutual => 1 / 2
  | .asymmetric => 1
  | .null => 1 / 2

/-- The weights of the entries are positive. -/
theorem DyadKind.base_pos (c : DyadKind) : 0 < c.base := by
  cases c <;> norm_num [base]

/-- The entry of the three arrays for a kind of dyad. -/
def Tables.get (t : Tables g) : DyadKind → Fin g → Fin g → ℝ
  | .mutual => t.m
  | .asymmetric => t.a
  | .null => t.n

/-- The arrays as a function on the cells. -/
noncomputable def Tables.cells (t : Tables g) (c : Cell g) : ℝ :=
  c.2.base * t.get c.2 c.1.1.1 c.1.1.2

/-- The arrays with zero diagonals, `(m_ij)` and `(n_ij)` symmetric. -/
structure Tables.IsSymm (t : Tables g) : Prop where
  m_comm : ∀ i j, t.m i j = t.m j i
  n_comm : ∀ i j, t.n i j = t.n j i
  diag : ∀ i, t.m i i = 0 ∧ t.a i i = 0 ∧ t.n i i = 0

/-- Arrays that satisfy Eq. (12) are symmetric, with zero diagonals. -/
theorem IsDyadLaw.isSymm {t : Tables g} (ht : IsDyadLaw t) : t.IsSymm :=
  ⟨ht.m_comm, ht.n_comm, ht.diag⟩

/-- A sum over the cells as a sum over all the pairs of nodes. -/
theorem sum_cells (φ : DyadKind → Fin g → Fin g → ℝ) {t : Tables g} (ht : t.IsSymm) :
    ∑ c : Cell g, φ c.2 c.1.1.1 c.1.1.2 * t.cells c = ∑ i, ∑ j,
      (φ .mutual i j * (t.m i j / 2) + φ .asymmetric i j * t.a i j +
        φ .null i j * (t.n i j / 2)) := by
  rw [Fintype.sum_prod_type]
  simp only [sum_dyadKind, Tables.cells, Tables.get, DyadKind.base]
  rw [← sum_subtype (univ.filter fun e : Fin g × Fin g ↦ e.1 ≠ e.2) (by simp)
    fun e : Fin g × Fin g ↦ φ .mutual e.1 e.2 * (1 / 2 * t.m e.1 e.2) +
      φ .asymmetric e.1 e.2 * (1 * t.a e.1 e.2) + φ .null e.1 e.2 * (1 / 2 * t.n e.1 e.2),
    sum_filter_of_ne, Fintype.sum_prod_type]
  · exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  · rintro ⟨i, j⟩ - h h'
    obtain rfl : i = j := h'
    simp [ht.diag] at h

/-- The arrays whose function on the cells is `u`. -/
noncomputable def ofCells (u : Cell g → ℝ) : Tables g where
  m i j := if h : i ≠ j then 2 * u (⟨(i, j), h⟩, .mutual) else 0
  a i j := if h : i ≠ j then u (⟨(i, j), h⟩, .asymmetric) else 0
  n i j := if h : i ≠ j then 2 * u (⟨(i, j), h⟩, .null) else 0

/-- The arrays `ofCells u` have the cells `u`. -/
theorem cells_ofCells (u : Cell g → ℝ) : (ofCells u).cells = u := by
  funext ⟨⟨⟨i, j⟩, h⟩, c⟩
  replace h : i ≠ j := h
  cases c <;> simp [Tables.cells, Tables.get, DyadKind.base, ofCells, h]

/-- The cells of arrays with nonnegative entries are nonnegative. -/
theorem Tables.cells_nonneg {t : Tables g} (ht : ∀ i j, 0 ≤ t.m i j ∧ 0 ≤ t.a i j ∧ 0 ≤ t.n i j)
    (c : Cell g) : 0 ≤ t.cells c := by
  refine mul_nonneg c.2.base_pos.le ?_
  rcases c with ⟨⟨⟨i, j⟩, h⟩, _ | _ | _⟩
  exacts [(ht i j).1, (ht i j).2.1, (ht i j).2.2]

/-- Arrays with the same function on the cells are equal. -/
theorem Tables.eq_of_cells {t t' : Tables g} (ht : t.IsSymm) (ht' : t'.IsSymm)
    (h : t.cells = t'.cells) : t = t' := by
  have h1 : ∀ (c : DyadKind) (i j : Fin g), t.get c i j = t'.get c i j := by
    intro c i j
    by_cases hij : i = j
    · subst hij
      cases c <;> simp [get, ht.diag, ht'.diag]
    · exact mul_left_cancel₀ c.base_pos.ne' (congrFun h (⟨(i, j), hij⟩, c))
  ext i j
  exacts [h1 .mutual i j, h1 .asymmetric i j, h1 .null i j]

/-- Convergence on the cells is convergence of the entries of the arrays. -/
theorem tendsto_cells_iff {ν : Type*} {T : ν → Tables g} {l : Filter ν} {t : Tables g}
    (hT : ∀ n, (T n).IsSymm) (ht : t.IsSymm) :
    Tendsto (fun n ↦ (T n).cells) l (𝓝 t.cells) ↔
      ∀ i j, Tendsto (fun n ↦ (T n).m i j) l (𝓝 (t.m i j)) ∧
        Tendsto (fun n ↦ (T n).a i j) l (𝓝 (t.a i j)) ∧
        Tendsto (fun n ↦ (T n).n i j) l (𝓝 (t.n i j)) := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h i j
    by_cases hij : i = j
    · subst hij
      simp [(hT _).diag, ht.diag, tendsto_const_nhds]
    · have h1 := fun c : DyadKind ↦ (h (⟨(i, j), hij⟩, c)).const_mul c.base⁻¹
      simp only [Tables.cells, inv_mul_cancel_left₀ (DyadKind.base_pos _).ne'] at h1
      exact ⟨h1 .mutual, h1 .asymmetric, h1 .null⟩
  · rintro h ⟨⟨⟨i, j⟩, hij⟩, c⟩
    refine Tendsto.const_mul _ ?_
    cases c
    exacts [(h i j).1, (h i j).2.1, (h i j).2.2]

/-- Limits of arrays that satisfy Eq. (12) satisfy it. -/
theorem IsDyadLaw.of_tendsto {ν : Type*} {T : ν → Tables g} {l : Filter ν} [l.NeBot] {t : Tables g}
    (hT : ∀ n, IsDyadLaw (T n))
    (h : ∀ i j, Tendsto (fun n ↦ (T n).m i j) l (𝓝 (t.m i j)) ∧
      Tendsto (fun n ↦ (T n).a i j) l (𝓝 (t.a i j)) ∧
      Tendsto (fun n ↦ (T n).n i j) l (𝓝 (t.n i j))) : IsDyadLaw t where
  m_comm i j := tendsto_nhds_unique (h i j).1 (by simpa only [(hT _).m_comm i j] using (h j i).1)
  n_comm i j := tendsto_nhds_unique (h i j).2.2
    (by simpa only [(hT _).n_comm i j] using (h j i).2.2)
  diag i := by
    have h1 := h i i
    simp only [(hT _).diag, tendsto_const_nhds_iff] at h1
    exact ⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩
  nonneg i j := ⟨ge_of_tendsto' (h i j).1 fun n ↦ ((hT n).nonneg i j).1,
    ge_of_tendsto' (h i j).2.1 fun n ↦ ((hT n).nonneg i j).2.1,
    ge_of_tendsto' (h i j).2.2 fun n ↦ ((hT n).nonneg i j).2.2⟩
  sum_eq_one i j hij := tendsto_nhds_unique
    ((((h i j).1.add (h i j).2.1).add (h j i).2.1).add (h i j).2.2)
    (by simp only [(hT _).sum_eq_one i j hij, tendsto_const_nhds])

/-! ### The observed dyads -/

/-- The arrays of the observed dyads: `x_ij x_ji`, `x_ij (1 - x_ji)` and
`(1 - x_ij) (1 - x_ji)`. -/
noncomputable def observed (x : AdjMatrix g) : Tables g where
  m i j := entry x i j * entry x j i
  a i j := entry x i j * (1 - entry x j i)
  n i j := if i = j then 0 else (1 - entry x i j) * (1 - entry x j i)

/-- `X_ii = 0`. -/
theorem entry_self (x : AdjMatrix g) (i : Fin g) : entry x i i = 0 := by
  simp [entry, x.2]

/-- The arrays of the observed dyads satisfy Eq. (12). -/
theorem isDyadLaw_observed (x : AdjMatrix g) : IsDyadLaw (observed x) where
  m_comm i j := mul_comm _ _
  n_comm i j := by simp only [observed, eq_comm (a := i), mul_comm]
  diag i := by simp [observed, entry_self]
  nonneg i j := by
    simp only [observed, entry]
    split_ifs <;> cases x.1 i j <;> cases x.1 j i <;> simp
  sum_eq_one i j hij := by
    simp only [observed, ite_eq_right hij]
    ring

/-- The observed value of `m_ij + a_ij` is `x_ij`. -/
theorem observed_tie (x : AdjMatrix g) (i j : Fin g) :
    (observed x).m i j + (observed x).a i j = entry x i j := by
  simp only [observed]
  ring

/-- The observed value of `m_{i+} + a_{i+}` is `X_{i+}`. -/
theorem sum_observed_row (x : AdjMatrix g) (i : Fin g) :
    ∑ j, ((observed x).m i j + (observed x).a i j) = outDegree x i := by
  simp only [observed_tie, outDegree, Nat.cast_sum]

/-- The observed value of `m_{+j} + a_{+j}` is `X_{+j}`. -/
theorem sum_observed_column (x : AdjMatrix g) (j : Fin g) :
    ∑ i, ((observed x).m i j + (observed x).a i j) = inDegree x j := by
  simp only [observed_tie, inDegree, Nat.cast_sum]

/-- The sum of a symmetric array over the pairs `i < j` is half of the sum over all pairs. -/
theorem sum_lt_eq_half {f : Fin g → Fin g → ℝ} (hf : ∀ i j, f i j = f j i) (h0 : ∀ i, f i i = 0) :
    ∑ i, ∑ j with i < j, f i j = 1 / 2 * ∑ i, ∑ j, f i j := by
  have h1 : ∑ i, ∑ j, f i j = ∑ i, ∑ j with j ≠ i, f i j := by
    refine sum_congr rfl fun i _ ↦ (sum_filter_of_ne ?_).symm
    rintro j - hj rfl
    exact hj (h0 j)
  rw [h1, sum_ne_eq_sum_lt]
  simp only [fun i j ↦ hf j i, ← two_mul, ← mul_sum]
  ring

/-- The observed value of `m_{++} / 2` is `M`. -/
theorem half_sum_observed_mutual (x : AdjMatrix g) :
    1 / 2 * ∑ i, ∑ j, (observed x).m i j = mutuals x := by
  rw [← sum_lt_eq_half (isDyadLaw_observed x).m_comm fun i ↦ ((isDyadLaw_observed x).diag i).1]
  simp [observed, mutuals]

/-- The number of ordered pairs of distinct nodes. -/
theorem sum_ite_ne (g : ℕ) :
    ∑ i : Fin g, ∑ j : Fin g, (if i = j then 0 else 1 : ℝ) = g * (g - 1) := by
  have h : ∀ i j : Fin g, (if i = j then 0 else 1 : ℝ) = 1 - if i = j then 1 else 0 := by
    intro i j
    split_ifs <;> simp
  simp [h, sum_sub_distrib, mul_sub]

/-- `a_++ + n_++` in terms of the ties. -/
theorem IsDyadLaw.sum_slack {t : Tables g} (ht : IsDyadLaw t) :
    ∑ i, ∑ j, (t.a i j + t.n i j) = g * (g - 1) - ∑ i, ∑ j, (t.m i j + t.a i j) := by
  have h : ∀ i j, t.a i j + t.n i j = (if i = j then 0 else 1) - (t.m j i + t.a j i) := by
    intro i j
    split_ifs with hij
    · subst hij
      simp [ht.diag]
    · linarith [ht.sum_eq_one i j hij, ht.m_comm i j]
  simp only [h, sum_sub_distrib (s := univ), sum_ite_ne]
  rw [sum_comm (f := fun i j ↦ t.m j i + t.a j i)]

/-- The observed value of `a_{++} + n_{++}` is `g (g - 1) - X_{++}`, as in Eq. (33). -/
theorem sum_observed_slack (x : AdjMatrix g) :
    ∑ i, ∑ j, ((observed x).a i j + (observed x).n i j) = g * (g - 1) - edges x := by
  rw [(isDyadLaw_observed x).sum_slack]
  simp only [observed_tie, edges, Nat.cast_sum]

/-- The total of the cells is the number of dyads. -/
theorem IsDyadLaw.sum_cells {t : Tables g} (ht : IsDyadLaw t) : ∑ c, t.cells c = g.choose 2 := by
  have h1 := Holland1981.sum_cells (fun _ _ _ ↦ 1) ht.isSymm
  simp only [one_mul] at h1
  have h2 := ht.sum_slack
  rw [h1, Nat.cast_choose_two]
  simp only [sum_add_distrib, ← sum_div] at h2 ⊢
  linarith

end Holland1981
