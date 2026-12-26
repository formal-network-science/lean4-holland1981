module

public import Holland1981.Dyads

/-! # Section 1 and Eqs. (1)–(5): directed graphs and their adjacency matrices

The example of Figures 1 and 2, and the degrees as numbers of nodes. -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ}

/-- **Figures 1 and 2** (`holland1981:fig:2`), p. 34: a digraph with five nodes, by its adjacency
matrix. -/
def figure2 : AdjMatrix 5 :=
  ⟨fun i j ↦ (!![0, 1, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 1, 1, 0, 0; 1, 1, 1, 0, 0] :
    Matrix (Fin 5) (Fin 5) ℕ) i j == 1, by decide⟩

/-- **Figure 2** (`holland1981:fig:2:margins`), p. 34: the out-degrees, the in-degrees and the nine
directed edges. -/
theorem figure2_margins : outDegree figure2 = ![2, 1, 1, 2, 3] ∧
    inDegree figure2 = ![1, 3, 3, 1, 1] ∧ edges figure2 = 9 := by
  decide +kernel

/-- **p. 35, before Eq. (1)** (`holland1981:mutuals-card`): `M` is the number of pairs `{i, j}` for
which `X_ij = X_ji = 1`. -/
theorem mutuals_eq_card (x : AdjMatrix g) :
    mutuals x = #{e : Fin g × Fin g | e.1 < e.2 ∧ x.1 e.1 e.2 = true ∧ x.1 e.2 e.1 = true} := by
  rw [mutuals, ← univ_product_univ, card_filter, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> cases h : x.1 i j <;> cases h' : x.1 j i <;> simp [entry, *]

/-- **p. 35, after Eq. (2)** (`holland1981:in-degree-card`): `X_{+j}` is the number of nodes `i` for
which `X_ij = 1`. -/
theorem inDegree_eq_card (x : AdjMatrix g) (j : Fin g) :
    inDegree x j = #{i | x.1 i j = true} := by
  rw [inDegree, card_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  cases h : x.1 i j <;> simp [entry, h]

/-- The out-degree of node `i` is the number of nodes `j` for which `X_ij = 1`. -/
theorem outDegree_eq_card (x : AdjMatrix g) (i : Fin g) :
    outDegree x i = #{j | x.1 i j = true} := by
  rw [outDegree, card_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  cases h : x.1 i j <;> simp [entry, h]

/-- **Eq. (3)** (`holland1981:eq:3:edges`): the mean of the in-degrees is `X_{++} / g`. -/
theorem equation3 (x : AdjMatrix g) : meanDegree x = edges x / g := by
  rw [meanDegree, sum_cast_inDegree]

/-- **p. 35, after Eq. (5)** (`holland1981:mean-out`): the mean of the out-degrees is also `X̄`. -/
theorem mean_outDegree (x : AdjMatrix g) : (∑ i, (outDegree x i : ℝ)) / g = meanDegree x := by
  rw [equation3, sum_cast_outDegree]

/-- The mean product of the deviations of two sequences with the mean `m`. -/
theorem sum_sub_mul_sub_div {a b : Fin g → ℝ} {m : ℝ} (ha : (∑ i, a i) / g = m)
    (hb : (∑ i, b i) / g = m) :
    (∑ i, (a i - m) * (b i - m)) / g = (∑ i, a i * b i) / g - m ^ 2 := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp [← ha]
  have hg' : (g : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hg'] at ha hb
  have h (i) : (a i - m) * (b i - m) = a i * b i - m * a i - m * b i + m ^ 2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha, hb, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `V(in)` is the mean of the squares of the in-degrees minus `X̄²`. -/
theorem varIn_eq (x : AdjMatrix g) :
    varIn x = (∑ j, (inDegree x j : ℝ) ^ 2) / g - meanDegree x ^ 2 := by
  simp only [varIn, sq (_ - _), sq (inDegree x _ : ℝ)]
  exact sum_sub_mul_sub_div rfl rfl

/-- `V(out)` is the mean of the squares of the out-degrees minus `X̄²`. -/
theorem varOut_eq (x : AdjMatrix g) :
    varOut x = (∑ i, (outDegree x i : ℝ) ^ 2) / g - meanDegree x ^ 2 := by
  simp only [varOut, sq (_ - _), sq (outDegree x _ : ℝ)]
  exact sum_sub_mul_sub_div (mean_outDegree x) (mean_outDegree x)

/-- **p. 34, footnote 1** (`holland1981:symmetric`): for a symmetric relation, `X_ij = X_ji` for all
`i`, `j`, every edge is in a mutual pair. -/
theorem edges_eq_two_mul_mutuals (x : AdjMatrix g) (hx : ∀ i j, x.1 i j = x.1 j i) :
    edges x = 2 * mutuals x := by
  rw [edges_eq_sum_lt, mutuals, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  cases h' : x.1 j i <;> simp [entry, hx i j, h']

end Holland1981
