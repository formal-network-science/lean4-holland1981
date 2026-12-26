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
theorem figure2_margins : outDegree figure2 = ![2, 1, 1, 2, 3] ∧ inDegree figure2 = ![1, 3, 3, 1, 1] ∧
    edges figure2 = 9 := by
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

/-- The in-degrees add up to the number of edges. -/
theorem sum_inDegree (x : AdjMatrix g) : ∑ j, inDegree x j = edges x :=
  sum_comm

/-- The out-degrees add up to the number of edges. -/
theorem sum_outDegree (x : AdjMatrix g) : ∑ i, outDegree x i = edges x :=
  rfl

/-- **Eq. (3)** (`holland1981:eq:3:edges`): the mean of the in-degrees is `X_{++} / g`. -/
theorem equation3 (x : AdjMatrix g) : meanDegree x = edges x / g := by
  rw [meanDegree, ← sum_inDegree, Nat.cast_sum]

/-- **p. 35, after Eq. (5)** (`holland1981:mean-out`): the mean of the out-degrees is also `X̄`. -/
theorem mean_outDegree (x : AdjMatrix g) : (∑ i, (outDegree x i : ℝ)) / g = meanDegree x := by
  rw [equation3, ← sum_outDegree, Nat.cast_sum]

/-- **p. 34, footnote 1** (`holland1981:symmetric`): for a symmetric relation, `X_ij = X_ji` for all
`i`, `j`, every edge is in a mutual pair. -/
theorem edges_eq_two_mul_mutuals (x : AdjMatrix g) (hx : ∀ i j, x.1 i j = x.1 j i) :
    edges x = 2 * mutuals x := by
  have h : edges x = ∑ i, ∑ j with j ≠ i, entry x i j := by
    refine sum_congr rfl fun i _ ↦ (sum_filter_of_ne fun j _ hj ↦ ?_).symm
    rintro rfl
    simp [entry, x.2] at hj
  rw [h, sum_ne_eq_sum_lt, mutuals, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  cases h' : x.1 j i <;> simp [entry, hx i j, h']

end Holland1981
