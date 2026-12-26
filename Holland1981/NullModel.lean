module

public import Holland1981.Introduction

/-! # Section 2: the null model with given out-degrees

Moreno's null model, in which all the adjacency matrices with the out-degrees of the data are
equally likely, and the expected values of `M` and `V(in)` under it. Under this model the rows of
the adjacency matrix are independent, and the row of node `i` is a uniform choice of `X_{i+}` of the
`g - 1` other nodes. -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ}

/-! ### The rows under the null model -/

/-- The possible rows of node `i` with out-degree `k`: the choices of `k` of the other nodes. -/
private def rowsOfDegree (i : Fin g) (k : ℕ) : Finset (Fin g → Bool) :=
  {r | r i = false ∧ ∑ j, (r j).toNat = k}

/-- All the nodes `j ≠ i` are in the same number of the choices of `k` nodes by the node `i`: the
fraction `k / (g - 1)` of them. -/
private theorem sum_rowsOfDegree {i j : Fin g} (hij : j ≠ i) (k : ℕ) :
    ((g : ℝ) - 1) * ∑ r ∈ rowsOfDegree i k, ((r j).toNat : ℝ) = k * #(rowsOfDegree i k) := by
  have h1 : ∀ j' ∈ univ.erase i, ∑ r ∈ rowsOfDegree i k, ((r j').toNat : ℝ) =
      ∑ r ∈ rowsOfDegree i k, ((r j).toNat : ℝ) := by
    intro j' hj'
    have hj' := (mem_erase.1 hj').1
    have hswap : ∀ r ∈ rowsOfDegree i k, r ∘ Equiv.swap j j' ∈ rowsOfDegree i k := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := mem_filter_univ _ |>.1 hr
      refine mem_filter_univ _ |>.2 ⟨?_, ?_⟩
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hij.symm hj'.symm, hr1]
      · rw [← hr2]
        exact Equiv.sum_comp (Equiv.swap j j') fun a ↦ (r a).toNat
    refine sum_bij' (fun r _ ↦ r ∘ Equiv.swap j j') (fun r _ ↦ r ∘ Equiv.swap j j') hswap hswap
      ?_ ?_ ?_
    · intro r _
      funext a
      simp
    · intro r _
      funext a
      simp
    · intro r _
      simp
  have h2 : ∑ j' ∈ univ.erase i, ∑ r ∈ rowsOfDegree i k, ((r j').toNat : ℝ) =
      ((g : ℝ) - 1) * ∑ r ∈ rowsOfDegree i k, ((r j).toNat : ℝ) := by
    rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Fin.pos i), Nat.cast_one]
  rw [← h2, sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hr2⟩ := mem_filter_univ _ |>.1 hr
  rw [sum_erase _ (by simp [hr1]), ← hr2, Nat.cast_sum]

/-- The matrices with the out-degrees of `x` are the independent choices of a row for each node. -/
private theorem sum_sameOutDegrees (x : AdjMatrix g) (f : (Fin g → Fin g → Bool) → ℝ) :
    ∑ y ∈ sameOutDegrees x, f y.1 =
      ∑ y ∈ Fintype.piFinset fun i ↦ rowsOfDegree i (outDegree x i), f y := by
  refine sum_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ fun _ _ ↦ rfl
  · intro y hy
    refine Fintype.mem_piFinset.2 fun i ↦ mem_filter_univ _ |>.2 ⟨y.2 i, ?_⟩
    exact mem_filter_univ _ |>.1 hy i
  · intro y hy
    have h := fun i ↦ mem_filter_univ _ |>.1 (Fintype.mem_piFinset.1 hy i)
    exact ⟨⟨y, fun i ↦ (h i).1⟩, mem_filter_univ _ |>.2 fun i ↦ (h i).2, rfl⟩

/-- The expected value of a statistic when all the adjacency matrices with the out-degrees of `x`
are equally likely. -/
private noncomputable def nullExpect (x : AdjMatrix g) (f : AdjMatrix g → ℝ) : ℝ :=
  (∑ y ∈ sameOutDegrees x, f y) / #(sameOutDegrees x)

/-- The expected value in the null model is additive over finite sums. -/
private theorem nullExpect_sum {ι : Type*} (x : AdjMatrix g) (s : Finset ι)
    (f : ι → AdjMatrix g → ℝ) :
    nullExpect x (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, nullExpect x (f i) := by
  simp only [nullExpect]
  rw [sum_comm, sum_div]

/-- The expected value of a product of a statistic of each row is the product of the expected
values of the statistics of the rows. -/
private theorem nullExpect_prod (x : AdjMatrix g) (f : Fin g → (Fin g → Bool) → ℝ) :
    nullExpect x (fun y ↦ ∏ i, f i (y.1 i)) =
      ∏ i, (∑ r ∈ rowsOfDegree i (outDegree x i), f i r) / #(rowsOfDegree i (outDegree x i)) := by
  have h := sum_sameOutDegrees x fun _ ↦ 1
  simp only [sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, Nat.cast_prod] at h
  rw [nullExpect, sum_sameOutDegrees x fun y ↦ ∏ i, f i (y i), h, prod_div_distrib, prod_univ_sum]

/-- The row of `x` is one of the possible rows. -/
private theorem card_rowsOfDegree_ne_zero (x : AdjMatrix g) (i : Fin g) :
    (#(rowsOfDegree i (outDegree x i)) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter_univ (x.1 i) |>.2 ⟨x.2 i, rfl⟩))

/-- The probability that `X_ij = 1` in the null model: `X_{i+} / (g - 1)`, and 0 for `i = j`. -/
private noncomputable def nullTie (x : AdjMatrix g) (i j : Fin g) : ℝ :=
  if j = i then 0 else outDegree x i / (g - 1)

/-- The mean of the entry `j` over the possible rows of node `i`. -/
private theorem sum_rows_div (x : AdjMatrix g) (i j : Fin g) :
    (∑ r ∈ rowsOfDegree i (outDegree x i), ((r j).toNat : ℝ)) /
      #(rowsOfDegree i (outDegree x i)) = nullTie x i j := by
  rcases eq_or_ne j i with rfl | hij
  · rw [nullTie, ite_eq_left rfl, sum_eq_zero, zero_div]
    intro r hr
    simp [(mem_filter_univ _ |>.1 hr).1]
  · have hg : (1 : ℝ) < g := by
      simpa using Nat.one_lt_cast (α := ℝ) |>.2 (Fintype.one_lt_card_iff.2 ⟨j, i, hij⟩)
    rw [nullTie, ite_eq_right hij, div_eq_div_iff (card_rowsOfDegree_ne_zero x i)
      (sub_pos.2 hg).ne', mul_comm, sum_rowsOfDegree hij]

/-- `P(X_ij = 1)` in the null model. -/
private theorem nullExpect_entry (x : AdjMatrix g) (i j : Fin g) :
    nullExpect x (fun y ↦ (entry y i j : ℝ)) = nullTie x i j := by
  have h := nullExpect_prod x fun k r ↦ if k = i then ((r j).toNat : ℝ) else 1
  simp only [prod_ite_eq', mem_univ, ite_true] at h
  rw [show (fun y : AdjMatrix g ↦ (entry y i j : ℝ)) = fun y ↦ ((y.1 i j).toNat : ℝ) from rfl, h,
    Fintype.prod_eq_single i]
  · simp only [ite_true, sum_rows_div]
  · intro k hk
    simp [hk, card_rowsOfDegree_ne_zero x k]

/-- Two entries in different rows are independent in the null model. -/
private theorem nullExpect_entry_mul (x : AdjMatrix g) {i k : Fin g} (hik : i ≠ k) (j l : Fin g) :
    nullExpect x (fun y ↦ (entry y i j * entry y k l : ℝ)) = nullTie x i j * nullTie x k l := by
  have h := nullExpect_prod x fun m r ↦
    if m = i then ((r j).toNat : ℝ) else if m = k then ((r l).toNat : ℝ) else 1
  have h1 : (fun y : AdjMatrix g ↦ (entry y i j * entry y k l : ℝ)) = fun y ↦
      ∏ m, if m = i then ((y.1 m j).toNat : ℝ) else if m = k then ((y.1 m l).toNat : ℝ) else 1 := by
    funext y
    rw [Fintype.prod_eq_mul i k hik]
    · simp [entry, hik.symm]
    · rintro m ⟨hm, hm'⟩
      simp [hm, hm']
  rw [h1, h, Fintype.prod_eq_mul i k hik]
  · simp only [ite_true, hik.symm, ite_false, sum_rows_div]
  · rintro m ⟨hm, hm'⟩
    simp [hm, hm', card_rowsOfDegree_ne_zero x m]

/-! ### Sums of the out-degrees -/

/-- `∑_i X_{i+} = g X̄`. -/
private theorem sum_outDegree_eq (x : AdjMatrix g) :
    ∑ i, (outDegree x i : ℝ) = g * meanDegree x := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [← mean_outDegree]
    field_simp

/-- `∑_i X_{i+}² = g V(out) + g X̄²`. -/
private theorem sum_outDegree_sq (x : AdjMatrix g) :
    ∑ i, (outDegree x i : ℝ) ^ 2 = g * varOut x + g * meanDegree x ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · have h : (g : ℝ) * varOut x = ∑ i, ((outDegree x i : ℝ) - meanDegree x) ^ 2 := by
      rw [varOut]
      field_simp
    simp only [h, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_outDegree_eq,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- With one node at most there are no edges. -/
private theorem outDegree_eq_zero (hg : g ≤ 1) (x : AdjMatrix g) (i : Fin g) :
    outDegree x i = 0 := by
  have := Fin.subsingleton_iff_le_one.2 hg
  exact sum_eq_zero fun j _ ↦ by simp [entry, Subsingleton.elim j i, x.2 i]

/-- **Eq. (6)** (`holland1981:eq:6`), p. 35: the expected number of mutual pairs when all the
adjacency matrices with the observed out-degrees are equally likely. (For `g ≤ 1` both sides are
zero.) -/
theorem equation6 (x : AdjMatrix g) :
    (∑ y ∈ sameOutDegrees x, (mutuals y : ℝ)) / #(sameOutDegrees x) =
      g * meanDegree x ^ 2 / (2 * (g - 1)) - g * varOut x / (2 * (g - 1) ^ 2) := by
  have h1 : nullExpect x (fun y ↦ (mutuals y : ℝ)) =
      ∑ i, ∑ j with i < j, nullTie x i j * nullTie x j i := by
    simp only [mutuals, Nat.cast_sum, Nat.cast_mul, nullExpect_sum]
    exact sum_lt_congr fun i j hij ↦ nullExpect_entry_mul x hij.ne j i
  have h2 : 2 * ∑ i, ∑ j with i < j, nullTie x i j * nullTie x j i =
      ∑ i, ∑ j with j ≠ i, (outDegree x i / (g - 1) : ℝ) * (outDegree x j / (g - 1)) := by
    rw [sum_ne_eq_sum_lt, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hij := (mem_filter_univ _ |>.1 hj).ne
    simp only [nullTie, ite_eq_right hij, ite_eq_right hij.symm]
    ring
  have h3 : ∑ i, ∑ j with j ≠ i, (outDegree x i / (g - 1) : ℝ) * (outDegree x j / (g - 1)) =
      ((∑ i, (outDegree x i : ℝ)) ^ 2 - ∑ i, (outDegree x i : ℝ) ^ 2) / (g - 1) ^ 2 := by
    rw [sq (∑ i, _), sum_mul_sum, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [filter_ne', sum_erase_eq_sub (mem_univ i), sub_div, sum_div]
    congr 1
    · exact sum_congr rfl fun j _ ↦ by rw [div_mul_div_comm, ← sq]
    · rw [div_mul_div_comm, ← sq, ← sq]
  change nullExpect x (fun y ↦ (mutuals y : ℝ)) = _
  rcases le_or_gt g 1 with hg | hg
  · have h4 : meanDegree x = 0 := by simp [← mean_outDegree, outDegree_eq_zero hg]
    have h5 : varOut x = 0 := by simp [varOut, h4, outDegree_eq_zero hg]
    rw [h1, h4, h5]
    simp [nullTie, outDegree_eq_zero hg]
  · have hg' : (0 : ℝ) < g - 1 := sub_pos.2 (Nat.one_lt_cast.2 hg)
    rw [h3, sum_outDegree_eq, sum_outDegree_sq] at h2
    rw [h1, eq_div_of_mul_eq two_ne_zero ((mul_comm _ _).trans h2)]
    field_simp
    ring

/-- `E(X_{+j}²)` in the null model. -/
private theorem nullExpect_inDegree_sq (x : AdjMatrix g) (j : Fin g) :
    nullExpect x (fun y ↦ (inDegree y j : ℝ) ^ 2) =
      ∑ i, nullTie x i j + ((∑ i, nullTie x i j) ^ 2 - ∑ i, nullTie x i j ^ 2) := by
  have h1 : ∀ i, nullExpect x (fun y ↦ (entry y i j * entry y i j : ℝ)) = nullTie x i j := by
    intro i
    rw [← nullExpect_entry]
    congr 1
    funext y
    cases h : y.1 i j <;> simp [entry, h]
  simp only [inDegree, Nat.cast_sum, sq, sum_mul_sum, nullExpect_sum]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ i), h1, ← sum_erase_eq_sub (mem_univ i)]
  congr 1
  exact sum_congr rfl fun k hk ↦ nullExpect_entry_mul x (ne_of_mem_erase hk).symm j j

/-- `X̄` is the same for all the adjacency matrices of the null model. -/
private theorem meanDegree_eq {x y : AdjMatrix g} (hy : y ∈ sameOutDegrees x) :
    meanDegree y = meanDegree x := by
  simp only [← mean_outDegree, mem_filter_univ _ |>.1 hy _]

/-- **Eq. (7)** (`holland1981:eq:7`), p. 35: the expected variance of the in-degrees when all the
adjacency matrices with the observed out-degrees are equally likely. (For `g ≤ 1` both sides are
zero.) -/
theorem equation7 (x : AdjMatrix g) :
    (∑ y ∈ sameOutDegrees x, varIn y) / #(sameOutDegrees x) =
      meanDegree x - meanDegree x ^ 2 / (g - 1) - (g - 2) * varOut x / (g - 1) ^ 2 := by
  rcases le_or_gt g 1 with hg | hg
  · have h0 : ∀ y : AdjMatrix g, meanDegree y = 0 := fun y ↦ by
      simp [← mean_outDegree, outDegree_eq_zero hg]
    have h1 : varOut x = 0 := by simp [varOut, h0, outDegree_eq_zero hg]
    have h2 : ∀ y : AdjMatrix g, varIn y = 0 := fun y ↦ by
      have := Fin.subsingleton_iff_le_one.2 hg
      have h3 : ∀ j, inDegree y j = 0 := fun j ↦
        sum_eq_zero fun i _ ↦ by simp [entry, Subsingleton.elim j i, y.2 i]
      simp [varIn, h0, h3]
    simp [h0, h1, h2]
  have hg0 : (0 : ℝ) < g := Nat.cast_pos.2 (zero_lt_one.trans hg)
  have hg' : (0 : ℝ) < g - 1 := sub_pos.2 (Nat.one_lt_cast.2 hg)
  have h1 : ∀ y ∈ sameOutDegrees x,
      varIn y = ∑ j, (inDegree y j : ℝ) ^ 2 / g - meanDegree x ^ 2 := by
    intro y hy
    have h2 : ∑ j, (inDegree y j : ℝ) = g * meanDegree x := by
      rw [← meanDegree_eq hy, meanDegree]
      field_simp
    rw [varIn, meanDegree_eq hy, ← sum_div]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h2,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hcard : (#(sameOutDegrees x) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_filter_univ x |>.2 fun _ ↦ rfl))
  have h3 : nullExpect x varIn =
      (∑ j, nullExpect x fun y ↦ (inDegree y j : ℝ) ^ 2) / g - meanDegree x ^ 2 := by
    rw [← nullExpect_sum, nullExpect, nullExpect, sum_congr rfl h1, sum_sub_distrib, sum_const,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hcard]
    simp only [← sum_div]
    rw [div_right_comm]
  -- The sums of the probabilities `p i = X_{i+} / (g - 1)` over the columns and over the rows.
  set p : Fin g → ℝ := fun i ↦ outDegree x i / (g - 1) with hp
  have h4 : ∀ i, ∑ j, nullTie x i j = (g - 1) * p i := by
    intro i
    simp only [nullTie, ← ite_not (p := _ = i)]
    rw [← sum_filter, filter_ne', sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hg.le, Nat.cast_one]
  have h5 : ∀ i, ∑ j, nullTie x i j ^ 2 = (g - 1) * p i ^ 2 := by
    intro i
    simp only [nullTie, ← ite_not (p := _ = i), ite_pow, zero_pow two_ne_zero]
    rw [← sum_filter, filter_ne', sum_const, card_erase_of_mem (mem_univ i), card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hg.le, Nat.cast_one]
  have h6 : ∀ j, ∑ i, nullTie x i j = ∑ i, p i - p j := by
    intro j
    simp only [nullTie, ← ite_not (p := j = _)]
    rw [← sum_filter, filter_ne, sum_erase_eq_sub (mem_univ j)]
  have h7 : ∑ i, p i = g * meanDegree x / (g - 1) := by
    rw [hp, ← sum_div, sum_outDegree_eq]
  have h8 : ∑ i, p i ^ 2 = (g * varOut x + g * meanDegree x ^ 2) / (g - 1) ^ 2 := by
    simp only [hp, div_pow]
    rw [← sum_div, sum_outDegree_sq]
  have h9 : ∑ j, (∑ i, p i - p j) ^ 2 = (g - 2) * (∑ i, p i) ^ 2 + ∑ i, p i ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  change nullExpect x varIn = _
  rw [h3]
  simp only [nullExpect_inDegree_sq, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm, sum_comm (f := fun j i ↦ nullTie x i j ^ 2)]
  simp only [h4, h5, h6, ← mul_sum]
  rw [h9, h7, h8]
  field_simp
  ring

end Holland1981
