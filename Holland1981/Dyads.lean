module

public import Holland1981.Basic.Analysis.Sigmoid
public import Holland1981.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # Sums over directed graphs as products over dyads

An adjacency matrix is given by its dyads `(x_ij, x_ji)`, `i < j`, so the sum over `G` of a product
over the dyads is the product over the dyads of the sums over the values of one dyad. This gives
the normalizing constant of the `p₁` distribution and the expected values of its statistics. -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ} {α M R : Type*}

/-! ### Products over pairs of nodes -/

/-- The product over the ordered pairs of distinct nodes is the product over the pairs `i < j` of
the two factors of the pair. -/
@[to_additive /-- The sum over the ordered pairs of distinct nodes is the sum over the pairs `i < j`
of the two terms of the pair. -/]
theorem prod_ne_eq_prod_lt [CommMonoid M] (f : Fin g → Fin g → M) :
    ∏ i, ∏ j with j ≠ i, f i j = ∏ i, ∏ j with i < j, f i j * f j i := by
  have h1 : ∀ i, ∏ j with j ≠ i, f i j = (∏ j with i < j, f i j) * ∏ j with j < i, f i j := by
    intro i
    rw [← prod_union (disjoint_filter.2 fun j _ h h' ↦ lt_asymm h h')]
    refine prod_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [mem_filter_univ, mem_union]
    exact ne_comm.trans lt_or_lt_iff_ne.symm
  simp only [h1, prod_mul_distrib]
  congr 1
  exact prod_comm' (by simp)

/-- The product over the pairs `i < j`, as a product over a type of pairs. -/
@[to_additive /-- The sum over the pairs `i < j`, as a sum over a type of pairs. -/]
theorem prod_lt_eq_prod_subtype [CommMonoid M] (f : Fin g → Fin g → M) :
    ∏ i, ∏ j with i < j, f i j = ∏ e : {e : Fin g × Fin g // e.1 < e.2}, f e.1.1 e.1.2 := by
  rw [← prod_subtype (univ.filter fun e : Fin g × Fin g ↦ e.1 < e.2) (by simp)
    fun e : Fin g × Fin g ↦ f e.1 e.2, prod_filter, Fintype.prod_prod_type]
  simp only [prod_filter]

/-- Two products over the pairs `i < j` agree when their factors do. -/
@[to_additive /-- Two sums over the pairs `i < j` agree when their terms do. -/]
theorem prod_lt_congr [CommMonoid M] {f f' : Fin g → Fin g → M}
    (h : ∀ i j, i < j → f i j = f' i j) :
    ∏ i, ∏ j with i < j, f i j = ∏ i, ∏ j with i < j, f' i j :=
  prod_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦ h i j (by simpa using hj)

/-- Two products over the ordered pairs of distinct nodes agree when their factors do. -/
@[to_additive /-- Two sums over the ordered pairs of distinct nodes agree when their terms do. -/]
theorem prod_ne_congr [CommMonoid M] {f f' : Fin g → Fin g → M}
    (h : ∀ i j, i ≠ j → f i j = f' i j) :
    ∏ i, ∏ j with j ≠ i, f i j = ∏ i, ∏ j with j ≠ i, f' i j :=
  prod_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦
    h i j (by simpa using Ne.symm (by simpa using hj))

/-- There are `g (g - 1)` ordered pairs of distinct nodes. -/
theorem sum_ne_one_eq (g : ℕ) : ∑ i : Fin g, ∑ j with j ≠ i, (1 : ℝ) = g * (g - 1) := by
  rcases g with _ | g
  · simp
  · simp [filter_ne']

/-- There are `(g choose 2)` pairs `i < j`. -/
theorem sum_lt_one (g : ℕ) : ∑ i : Fin g, ∑ j with i < j, 1 = g.choose 2 := by
  have h := sum_ne_eq_sum_lt fun _ _ : Fin g ↦ 1
  have h1 : ∀ i : Fin g, ∑ j with j ≠ i, 1 = g - 1 := fun i ↦ by
    rw [← card_eq_sum_ones, filter_ne', card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  simp only [h1, sum_const (b := g - 1), card_univ, Fintype.card_fin, smul_eq_mul,
    sum_add_distrib] at h
  rw [Nat.choose_two_right]
  omega

/-! ### The degrees and the number of edges -/

/-- `X_ii = 0`. -/
theorem entry_self (x : AdjMatrix g) (i : Fin g) : entry x i i = 0 := by
  simp [entry, x.2]

/-- The in-degrees add up to the number of edges. -/
theorem sum_inDegree (x : AdjMatrix g) : ∑ j, inDegree x j = edges x :=
  sum_comm

/-- The out-degrees add up to the number of edges. -/
theorem sum_outDegree (x : AdjMatrix g) : ∑ i, outDegree x i = edges x :=
  rfl

/-- The in-degrees add up to the number of edges, as real numbers. -/
theorem sum_cast_inDegree (x : AdjMatrix g) : ∑ j, (inDegree x j : ℝ) = edges x := by
  rw [← sum_inDegree, Nat.cast_sum]

/-- The out-degrees add up to the number of edges, as real numbers. -/
theorem sum_cast_outDegree (x : AdjMatrix g) : ∑ i, (outDegree x i : ℝ) = edges x := by
  rw [← sum_outDegree, Nat.cast_sum]

/-- `X_{++}` as a sum over the dyads. -/
theorem edges_eq_sum_lt (x : AdjMatrix g) :
    edges x = ∑ i, ∑ j with i < j, (entry x i j + entry x j i) := by
  rw [← sum_ne_eq_sum_lt, edges]
  refine sum_congr rfl fun i _ ↦ (sum_filter_of_ne fun j _ hj ↦ ?_).symm
  rintro rfl
  exact hj (entry_self x j)

/-! ### Sums over arrays -/

/-- The arrays with the diagonal `c` correspond to the families of dyads `(x_ij, x_ji)`, `i < j`. -/
def dyadEquiv (g : ℕ) (c : α) :
    {x : Fin g → Fin g → α // ∀ i, x i i = c} ≃
      ({e : Fin g × Fin g // e.1 < e.2} → α × α) where
  toFun x e := (x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1)
  invFun d := ⟨fun i j ↦ if h : i < j then (d ⟨(i, j), h⟩).1
    else if h : j < i then (d ⟨(j, i), h⟩).2 else c, fun i ↦ by simp⟩
  left_inv x := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp [x.2 i]
    · simp [h, h.not_gt]
  right_inv d := by
    funext e
    simp [e.2, e.2.not_gt]

section Sums

variable [CommSemiring R] [Fintype α]

/-- The sum over the arrays with diagonal `c` of a product over the dyads is the product over the
dyads of the sums over the values of one dyad. -/
theorem sum_prod_dyads (c : α) [Fintype {x : Fin g → Fin g → α // ∀ i, x i i = c}]
    (f : Fin g → Fin g → α → α → R) :
    ∑ y : {x : Fin g → Fin g → α // ∀ i, x i i = c},
        ∏ i, ∏ j with i < j, f i j (y.1 i j) (y.1 j i) =
      ∏ i, ∏ j with i < j, ∑ p : α × α, f i j p.1 p.2 := by
  classical
  rw [prod_lt_eq_prod_subtype, Fintype.prod_sum]
  refine Fintype.sum_equiv (dyadEquiv g c) _ _ fun y ↦ ?_
  rw [prod_lt_eq_prod_subtype]
  rfl

/-- If the dyads are independent, with the probability function `f i j` for the dyad `i < j`, a
statistic of one dyad has the expected value that it has under the law of that dyad. -/
theorem sum_prod_dyads_mul (c : α) [Fintype {x : Fin g → Fin g → α // ∀ i, x i i = c}]
    {f : Fin g → Fin g → α → α → R} (hf : ∀ i j, i < j → ∑ p : α × α, f i j p.1 p.2 = 1)
    {i j : Fin g} (hij : i < j) (φ : α → α → R) :
    ∑ y : {x : Fin g → Fin g → α // ∀ i, x i i = c},
        (∏ i, ∏ j with i < j, f i j (y.1 i j) (y.1 j i)) * φ (y.1 i j) (y.1 j i) =
      ∑ p : α × α, f i j p.1 p.2 * φ p.1 p.2 := by
  classical
  have h1 : ∀ h : Fin g → Fin g → R, (∀ i' j', i' < j' → (i', j') ≠ (i, j) → h i' j' = 1) →
      ∏ i, ∏ j with i < j, h i j = h i j := by
    intro h hh
    rw [prod_lt_eq_prod_subtype, Fintype.prod_eq_single ⟨(i, j), hij⟩]
    exact fun e he ↦ hh _ _ e.2 fun h' ↦ he (Subtype.ext h')
  let f' : Fin g → Fin g → α → α → R := fun i' j' a a' ↦
    f i' j' a a' * if (i', j') = (i, j) then φ a a' else 1
  have h2 := sum_prod_dyads c f'
  rw [h1 _ fun i' j' hlt hne ↦ by simp only [f', ite_eq_right hne, mul_one, hf i' j' hlt]] at h2
  simp only [f', ite_true] at h2
  rw [← h2]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [prod_mul_distrib]
  rw [h1 (fun i' j' ↦ if (i', j') = (i, j) then φ (y.1 i' j') (y.1 j' i') else 1)
    fun i' j' _ hne ↦ ite_eq_right hne, ite_eq_left rfl]

end Sums

/-! ### The probabilities of one dyad -/

/-- The probability that the dyad `(x_ij, x_ji)` is `(k, l)`: `m_ij`, `a_ij`, `a_ji` or `n_ij`. -/
def Tables.cell (t : Tables g) (i j : Fin g) (k l : Bool) : ℝ :=
  match k, l with
  | true, true => t.m i j
  | true, false => t.a i j
  | false, true => t.a j i
  | false, false => t.n i j

/-- The four probabilities of a dyad. -/
theorem Tables.sum_cell (t : Tables g) (i j : Fin g) (φ : Bool → Bool → ℝ) :
    ∑ p : Bool × Bool, t.cell i j p.1 p.2 * φ p.1 p.2 =
      t.m i j * φ true true + t.a i j * φ true false + t.a j i * φ false true +
        t.n i j * φ false false := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Tables.cell]
  ring

/-- The product of Eq. (13), as a product over the dyads. -/
theorem dyadProb_eq_prod (t : Tables g) (x : AdjMatrix g) :
    dyadProb t x = ∏ i, ∏ j with i < j, t.cell i j (x.1 i j) (x.1 j i) := by
  rw [dyadProb, prod_ne_eq_prod_lt]
  simp only [← prod_mul_distrib]
  refine prod_lt_congr fun i j _ ↦ ?_
  simp only [entry, Tables.cell]
  cases x.1 i j <;> cases x.1 j i <;> simp

/-- The probabilities of Eq. (13) add up to 1 when those of each dyad do. -/
theorem sum_dyadProb {t : Tables g}
    (ht : ∀ i j, i < j → t.m i j + t.a i j + t.a j i + t.n i j = 1) : ∑ x, dyadProb t x = 1 := by
  simp only [dyadProb_eq_prod]
  rw [sum_prod_dyads]
  refine prod_eq_one fun i _ ↦ prod_eq_one fun j hj ↦ ?_
  simpa [ht i j (by simpa using hj)] using t.sum_cell i j fun _ _ ↦ 1

/-- The expected value of a statistic of one dyad when the dyads are independent. -/
theorem sum_dyadProb_mul {t : Tables g}
    (ht : ∀ i j, i < j → t.m i j + t.a i j + t.a j i + t.n i j = 1) {i j : Fin g} (hij : i < j)
    (φ : Bool → Bool → ℝ) :
    ∑ x, dyadProb t x * φ (x.1 i j) (x.1 j i) =
      t.m i j * φ true true + t.a i j * φ true false + t.a j i * φ false true +
        t.n i j * φ false false := by
  simp only [dyadProb_eq_prod]
  rw [sum_prod_dyads_mul false (f := t.cell) _ hij φ, t.sum_cell]
  intro i j hij
  simpa [ht i j hij] using t.sum_cell i j fun _ _ ↦ 1

/-- `P(X_ij = 1) = m_ij + a_ij` when the dyads are independent. -/
theorem IsDyadLaw.sum_dyadProb_mul_entry {t : Tables g} (ht : IsDyadLaw t) (i j : Fin g) :
    ∑ y, dyadProb t y * (entry y i j : ℝ) = t.m i j + t.a i j := by
  have h1 : ∀ i j : Fin g, i < j → t.m i j + t.a i j + t.a j i + t.n i j = 1 := fun i j hij ↦
    ht.sum_eq_one i j hij.ne
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [entry] using sum_dyadProb_mul h1 h fun k _ ↦ (k.toNat : ℝ)
  · simp [entry_self, ht.diag]
  · rw [ht.m_comm]
    simpa [entry] using sum_dyadProb_mul h1 h fun _ l ↦ (l.toNat : ℝ)

/-- When `m_ij = p_ij p_ji`, `a_ij = p_ij q_ji` and `n_ij = q_ij q_ji`, the probability of `x` is a
product over the ordered pairs of distinct nodes. -/
theorem dyadProb_eq_prod_ne {t : Tables g} {p q : Fin g → Fin g → ℝ}
    (ht : ∀ i j, i ≠ j → t.m i j = p i j * p j i ∧ t.a i j = p i j * q j i ∧
      t.n i j = q i j * q j i) (x : AdjMatrix g) :
    dyadProb t x = ∏ i, ∏ j with j ≠ i, if x.1 i j then p i j else q i j := by
  rw [dyadProb_eq_prod, prod_ne_eq_prod_lt]
  refine prod_lt_congr fun i j hij ↦ ?_
  obtain ⟨h1, h2, h3⟩ := ht i j hij.ne
  obtain ⟨-, h4, -⟩ := ht j i hij.ne'
  cases x.1 i j <;> cases x.1 j i <;> simp only [Tables.cell, h1, h2, h3, h4, ite_true,
    Bool.false_eq_true, ite_false, mul_comm]

/-! ### The `p₁` distribution as a product over the dyads -/

/-- `k_ij` is positive. -/
theorem kappa_pos (π : Params g) (i j : Fin g) : 0 < kappa π i j := by
  unfold kappa
  positivity

/-- `k_ij = k_ji`. -/
theorem kappa_comm (π : Params g) (i j : Fin g) : kappa π i j = kappa π j i := by
  simp only [kappa]
  have h : π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j =
    π.ρ + 2 * π.θ + π.α j + π.α i + π.β j + π.β i := by ring
  rw [h]
  ring

/-- The arrays of Eqs. (22)–(24) satisfy Eq. (12) and the conventions of p. 39. -/
theorem isDyadLaw_tables (π : Params g) : IsDyadLaw (tables π) where
  m_comm i j := by
    simp only [tables, kappa_comm π i j, eq_comm (a := i)]
    congr 3
    ring
  n_comm i j := by simp only [tables, kappa_comm π i j, eq_comm (a := i)]
  diag i := by simp [tables]
  nonneg i j := by
    have := kappa_pos π i j
    simp only [tables]
    split_ifs
    · simp
    · exact ⟨by positivity, by positivity, by positivity⟩
  sum_eq_one i j hij := by
    have h := kappa_pos π i j
    simp only [tables, ite_eq_right hij, ite_eq_right hij.symm, kappa_comm π j i, ← add_div]
    rw [div_eq_one_iff_eq h.ne', kappa]
    ring

/-- The arrays of Eqs. (22)–(24) are positive off the diagonal. -/
theorem tables_pos (π : Params g) {i j : Fin g} (hij : i ≠ j) :
    0 < (tables π).m i j ∧ 0 < (tables π).a i j ∧ 0 < (tables π).n i j := by
  have := kappa_pos π i j
  simp only [tables, ite_eq_right hij]
  exact ⟨by positivity, by positivity, by positivity⟩

/-- `(m_ij n_ij) / (a_ij a_ji) = e^ρ` in the `p₁` distribution. -/
theorem tables_odds_ratio (π : Params g) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j * (tables π).n i j / ((tables π).a i j * (tables π).a j i) = Real.exp π.ρ := by
  have := kappa_pos π i j
  simp only [tables, ite_eq_right hij, ite_eq_right hij.symm, kappa_comm π j i]
  have h : π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j =
    π.ρ + (π.θ + π.α i + π.β j) + (π.θ + π.α j + π.β i) := by ring
  rw [h, Real.exp_add, Real.exp_add]
  field_simp

/-- `a_ij / n_ij = e^(θ + α_i + β_j)` in the `p₁` distribution. -/
theorem tables_odds (π : Params g) {i j : Fin g} (hij : i ≠ j) :
    (tables π).a i j / (tables π).n i j = Real.exp (π.θ + π.α i + π.β j) := by
  have := kappa_pos π i j
  simp only [tables, ite_eq_right hij]
  field_simp

/-- For `ρ = 0` the entries `X_ij` and `X_ji` are independent, and `θ + α_i + β_j` is the logarithm
of the odds of `X_ij = 1`. -/
theorem tables_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j = Real.sigmoid (π.θ + π.α i + π.β j) * Real.sigmoid (π.θ + π.α j + π.β i) ∧
      (tables π).a i j =
        Real.sigmoid (π.θ + π.α i + π.β j) * (1 - Real.sigmoid (π.θ + π.α j + π.β i)) ∧
      (tables π).n i j =
        (1 - Real.sigmoid (π.θ + π.α i + π.β j)) * (1 - Real.sigmoid (π.θ + π.α j + π.β i)) := by
  have h1 : Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j) =
      Real.exp (π.θ + π.α i + π.β j) * Real.exp (π.θ + π.α j + π.β i) := by
    rw [← Real.exp_add, hπ]
    ring_nf
  have h2 : kappa π i j = (1 + Real.exp (π.θ + π.α i + π.β j)) *
      (1 + Real.exp (π.θ + π.α j + π.β i)) := by
    rw [kappa, h1]
    ring
  simp only [tables, ite_eq_right hij, h1, h2, Real.one_sub_sigmoid]
  simp only [Real.sigmoid_eq_exp_div, div_mul_div_comm, mul_one, and_self]

/-- For `ρ = 0` the probability that `X_ij = 1` is `e^u / (1 + e^u)` for `u = θ + α_i + β_j`. -/
theorem tables_m_add_a_of_rho_eq_zero {π : Params g} (hπ : π.ρ = 0) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j + (tables π).a i j = Real.sigmoid (π.θ + π.α i + π.β j) := by
  obtain ⟨h1, h2, -⟩ := tables_of_rho_eq_zero hπ hij
  rw [h1, h2]
  ring

/-- `P(X_ij = 1)` in the `p₁` distribution, for `i ≠ j`, as a function of the reciprocity factor
`r = e^ρ` and of the factors `u = e^(θ + α_i + β_j)` and `v = e^(θ + α_j + β_i)` of the ties from
`i` to `j` and from `j` to `i`. -/
noncomputable def tieProb (r u v : ℝ) : ℝ := (u + r * u * v) / (1 + u + v + r * u * v)

/-- `P(X_ij = 1) = m_ij + a_ij`, in terms of the factors of the ties. -/
theorem tables_m_add_a (π : Params g) {i j : Fin g} (hij : i ≠ j) :
    (tables π).m i j + (tables π).a i j =
      tieProb (Real.exp π.ρ) (Real.exp (π.θ + π.α i + π.β j)) (Real.exp (π.θ + π.α j + π.β i)) := by
  have h : π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j =
    π.ρ + (π.θ + π.α i + π.β j) + (π.θ + π.α j + π.β i) := by ring
  simp only [tables, ite_eq_right hij, ← add_div, kappa, tieProb, h, Real.exp_add π.ρ,
    Real.exp_add (π.ρ + _)]
  rw [add_comm]

/-- A sum over all the pairs of nodes of a multiple of `x_ij` is over the pairs of distinct nodes,
since `x_ii = 0`. -/
theorem sum_mul_entry_eq (c : Fin g → Fin g → ℝ) (x : AdjMatrix g) :
    ∑ i, ∑ j, c i j * entry x i j = ∑ i, ∑ j with j ≠ i, c i j * (entry x i j : ℝ) := by
  refine sum_congr rfl fun i _ ↦ (sum_filter_of_ne ?_).symm
  rintro j - hj rfl
  simp [entry, x.2] at hj

/-- The exponent of Eq. (8) in terms of the entries of the adjacency matrix. -/
theorem log_weight (π : Params g) (x : AdjMatrix g) :
    Real.log (weight π x) = ∑ i, ∑ j with i < j, π.ρ * (entry x i j * entry x j i : ℝ) +
      ∑ i, ∑ j with j ≠ i, (π.θ + π.α i + π.β j) * (entry x i j : ℝ) := by
  rw [weight, Real.log_exp, ← sum_mul_entry_eq]
  simp only [mutuals, edges, outDegree, inDegree, add_mul, sum_add_distrib, mul_sum, Nat.cast_sum,
    Nat.cast_mul, add_assoc]
  rw [sum_comm (f := fun j i ↦ π.β j * (entry x i j : ℝ))]

/-- The weight of Eq. (8) is a product over the dyads. -/
theorem weight_eq_prod (π : Params g) (x : AdjMatrix g) :
    weight π x = ∏ i, ∏ j with i < j, kappa π i j * (tables π).cell i j (x.1 i j) (x.1 j i) := by
  have h : 0 < weight π x := Real.exp_pos _
  rw [← Real.exp_log h, log_weight, sum_ne_eq_sum_lt, ← sum_add_distrib]
  simp only [← sum_add_distrib, Real.exp_sum]
  refine prod_lt_congr fun i j hij ↦ ?_
  have hk := kappa_pos π i j
  simp only [entry, Tables.cell, tables, ite_eq_right hij.ne, ite_eq_right hij.ne',
    kappa_comm π j i]
  cases x.1 i j <;> cases x.1 j i <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
    Nat.cast_zero, mul_one, mul_zero, add_zero, zero_add, Real.exp_zero, mul_div_cancel₀ _ hk.ne']
  congr 1
  ring

/-- The sum of the weights of Eq. (8) is the product of the `k_ij`. -/
theorem sum_weight (π : Params g) : ∑ x, weight π x = ∏ i, ∏ j with i < j, kappa π i j := by
  have h : ∀ x : AdjMatrix g, weight π x =
      (∏ i, ∏ j with i < j, kappa π i j) * dyadProb (tables π) x := fun x ↦ by
    rw [weight_eq_prod, dyadProb_eq_prod]
    simp only [prod_mul_distrib]
  simp only [h, ← mul_sum]
  rw [sum_dyadProb fun i j hij ↦ (isDyadLaw_tables π).sum_eq_one i j hij.ne, mul_one]

/-- The `p₁` distribution is the product of Eq. (13) with the probabilities of Eqs. (22)–(24). -/
theorem p1_eq_dyadProb (π : Params g) (x : AdjMatrix g) : p1 π x = dyadProb (tables π) x := by
  have h : (∏ i, ∏ j with i < j, kappa π i j) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ prod_ne_zero_iff.2 fun j _ ↦ (kappa_pos π i j).ne'
  rw [p1, normalizer, sum_weight, weight_eq_prod, dyadProb_eq_prod]
  simp only [prod_mul_distrib]
  field_simp

/-- The `p₁` distribution is positive. -/
theorem p1_pos (π : Params g) (x : AdjMatrix g) : 0 < p1 π x :=
  mul_pos (Real.exp_pos _) (inv_pos.2 (sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨x, mem_univ x⟩))

/-- The probabilities of the `p₁` distribution add up to 1. -/
theorem sum_p1 (π : Params g) : ∑ x, p1 π x = 1 := by
  simp only [p1_eq_dyadProb]
  exact sum_dyadProb fun i j hij ↦ (isDyadLaw_tables π).sum_eq_one i j hij.ne

/-- The expected value of a statistic of the dyad `i < j` under the `p₁` distribution. -/
theorem expect_dyad (π : Params g) {i j : Fin g} (hij : i < j) (φ : Bool → Bool → ℝ) :
    expect π (fun x ↦ φ (x.1 i j) (x.1 j i)) =
      (tables π).m i j * φ true true + (tables π).a i j * φ true false +
        (tables π).a j i * φ false true + (tables π).n i j * φ false false := by
  simp only [expect, p1_eq_dyadProb]
  exact sum_dyadProb_mul (fun i j hij ↦ (isDyadLaw_tables π).sum_eq_one i j hij.ne) hij φ

/-- The expected value under the `p₁` distribution is additive over finite sums. -/
theorem expect_sum {ι : Type*} (π : Params g) (s : Finset ι) (f : ι → AdjMatrix g → ℝ) :
    expect π (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, expect π (f i) := by
  simp only [expect, mul_sum]
  exact sum_comm

/-- `P(X_ij = X_ji = 1) = m_ij` under the `p₁` distribution. -/
theorem expect_entry_mul (π : Params g) (i j : Fin g) :
    expect π (fun x ↦ (entry x i j * entry x j i : ℝ)) = (tables π).m i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [entry] using expect_dyad π h fun k l ↦ (k.toNat * l.toNat : ℝ)
  · simp [expect, entry, tables, fun x : AdjMatrix g ↦ x.2 i]
  · rw [(isDyadLaw_tables π).m_comm]
    simpa [entry, mul_comm] using expect_dyad π h fun k l ↦ (k.toNat * l.toNat : ℝ)

/-- `P(X_ij = 1) = m_ij + a_ij` under the `p₁` distribution. -/
theorem expect_entry (π : Params g) (i j : Fin g) :
    expect π (fun x ↦ (entry x i j : ℝ)) = (tables π).m i j + (tables π).a i j := by
  simp only [expect, p1_eq_dyadProb]
  exact (isDyadLaw_tables π).sum_dyadProb_mul_entry i j

end Holland1981
