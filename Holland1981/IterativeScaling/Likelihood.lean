module

public import Holland1981.IterativeScaling.Limits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The likelihood at the limits of the arrays

Let `t` be a limit of arrays of a submodel. If `t` has the observed values of the statistics of the
submodel, the likelihood of a member of the submodel is at most that of `t`, by Gibbs' inequality.
Conversely, if `t` attains the least upper bound of the likelihood, the derivatives of the
likelihood in the directions of the submodel vanish at `t`, and these are the likelihood equations. -/

@[expose] public section

namespace Holland1981

open Finset Filter Topology

variable {g : ℕ} {B R : Prop} {x : AdjMatrix g} {t t' : Tables g}

/-! ### The logarithm of the likelihood -/

/-- The logarithms of the arrays of Eqs. (22)–(24), weighted by an array `t` that satisfies
Eq. (12), depend on `t` through the sufficient statistics only. -/
theorem IsDyadLaw.sum_log_tables_mul (ht : IsDyadLaw t) (π : Params g) :
    ∑ c : Cell g, Real.log ((tables π).get c.2 c.1.1.1 c.1.1.2) * t.cells c =
      π.ρ * ∑ i, ∑ j with i < j, t.m i j + ∑ i, (π.θ + π.α i) * ∑ j, (t.m i j + t.a i j) +
        ∑ j, π.β j * ∑ i, (t.m i j + t.a i j) -
        1 / 2 * ∑ i, ∑ j, if i = j then 0 else Real.log (kappa π i j) := by
  let η : Fin g → Fin g → ℝ := fun i j ↦ π.θ + π.α i + π.β j
  let A : Fin g → Fin g → ℝ := fun i j ↦
    -(η i j * t.m i j / 2) - Real.log (kappa π i j) * t.a i j / 2
  have h1 : ∀ i j, Real.log ((tables π).get .mutual i j) * (t.m i j / 2) +
      Real.log ((tables π).get .asymmetric i j) * t.a i j +
        Real.log ((tables π).get .null i j) * (t.n i j / 2) =
      π.ρ * (1 / 2 * t.m i j) + (π.θ + π.α i) * (t.m i j + t.a i j) +
        π.β j * (t.m i j + t.a i j) - 1 / 2 * (if i = j then 0 else Real.log (kappa π i j)) +
          (A i j - A j i) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [ht.diag]
    · have hκ := (kappa_pos π i j).ne'
      simp only [Tables.get, tables, ite_eq_right hij, A, η, kappa_comm π j i, ht.m_comm j i]
      rw [Real.log_div (Real.exp_ne_zero _) hκ, Real.log_div (Real.exp_ne_zero _) hκ,
        Real.log_div one_ne_zero hκ, Real.log_exp, Real.log_exp, Real.log_one]
      have h2 := ht.sum_eq_one i j hij
      linear_combination (-(1 / 2) * Real.log (kappa π i j)) * h2
  rw [Holland1981.sum_cells (fun c i j ↦ Real.log ((tables π).get c i j)) ht.isSymm,
    sum_lt_eq_half ht.m_comm fun i ↦ (ht.diag i).1]
  have h2 : ∀ P Q S K : Fin g → Fin g → ℝ,
      ∑ i, ∑ j, (P i j + Q i j + S i j - K i j + (A i j - A j i)) =
        ∑ i, ∑ j, P i j + ∑ i, ∑ j, Q i j + ∑ j, ∑ i, S i j - ∑ i, ∑ j, K i j := by
    intro P Q S K
    simp only [sum_add_distrib, sum_sub_distrib]
    rw [sum_comm (f := fun i j ↦ A j i), sub_self, add_zero, sum_comm (f := fun j i ↦ S i j)]
  simp only [h1]
  rw [h2 (fun i j ↦ π.ρ * (1 / 2 * t.m i j)) (fun i j ↦ (π.θ + π.α i) * (t.m i j + t.a i j))
    (fun i j ↦ π.β j * (t.m i j + t.a i j))
    (fun i j ↦ 1 / 2 * if i = j then 0 else Real.log (kappa π i j))]
  simp only [mul_sum]

/-- The array of the observed dyads has the observed values of the statistics. -/
theorem hasMargins_observed (x : AdjMatrix g) (B R : Prop) : HasMargins x B R (observed x) where
  outDegree_eq i := (sum_observed_row x i).symm
  inDegree_eq _ j := (sum_observed_column x j).symm
  mutuals_eq _ := by simp [observed, mutuals]

/-- Two arrays with the same values of the statistics of a submodel give the same weighted sum of
the logarithms of a member of the submodel. -/
theorem HasMargins.sum_log_tables_mul_eq (h : HasMargins x B R t) (h' : HasMargins x B R t')
    (ht : IsDyadLaw t) (ht' : IsDyadLaw t') {π : Params g} (hπ : π ∈ submodel g B R) :
    ∑ c : Cell g, Real.log ((tables π).get c.2 c.1.1.1 c.1.1.2) * t.cells c =
      ∑ c : Cell g, Real.log ((tables π).get c.2 c.1.1.1 c.1.1.2) * t'.cells c := by
  have h1 : π.ρ * ∑ i, ∑ j with i < j, t.m i j = π.ρ * ∑ i, ∑ j with i < j, t'.m i j := by
    by_cases hR : R
    · rw [← h.mutuals_eq hR, ← h'.mutuals_eq hR]
    · simp [hπ.2 hR]
  have h2 : ∑ j, π.β j * ∑ i, (t.m i j + t.a i j) = ∑ j, π.β j * ∑ i, (t'.m i j + t'.a i j) := by
    by_cases hB : B
    · simp only [← h.inDegree_eq hB, ← h'.inDegree_eq hB]
    · simp [hπ.1 hB]
  simp only [ht.sum_log_tables_mul, ht'.sum_log_tables_mul, h1, h2, ← h.outDegree_eq,
    ← h'.outDegree_eq]

/-- The logarithm of the likelihood. -/
theorem log_p1 (π : Params g) (x : AdjMatrix g) :
    Real.log (p1 π x) = ∑ c : Cell g, Real.log ((tables π).get c.2 c.1.1.1 c.1.1.2) *
      (observed x).cells c := by
  have h1 : Real.log (∏ i, ∏ j with i < j, kappa π i j) =
      1 / 2 * ∑ i, ∑ j, if i = j then 0 else Real.log (kappa π i j) := by
    rw [← sum_lt_eq_half (f := fun i j ↦ if i = j then 0 else Real.log (kappa π i j))
      (fun i j ↦ by simp only [eq_comm (a := i), kappa_comm π i j]) (by simp),
      Real.log_prod fun i _ ↦ prod_ne_zero_iff.2 fun j _ ↦ (kappa_pos π i j).ne']
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_prod fun j _ ↦ (kappa_pos π i j).ne']
    exact sum_congr rfl fun j hj ↦ (ite_eq_right (mem_filter.1 hj).2.ne).symm
  have h2 : (0 : ℝ) < ∏ i, ∏ j with i < j, kappa π i j :=
    prod_pos fun i _ ↦ prod_pos fun j _ ↦ kappa_pos π i j
  have h3 := hasMargins_observed x True True
  rw [(isDyadLaw_observed x).sum_log_tables_mul, p1, normalizer, sum_weight, weight,
    Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero h2.ne'), Real.log_inv, h1, Real.log_exp,
    ← h3.mutuals_eq trivial]
  simp only [← h3.outDegree_eq, ← h3.inDegree_eq trivial, add_mul, sum_add_distrib, ← mul_sum]
  have h4 : (edges x : ℝ) = ∑ i, (outDegree x i : ℝ) := by
    simp only [edges, outDegree, Nat.cast_sum]
  rw [h4]
  ring

/-! ### Limits of members of a submodel -/

/-- The arrays of members of a submodel converge to `t`. -/
def IsLimitOf (B R : Prop) (π : ℕ → Params g) (t : Tables g) : Prop :=
  (∀ n, π n ∈ submodel g B R) ∧
    ∀ i j, Tendsto (fun n ↦ (tables (π n)).m i j) atTop (𝓝 (t.m i j)) ∧
      Tendsto (fun n ↦ (tables (π n)).a i j) atTop (𝓝 (t.a i j)) ∧
      Tendsto (fun n ↦ (tables (π n)).n i j) atTop (𝓝 (t.n i j))

variable {π : ℕ → Params g}

/-- A limit of arrays of members of a submodel satisfies Eq. (12). -/
theorem IsLimitOf.isDyadLaw (h : IsLimitOf B R π t) : IsDyadLaw t :=
  IsDyadLaw.of_tendsto (fun _ ↦ isDyadLaw_tables _) h.2

/-- Each entry of the arrays converges. -/
theorem IsLimitOf.tendsto_get (h : IsLimitOf B R π t) (c : DyadKind) (i j : Fin g) :
    Tendsto (fun n ↦ (tables (π n)).get c i j) atTop (𝓝 (t.get c i j)) := by
  cases c
  exacts [(h.2 i j).1, (h.2 i j).2.1, (h.2 i j).2.2]

/-- The likelihoods converge. -/
theorem IsLimitOf.tendsto_p1 (h : IsLimitOf B R π t) (y : AdjMatrix g) :
    Tendsto (fun n ↦ p1 (π n) y) atTop (𝓝 (dyadProb t y)) := by
  simp only [p1_eq_dyadProb, dyadProb]
  exact ((tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ (h.2 i j).1.pow _).mul
    (tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ (h.2 i j).2.1.pow _)).mul
    (tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ (h.2 i j).2.2.pow _)

/-- **Gibbs' inequality.** A limit `t` of members of a submodel that has the observed values of the
statistics of the submodel gives `x` at least the likelihood of every member of the submodel. -/
theorem IsLimitOf.p1_le (h : IsLimitOf B R π t) (hx : HasMargins x B R t) {π' : Params g}
    (hπ' : π' ∈ submodel g B R) : p1 π' x ≤ dyadProb t x := by
  have ht := h.isDyadLaw
  have h1 : ∀ {π : Params g}, π ∈ submodel g B R → p1 π x = Real.exp
      (∑ c : Cell g, Real.log ((tables π).get c.2 c.1.1.1 c.1.1.2) * t.cells c) := by
    intro π hπ
    rw [← Real.exp_log (p1_pos π x), log_p1, (hasMargins_observed x B R).sum_log_tables_mul_eq hx
      (isDyadLaw_observed x) ht hπ]
  have h2 : Tendsto (fun n ↦ p1 (π n) x) atTop (𝓝 (Real.exp
      (∑ c : Cell g, Real.log (t.get c.2 c.1.1.1 c.1.1.2) * t.cells c))) := by
    simp only [fun n ↦ h1 (h.1 n)]
    refine (Real.continuous_exp.tendsto _).comp (tendsto_finsetSum _ fun c _ ↦ ?_)
    by_cases hc : t.get c.2 c.1.1.1 c.1.1.2 = 0
    · simp [Tables.cells, hc]
    · exact ((h.tendsto_get _ _ _).log hc).mul_const _
  rw [tendsto_nhds_unique (h.tendsto_p1 x) h2, h1 hπ', Real.exp_le_exp, ← sub_nonpos,
    ← sum_sub_distrib]
  have h3 : ∀ c : Cell g, Real.log ((tables π').get c.2 c.1.1.1 c.1.1.2) * t.cells c -
      Real.log (t.get c.2 c.1.1.1 c.1.1.2) * t.cells c ≤ (tables π').cells c - t.cells c := by
    intro c
    have hb := c.2.base_pos
    have hp : 0 < (tables π').get c.2 c.1.1.1 c.1.1.2 :=
      pos_of_mul_pos_right (cells_tables_pos π' c) hb.le
    have h0 : 0 ≤ t.get c.2 c.1.1.1 c.1.1.2 :=
      nonneg_of_mul_nonneg_right (Tables.cells_nonneg ht.nonneg c) hb
    rcases h0.eq_or_lt with h0 | h0
    · simp only [Tables.cells, ← h0, mul_zero, sub_zero]
      positivity
    · have h4 := Real.log_le_sub_one_of_pos (div_pos hp h0)
      rw [Real.log_div hp.ne' h0.ne'] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos hb h0).le
      simp only [Tables.cells]
      calc _ = _ := (sub_mul _ _ _).symm
        _ ≤ _ := h5
        _ = _ := by field_simp
  refine (sum_le_sum fun c _ ↦ h3 c).trans ?_
  rw [sum_sub_distrib, (isDyadLaw_tables π').sum_cells, ht.sum_cells, sub_self]

/-- Two limits of members of a submodel with the observed values of its statistics are equal. -/
theorem IsLimitOf.unique {π' : ℕ → Params g} (h : IsLimitOf B R π t) (h' : IsLimitOf B R π' t')
    (hx : HasMargins x B R t) (hx' : HasMargins x B R t') : t = t' := by
  have ht := h.isDyadLaw
  have ht' := h'.isDyadLaw
  have h1 : ∀ {π : Params g}, π ∈ submodel g B R → ∑ c : Cell g, (t.cells c - t'.cells c) *
      (Real.log ((tables π).cells c) - Real.log c.2.base) = 0 := by
    intro π hπ
    have h2 : ∀ c : Cell g, Real.log ((tables π).cells c) - Real.log c.2.base =
        Real.log ((tables π).get c.2 c.1.1.1 c.1.1.2) := fun c ↦ by
      have hb := c.2.base_pos
      rw [Tables.cells, Real.log_mul hb.ne' (pos_of_mul_pos_right (cells_tables_pos π c) hb.le).ne',
        add_sub_cancel_left]
    simp only [h2, sub_mul, sum_sub_distrib, sub_eq_zero]
    simpa only [mul_comm] using hx.sum_log_tables_mul_eq hx' ht ht' hπ
  have h2 : t.cells = t'.cells := GeneralizedIterativeScaling.eq_of_tendsto
    (q₀ := fun c ↦ c.2.base) (by rw [ht.sum_cells, ht'.sum_cells])
    (fun n c ↦ cells_tables_pos (π n) c) (fun n c ↦ cells_tables_pos (π' n) c)
    ((tendsto_cells_iff (fun n ↦ (isDyadLaw_tables _).isSymm) ht.isSymm).2 h.2)
    ((tendsto_cells_iff (fun n ↦ (isDyadLaw_tables _).isSymm) ht'.isSymm).2 h'.2)
    (fun n ↦ h1 (h.1 n)) (fun n ↦ h1 (h'.1 n))
  exact Tables.eq_of_cells ht.isSymm ht'.isSymm h2

/-! ### The likelihood equations at the least upper bound -/

/-- The parameters `π + s δ`. -/
def Params.tilt (π δ : Params g) (s : ℝ) : Params g where
  ρ := π.ρ + s * δ.ρ
  θ := π.θ + s * δ.θ
  α i := π.α i + s * δ.α i
  β j := π.β j + s * δ.β j

/-- A submodel contains the lines in its directions. -/
theorem tilt_mem_submodel {π δ : Params g} (hπ : π ∈ submodel g B R) (hδ : δ ∈ submodel g B R)
    (s : ℝ) : π.tilt δ s ∈ submodel g B R :=
  ⟨fun h j ↦ by simp [Params.tilt, hπ.1 h, hδ.1 h], fun h ↦ by simp [Params.tilt, hπ.2 h, hδ.2 h]⟩

/-- The weight of Eq. (8) for the parameters `π + s δ`. -/
theorem weight_tilt (π δ : Params g) (s : ℝ) (y : AdjMatrix g) :
    weight (π.tilt δ s) y = weight π y * Real.exp (s * Real.log (weight δ y)) := by
  simp only [weight, Real.log_exp, ← Real.exp_add, Params.tilt, add_mul, sum_add_distrib, mul_add,
    mul_sum, mul_assoc]
  congr 1
  ring

/-- The likelihood of `π + s δ`. -/
theorem p1_tilt_mul (π δ : Params g) (s : ℝ) (y : AdjMatrix g) :
    p1 (π.tilt δ s) y * ∑ z, p1 π z * Real.exp (s * Real.log (weight δ z)) =
      p1 π y * Real.exp (s * Real.log (weight δ y)) := by
  have h1 : ∑ z, p1 π z * Real.exp (s * Real.log (weight δ z)) =
      normalizer π * ∑ z, weight (π.tilt δ s) z := by
    rw [mul_sum]
    exact sum_congr rfl fun z _ ↦ by rw [weight_tilt, p1]; ring
  have h2 : ∑ z, weight (π.tilt δ s) z ≠ 0 :=
    (sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨y, mem_univ y⟩).ne'
  rw [h1, p1, p1, mul_right_comm (weight π y), ← weight_tilt,
    show normalizer (π.tilt δ s) = (∑ z, weight (π.tilt δ s) z)⁻¹ from rfl]
  field_simp

/-- If a limit `t` of members of a submodel gives `x` the least upper bound of the likelihood, the
statistic of each direction of the submodel has the observed value as its mean under `t`. -/
theorem IsLimitOf.sum_dyadProb_mul_eq (h : IsLimitOf B R π t)
    (hx : ∀ π' ∈ submodel g B R, p1 π' x ≤ dyadProb t x) {δ : Params g}
    (hδ : δ ∈ submodel g B R) :
    ∑ y, dyadProb t y * Real.log (weight δ y) = Real.log (weight δ x) := by
  set T : AdjMatrix g → ℝ := fun y ↦ Real.log (weight δ y) with hT
  have hD : 0 < dyadProb t x := (p1_pos _ x).trans_le (hx _ (h.1 0))
  have h1 : ∀ s, Real.exp (s * T x) ≤ ∑ y, dyadProb t y * Real.exp (s * T y) := by
    intro s
    refine le_of_mul_le_mul_left (le_of_tendsto_of_tendsto' ((h.tendsto_p1 x).mul_const _)
      ((tendsto_finsetSum univ fun y _ ↦ (h.tendsto_p1 y).mul_const (Real.exp (s * T y))).const_mul
        (dyadProb t x)) fun n ↦ ?_) hD
    rw [← p1_tilt_mul (π n) δ s x]
    exact mul_le_mul_of_nonneg_right (hx _ (tilt_mem_submodel (h.1 n) hδ s))
      (sum_nonneg fun y _ ↦ mul_nonneg (p1_pos _ y).le (Real.exp_pos _).le)
  let φ : ℝ → ℝ := fun s ↦ ∑ y, dyadProb t y * Real.exp (s * (T y - T x))
  have hsum : ∑ y, dyadProb t y = 1 := sum_dyadProb fun i j hij ↦ h.isDyadLaw.sum_eq_one i j hij.ne
  have h2 : ∀ s, φ 0 ≤ φ s := by
    intro s
    have h3 : φ s = Real.exp (-(s * T x)) * ∑ y, dyadProb t y * Real.exp (s * T y) := by
      simp only [φ, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    have h4 := mul_le_mul_of_nonneg_left (h1 s) (Real.exp_pos (-(s * T x))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← h3] at h4
    simpa [φ, hsum] using h4
  have h3 : HasDerivAt φ (∑ y, dyadProb t y * (T y - T x)) 0 := by
    refine HasDerivAt.fun_sum fun y _ ↦ HasDerivAt.const_mul _ ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (T y - T x)).exp
  have h4 := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall h2) h3
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul] at h4
  exact sub_eq_zero.1 h4

/-- The mean of `X_ij` when the dyads are independent. -/
theorem IsDyadLaw.sum_dyadProb_mul_entry (ht : IsDyadLaw t) (i j : Fin g) :
    ∑ y, dyadProb t y * (entry y i j : ℝ) = t.m i j + t.a i j := by
  have h1 : ∀ i j : Fin g, i < j → t.m i j + t.a i j + t.a j i + t.n i j = 1 := fun i j hij ↦
    ht.sum_eq_one i j hij.ne
  rcases lt_trichotomy i j with h | rfl | h
  · simpa [entry] using sum_dyadProb_mul h1 h fun k _ ↦ (k.toNat : ℝ)
  · simp [entry_self, ht.diag]
  · rw [ht.m_comm]
    simpa [entry] using sum_dyadProb_mul h1 h fun _ l ↦ (l.toNat : ℝ)

/-- The likelihood equations hold at a limit of members of the submodel that gives `x` the least
upper bound of the likelihood. -/
theorem IsLimitOf.hasMargins (h : IsLimitOf B R π t)
    (hx : ∀ π' ∈ submodel g B R, p1 π' x ≤ dyadProb t x) : HasMargins x B R t := by
  have ht := h.isDyadLaw
  refine ⟨fun i ↦ ?_, fun hB j ↦ ?_, fun hR ↦ ?_⟩
  · have h1 := h.sum_dyadProb_mul_eq hx (δ := ⟨0, 0, Pi.single i 1, 0⟩)
      ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    simp only [weight, Real.log_exp, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true, Pi.zero_apply, sum_const_zero, zero_add, add_zero] at h1
    rw [← h1]
    simp only [outDegree, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ ht.sum_dyadProb_mul_entry i j
  · have h1 := h.sum_dyadProb_mul_eq hx (δ := ⟨0, 0, 0, Pi.single j 1⟩)
      ⟨fun hB' ↦ absurd hB hB', fun _ ↦ rfl⟩
    simp only [weight, Real.log_exp, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
      mem_univ, ite_true, Pi.zero_apply, sum_const_zero, zero_add, add_zero] at h1
    rw [← h1]
    simp only [inDegree, Nat.cast_sum, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ ht.sum_dyadProb_mul_entry i j
  · have h1 := h.sum_dyadProb_mul_eq hx (δ := ⟨1, 0, 0, 0⟩)
      ⟨fun _ _ ↦ rfl, fun hR' ↦ absurd hR hR'⟩
    simp only [weight, Real.log_exp, one_mul, zero_mul, Pi.zero_apply, sum_const_zero,
      add_zero] at h1
    rw [← h1]
    simp only [mutuals, Nat.cast_sum, Nat.cast_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    have h2 := sum_dyadProb_mul (fun i j hij ↦ ht.sum_eq_one i j hij.ne) (mem_filter.1 hj).2
      fun k l ↦ (k.toNat * l.toNat : ℝ)
    simpa [entry] using h2

end Holland1981
