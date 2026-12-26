module

public import Holland1981.P1
public import Holland1981.Bivariate.Artifact

/-! # Section 5: a generalization

The bivariate distribution `p₁(x, y)` of two relationships on the same nodes. -/

@[expose] public section

namespace Holland1981

open Finset Filter MeasureTheory ProbabilityTheory

variable {g : ℕ} {Ω : Type*}

/-! ### Independent relationships -/

/-- **Eq. (67)** (`holland1981:eq:67`), p. 48: if `X` and `Y` are independent with `p₁`
distributions, their joint distribution has the exponential form of Eq. (67). The factor `k` is the
product of the two normalizing constants. -/
theorem equation67 [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → AdjMatrix g} (π₁ π₂ : Params g)
    (hXY : IndepFun X Y P) (hX : ∀ x, P.real {ω | X ω = x} = p1 π₁ x)
    (hY : ∀ y, P.real {ω | Y ω = y} = p1 π₂ y) (x y : AdjMatrix g) :
    P.real {ω | X ω = x ∧ Y ω = y} =
      Real.exp (π₁.ρ * mutuals x + π₂.ρ * mutuals y + π₁.θ * edges x + π₂.θ * edges y +
        ∑ i, π₁.α i * outDegree x i + ∑ i, π₂.α i * outDegree y i +
        ∑ j, π₁.β j * inDegree x j + ∑ j, π₂.β j * inDegree y j) *
        (normalizer π₁ * normalizer π₂) := by
  have h : P.real {ω | X ω = x ∧ Y ω = y} = p1 π₁ x * p1 π₂ y := by
    rw [← hX, ← hY]
    have h1 := hXY.measure_inter_preimage_eq_mul {x} {y} (measurableSet_singleton x)
      (measurableSet_singleton y)
    exact (congrArg ENNReal.toReal h1).trans ENNReal.toReal_mul
  rw [h, p1, p1, weight, weight, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- The covariance of the entries of `x` and `y`, over the ordered pairs of distinct nodes. -/
noncomputable def entryCovariance (x y : AdjMatrix g) : ℝ :=
  (∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) * entry y i j) / (g * (g - 1)) -
    edges x / (g * (g - 1)) * (edges y / (g * (g - 1)))

/-- The expected covariance of the entries of `X` and `Y`, when these are independent with `p₁`
distributions. -/
noncomputable def expectEntryCovariance (π₁ π₂ : Params g) : ℝ :=
  ∑ x, ∑ y, p1 π₁ x * p1 π₂ y * entryCovariance x y

/-- The expected covariance in terms of the probabilities of the ties. -/
private theorem expectEntryCovariance_eq (π₁ π₂ : Params g) :
    expectEntryCovariance π₁ π₂ =
      (∑ i, ∑ j with j ≠ i, ((tables π₁).m i j + (tables π₁).a i j) *
          ((tables π₂).m i j + (tables π₂).a i j)) / (g * (g - 1)) -
        (∑ i, ∑ j with j ≠ i, ((tables π₁).m i j + (tables π₁).a i j)) / (g * (g - 1)) *
          ((∑ i, ∑ j with j ≠ i, ((tables π₂).m i j + (tables π₂).a i j)) / (g * (g - 1))) := by
  have h1 : ∀ x : AdjMatrix g, (edges x : ℝ) = ∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) := fun x ↦ by
    simpa [edges] using sum_mul_entry_eq (fun _ _ ↦ 1) x
  have h2 : ∀ π : Params g, ∑ x, p1 π x * edges x =
      ∑ i, ∑ j with j ≠ i, ((tables π).m i j + (tables π).a i j) := fun π ↦ by
    simp only [h1, ← expect_entry, ← expect_sum]
    rfl
  have h3 : ∑ x, ∑ y, p1 π₁ x * p1 π₂ y * ∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) * entry y i j =
      ∑ i, ∑ j with j ≠ i, ((tables π₁).m i j + (tables π₁).a i j) *
        ((tables π₂).m i j + (tables π₂).a i j) := by
    have hl : ∀ (c : ℝ) f, expect π₂ (fun y ↦ c * f y) = c * expect π₂ f := fun c f ↦ by
      simp only [expect, mul_sum, mul_left_comm]
    have hr : ∀ (c : ℝ) f, expect π₁ (fun x ↦ f x * c) = expect π₁ f * c := fun c f ↦ by
      simp only [expect, sum_mul, mul_assoc]
    simp only [← expect_entry, ← hr, ← hl, ← expect_sum]
    simp only [expect, mul_sum, mul_assoc]
  have h4 : ∀ x y, p1 π₁ x * p1 π₂ y * entryCovariance x y =
      p1 π₁ x * p1 π₂ y * (∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) * entry y i j) / (g * (g - 1)) -
        p1 π₁ x * edges x / (g * (g - 1)) * (p1 π₂ y * edges y / (g * (g - 1))) := fun x y ↦ by
    rw [entryCovariance]
    ring
  simp only [expectEntryCovariance, h4, sum_sub_distrib, ← sum_div, ← sum_mul_sum, h2, h3]

/-- **p. 48** (`holland1981:artifact`): if the attractiveness parameters of two independent digraphs
are the same and are not all equal, the entries in `X` and `Y` exhibit an apparent positive
correlation. Here the productivity parameters are zero, and the reciprocity and density parameters
are arbitrary. -/
theorem expectEntryCovariance_pos {ρ₁ ρ₂ θ₁ θ₂ : ℝ} {β : Fin g → ℝ} (hβ : ∃ i j, β i ≠ β j) :
    0 < expectEntryCovariance ⟨ρ₁, θ₁, 0, β⟩ ⟨ρ₂, θ₂, 0, β⟩ := by
  -- the probability of a tie from a node with parameter `a` to one with parameter `b`
  let F : ℝ → ℝ → ℝ → ℝ → ℝ := fun ρ θ a b ↦
    tieProb (Real.exp ρ) (Real.exp (θ + b)) (Real.exp (θ + a))
  have h1 : ∀ ρ θ, ∀ i j, i ≠ j → (tables (⟨ρ, θ, 0, β⟩ : Params g)).m i j +
      (tables (⟨ρ, θ, 0, β⟩ : Params g)).a i j = F ρ θ (β i) (β j) := fun ρ θ i j hij ↦ by
    simp [tables_m_add_a _ hij, F]
  have h0 : ∀ ρ θ a b, 0 ≤ F ρ θ a b := fun ρ θ a b ↦
    tieProb_nonneg (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
  have hm : ∀ ρ θ b, Monotone fun a ↦ F ρ θ a b + F ρ θ b a := fun ρ θ b a a' h ↦ by
    simpa only [F, add_comm] using tieProb_add_tieProb_le (Real.exp_pos ρ) (Real.exp_pos (θ + a))
      (Real.exp_pos (θ + b)) (Real.exp_le_exp.2 (add_le_add_right h θ))
  have hs : ∀ ρ θ a b, a < b → F ρ θ b a < F ρ θ a b := fun ρ θ a b h ↦
    tieProb_lt_tieProb (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
      (Real.exp_lt_exp.2 (add_lt_add_right h θ))
  have hN : (0 : ℝ) < g * (g - 1) := by
    obtain ⟨i, j, hij⟩ := hβ
    have hg : 1 < g := by
      by_contra hg
      have : Subsingleton (Fin g) := Fin.subsingleton_iff_le_one.2 (not_lt.1 hg)
      exact hij (congrArg β (Subsingleton.elim i j))
    have : (1 : ℝ) < g := by exact_mod_cast hg
    exact mul_pos (by linarith) (by linarith)
  have h := sum_ne_mul_sum_ne_lt hβ (h0 ρ₁ θ₁) (h0 ρ₂ θ₂) (hm ρ₁ θ₁) (hm ρ₂ θ₂) (hs ρ₁ θ₁)
    (hs ρ₂ θ₂)
  rw [expectEntryCovariance_eq, Fintype.sum_ne_congr (h1 ρ₁ θ₁), Fintype.sum_ne_congr (h1 ρ₂ θ₂),
    Fintype.sum_ne_congr fun i j hij ↦ congrArg₂ (· * ·) (h1 ρ₁ θ₁ i j hij) (h1 ρ₂ θ₂ i j hij),
    sub_pos, div_mul_div_comm, div_lt_div_iff₀ (mul_pos hN hN) hN]
  calc _ < _ := mul_lt_mul_of_pos_right h hN
    _ = _ := by ring

/-- **p. 48** (`holland1981:artifact:wide`): with arbitrary productivity parameters, the apparent
correlation of `X` and `Y` is positive when the common attractiveness parameters vary widely: for
`β_j = t b_j`, with nonzero `b_j`, some positive and some negative, once `t` is large. -/
theorem eventually_expectEntryCovariance_pos (ρ₁ ρ₂ θ₁ θ₂ : ℝ) (α₁ α₂ : Fin g → ℝ) {b : Fin g → ℝ}
    (hb : ∀ j, b j ≠ 0) (hpos : ∃ j, 0 < b j) (hneg : ∃ j, b j < 0) :
    ∀ᶠ t : ℝ in atTop, 0 < expectEntryCovariance ⟨ρ₁, θ₁, α₁, t • b⟩ ⟨ρ₂, θ₂, α₂, t • b⟩ := by
  let I : Fin g → ℝ := fun j ↦ if 0 < b j then 1 else 0
  have h1 : ∀ ρ θ (α : Fin g → ℝ), ∀ i j, i ≠ j → Tendsto (fun t : ℝ ↦
      (tables (⟨ρ, θ, α, t • b⟩ : Params g)).m i j + (tables (⟨ρ, θ, α, t • b⟩ : Params g)).a i j)
      atTop (nhds (I j)) := fun ρ θ α i j hij ↦ by
    simp only [tables_m_add_a _ hij, Pi.smul_apply, smul_eq_mul]
    exact tendsto_tieProb ρ (θ + α i) (b j) _ (fun t ↦ Real.exp_pos _) (hb j)
  have h2 : ∀ {f : ℝ → Fin g → Fin g → ℝ} {l : Fin g → ℝ},
      (∀ i j, i ≠ j → Tendsto (fun t ↦ f t i j) atTop (nhds (l j))) →
        Tendsto (fun t ↦ ∑ i, ∑ j with j ≠ i, f t i j) atTop
          (nhds (∑ i : Fin g, ∑ j with j ≠ i, l j)) := fun h ↦
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j hj ↦
      h i j (Ne.symm (by simpa using hj))
  have hsum : ∑ i : Fin g, ∑ j with j ≠ i, I j = (g - 1) * ∑ j, I j := by
    have : ∀ i, ∑ j with j ≠ i, I j = ∑ j, I j - I i := fun i ↦ by
      rw [filter_ne', eq_sub_iff_add_eq, sum_erase_add _ _ (mem_univ i)]
    simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hI : ∀ j, I j * I j = I j := fun j ↦ by simp [I]
  have hlim := ((h2 fun i j hij ↦ (h1 ρ₁ θ₁ α₁ i j hij).mul (h1 ρ₂ θ₂ α₂ i j hij)).div_const
    (g * (g - 1) : ℝ)).sub (((h2 (h1 ρ₁ θ₁ α₁)).div_const (g * (g - 1) : ℝ)).mul
      ((h2 (h1 ρ₂ θ₂ α₂)).div_const (g * (g - 1) : ℝ)))
  simp only [hI, hsum] at hlim
  -- the number of nodes with `b_j > 0` is positive and less than `g`
  obtain ⟨k, hk⟩ := hpos
  obtain ⟨l, hl⟩ := hneg
  have hs0 : 0 < ∑ j, I j :=
    sum_pos' (fun j _ ↦ by dsimp only [I]; split_ifs <;> norm_num) ⟨k, mem_univ k, by simp [I, hk]⟩
  have hs1 : ∑ j, I j < g := by
    calc _ < ∑ _j : Fin g, (1 : ℝ) :=
          sum_lt_sum (fun j _ ↦ by dsimp only [I]; split_ifs <;> norm_num)
            ⟨l, mem_univ l, by simp [I, hl.not_gt]⟩
      _ = g := by simp
  have hg : (1 : ℝ) < g := by
    have : 1 < g := by
      by_contra hg
      have : Subsingleton (Fin g) := Fin.subsingleton_iff_le_one.2 (not_lt.1 hg)
      exact lt_asymm hk (Subsingleton.elim l k ▸ hl)
    exact_mod_cast this
  simp only [expectEntryCovariance_eq]
  refine hlim.eventually_const_lt ?_
  have hg1 : (g - 1 : ℝ) ≠ 0 := by linarith
  have hg0 : (0 : ℝ) < g := by linarith
  rw [mul_comm (g : ℝ), mul_div_mul_left _ _ hg1, sub_pos]
  exact mul_lt_of_lt_one_right (div_pos hs0 hg0) ((div_lt_one hg0).2 hs1)

/-! ### Dependent relationships -/

/-- The sixteen probabilities `q_ij(t, u, v, w)` of the dyads of two relationships, for each `i` and
`j`, Eq. (69) (`holland1981:eq:69`). Only those with `i < j` are used. -/
abbrev BivariateTables (g : ℕ) : Type := Fin g → Fin g → Bool → Bool → Bool → Bool → ℝ

/-- The vectors `D_ij^(2) = (X_ij, X_ji, Y_ij, Y_ji)`, `i < j`, of **Eq. (68)**
(`holland1981:eq:68`) are independent, with the probabilities `q_ij(t, u, v, w)` of **Eq. (69)**
(`holland1981:eq:69`). -/
structure HasBivariateDyads [MeasurableSpace Ω] (X Y : Ω → AdjMatrix g) (P : Measure Ω)
    (q : BivariateTables g) : Prop where
  indep : iIndepFun (fun (e : {e : Fin g × Fin g // e.1 < e.2}) ω ↦
    ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1, (Y ω).1 e.1.1 e.1.2, (Y ω).1 e.1.2 e.1.1)) P
  prob : ∀ i j, i < j → ∀ t u v w, P.real {ω | (X ω).1 i j = t ∧ (X ω).1 j i = u ∧
    (Y ω).1 i j = v ∧ (Y ω).1 j i = w} = q i j t u v w

/-- `I_ij(x, y; t, u, v, w)`, **Eq. (70)** (`holland1981:eq:70`), p. 48. -/
def dyadIndicator (x y : AdjMatrix g) (i j : Fin g) (t u v w : Bool) : ℕ :=
  if x.1 i j = t ∧ x.1 j i = u ∧ y.1 i j = v ∧ y.1 j i = w then 1 else 0

/-- **Eq. (71)** (`holland1981:eq:71`), p. 48. -/
theorem equation71 (x y : AdjMatrix g) (i j : Fin g) :
    dyadIndicator x y i j true true true true =
      entry x i j * entry x j i * entry y i j * entry y j i := by
  simp only [dyadIndicator, entry]
  cases x.1 i j <;> cases x.1 j i <;> cases y.1 i j <;> cases y.1 j i <;> rfl

/-- Of the sixteen factors of a dyad in Eq. (72), the one for the value of the dyad remains. -/
private theorem prod_pow_dyadIndicator (f : Bool → Bool → Bool → Bool → ℝ) (x y : AdjMatrix g)
    (i j : Fin g) : ∏ t, ∏ u, ∏ v, ∏ w, f t u v w ^ dyadIndicator x y i j t u v w =
      f (x.1 i j) (x.1 j i) (y.1 i j) (y.1 j i) := by
  simp only [dyadIndicator]
  cases x.1 i j <;> cases x.1 j i <;> cases y.1 i j <;> cases y.1 j i <;> simp

/-- The event `(X, Y) = (x, y)` in terms of the dyads. -/
private theorem setOf_eq_iInter_dyads (X Y : Ω → AdjMatrix g) (x y : AdjMatrix g) :
    {ω | X ω = x ∧ Y ω = y} = ⋂ e : {e : Fin g × Fin g // e.1 < e.2}, {ω |
      (X ω).1 e.1.1 e.1.2 = x.1 e.1.1 e.1.2 ∧ (X ω).1 e.1.2 e.1.1 = x.1 e.1.2 e.1.1 ∧
        (Y ω).1 e.1.1 e.1.2 = y.1 e.1.1 e.1.2 ∧ (Y ω).1 e.1.2 e.1.1 = y.1 e.1.2 e.1.1} := by
  have h : ∀ z z' : AdjMatrix g, (∀ i j, i < j → z.1 i j = z'.1 i j ∧ z.1 j i = z'.1 j i) →
      z = z' := fun z z' h ↦ by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [(h i j hij).1]
    · rw [z.2, z'.2]
    · rw [(h j i hij).2]
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  refine ⟨?_, fun hω ↦ ⟨h _ _ fun i j hij ↦ ?_, h _ _ fun i j hij ↦ ?_⟩⟩
  · rintro ⟨rfl, rfl⟩ e
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨(hω ⟨(i, j), hij⟩).1, (hω ⟨(i, j), hij⟩).2.1⟩
  · exact ⟨(hω ⟨(i, j), hij⟩).2.2.1, (hω ⟨(i, j), hij⟩).2.2.2⟩

/-- **Eq. (72)** (`holland1981:eq:72`), p. 48: the joint probability distribution of `(X, Y)`. -/
theorem equation72 [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → AdjMatrix g} {q : BivariateTables g} (h : HasBivariateDyads X Y P q)
    (x y : AdjMatrix g) : P.real {ω | X ω = x ∧ Y ω = y} =
      ∏ i, ∏ j with i < j, ∏ t, ∏ u, ∏ v, ∏ w, q i j t u v w ^ dyadIndicator x y i j t u v w := by
  simp only [prod_pow_dyadIndicator]
  have h1 : ∀ e : {e : Fin g × Fin g // e.1 < e.2}, {ω | (X ω).1 e.1.1 e.1.2 = x.1 e.1.1 e.1.2 ∧
      (X ω).1 e.1.2 e.1.1 = x.1 e.1.2 e.1.1 ∧ (Y ω).1 e.1.1 e.1.2 = y.1 e.1.1 e.1.2 ∧
        (Y ω).1 e.1.2 e.1.1 = y.1 e.1.2 e.1.1} =
      (fun ω ↦ ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1, (Y ω).1 e.1.1 e.1.2,
        (Y ω).1 e.1.2 e.1.1)) ⁻¹'
          {(x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1, y.1 e.1.1 e.1.2, y.1 e.1.2 e.1.1)} := fun e ↦ by
    ext ω
    simp [Prod.ext_iff]
  have h2 := h.indep.measure_inter_preimage_eq_mul univ
    (sets := fun e ↦ {(x.1 e.1.1 e.1.2, x.1 e.1.2 e.1.1, y.1 e.1.1 e.1.2, y.1 e.1.2 e.1.1)})
    fun e _ ↦ measurableSet_singleton _
  simp only [mem_univ, Set.iInter_true, ← h1] at h2
  rw [Fintype.prod_lt_eq_prod_subtype, setOf_eq_iInter_dyads, measureReal_def, h2,
    ENNReal.toReal_prod]
  exact prod_congr rfl fun e _ ↦ h.prob _ _ e.2 _ _ _ _

/-- **p. 48** (`holland1981:mutually-exclusive`): if the relationships are mutually exclusive, that
is, `X_ij = 1` implies `Y_ij = 0` and `X_ij = 0` implies `Y_ij = 1`, then `D_ij^(2)` has zero
probability of taking on the values with `X_ij = Y_ij` or `X_ji = Y_ji`, such as `(1, 1, 1, 1)`. -/
theorem prob_eq_zero_of_mutuallyExclusive [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → AdjMatrix g} {q : BivariateTables g} (h : HasBivariateDyads X Y P q)
    (hXY : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → (Y ω).1 i j = !(X ω).1 i j) {i j : Fin g} (hij : i < j)
    {t u v w : Bool} (htv : t = v ∨ u = w) : q i j t u v w = 0 := by
  rw [← h.prob i j hij, measureReal_def, ENNReal.toReal_eq_zero_iff]
  refine Or.inl (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [hXY] with ω hω
  rintro ⟨rfl, rfl, rfl, rfl⟩
  rcases htv with h1 | h1
  · simp [hω i j hij.ne] at h1
  · simp [hω j i hij.ne'] at h1

/-- The probabilities `q_ij(t, u, v, w)` for all `i ≠ j`, with
`q_ij(t, u, v, w) = q_ji(u, t, w, v)`. -/
def symmetrize (q : BivariateTables g) : BivariateTables g :=
  fun i j t u v w ↦ if i < j then q i j t u v w else q j i u t w v

/-- The parameters of the exponential form of Eq. (73) (`holland1981:eq:73`). -/
structure DyadParams (g : ℕ) where
  /-- The parameters of `x_ij`. -/
  θ₁ : Fin g → Fin g → ℝ
  /-- The parameters of `y_ij`. -/
  θ₂ : Fin g → Fin g → ℝ
  /-- The parameters of `x_ij x_ji`. -/
  ρ₁ : Fin g → Fin g → ℝ
  /-- The parameters of `y_ij y_ji`. -/
  ρ₂ : Fin g → Fin g → ℝ
  /-- The parameters of `x_ij y_ij`. -/
  θ₁₂ : Fin g → Fin g → ℝ
  /-- The parameters of `x_ij y_ji`. -/
  ρ₁₂ : Fin g → Fin g → ℝ
  /-- The parameters of `x_ij x_ji y_ij`. -/
  ψ₁ : Fin g → Fin g → ℝ
  /-- The parameters of `x_ij y_ij y_ji`. -/
  ψ₂ : Fin g → Fin g → ℝ
  /-- The parameters of `x_ij x_ji y_ij y_ji`. -/
  ψ₁₂ : Fin g → Fin g → ℝ

/-- **p. 48, after Eq. (73)** (`holland1981:eq:73:parameters`): the `θ`'s, the `ρ`'s and the `ψ`'s
are the logarithms of products and ratios of the `q_ij`'s. -/
noncomputable def dyadParams (q : BivariateTables g) : DyadParams g :=
  let l : BivariateTables g := fun i j t u v w ↦ Real.log (symmetrize q i j t u v w)
  { θ₁ := fun i j ↦ l i j true false false false - l i j false false false false
    θ₂ := fun i j ↦ l i j false false true false - l i j false false false false
    ρ₁ := fun i j ↦ l i j true true false false + l i j false false false false -
      l i j true false false false - l i j false true false false
    ρ₂ := fun i j ↦ l i j false false true true + l i j false false false false -
      l i j false false true false - l i j false false false true
    θ₁₂ := fun i j ↦ l i j true false true false + l i j false false false false -
      l i j true false false false - l i j false false true false
    ρ₁₂ := fun i j ↦ l i j true false false true + l i j false false false false -
      l i j true false false false - l i j false false false true
    ψ₁ := fun i j ↦ l i j true true true false + l i j true false false false +
      l i j false true false false + l i j false false true false - l i j true true false false -
      l i j true false true false - l i j false true true false - l i j false false false false
    ψ₂ := fun i j ↦ l i j true false true true + l i j true false false false +
      l i j false false true false + l i j false false false true - l i j true false true false -
      l i j true false false true - l i j false false true true - l i j false false false false
    ψ₁₂ := fun i j ↦ ∑ t : Bool, ∑ u : Bool, ∑ v : Bool, ∑ w : Bool,
      (-1) ^ (t.toNat + u.toNat + v.toNat + w.toNat) * l i j t u v w }

/-- The exponent of **Eq. (73)** (`holland1981:eq:73`), p. 48. -/
noncomputable def dyadExponent (d : DyadParams g) (x y : AdjMatrix g) : ℝ :=
  ∑ i, ∑ j with j ≠ i, d.θ₁ i j * entry x i j + ∑ i, ∑ j with j ≠ i, d.θ₂ i j * entry y i j +
    ∑ i, ∑ j with i < j, d.ρ₁ i j * (entry x i j * entry x j i) +
    ∑ i, ∑ j with i < j, d.ρ₂ i j * (entry y i j * entry y j i) +
    ∑ i, ∑ j with j ≠ i, d.θ₁₂ i j * (entry x i j * entry y i j) +
    ∑ i, ∑ j with j ≠ i, d.ρ₁₂ i j * (entry x i j * entry y j i) +
    ∑ i, ∑ j with j ≠ i, d.ψ₁ i j * (entry x i j * entry x j i * entry y i j) +
    ∑ i, ∑ j with j ≠ i, d.ψ₂ i j * (entry x i j * entry y i j * entry y j i) +
    ∑ i, ∑ j with i < j, d.ψ₁₂ i j * (entry x i j * entry x j i * entry y i j * entry y j i)

/-- **Eq. (73)** (`holland1981:eq:73`), p. 48: the exponential form of the distribution of Eq. (72),
when the probabilities `q_ij(t, u, v, w)` are positive. -/
theorem equation73 {q : BivariateTables g} (hq : ∀ i j, i < j → ∀ t u v w, 0 < q i j t u v w)
    (x y : AdjMatrix g) :
    ∏ i, ∏ j with i < j, ∏ t, ∏ u, ∏ v, ∏ w, q i j t u v w ^ dyadIndicator x y i j t u v w =
      Real.exp (dyadExponent (dyadParams q) x y) *
        ∏ i, ∏ j with i < j, q i j false false false false := by
  have h1 : dyadExponent (dyadParams q) x y = ∑ i, ∑ j with i < j,
      (Real.log (q i j (x.1 i j) (x.1 j i) (y.1 i j) (y.1 j i)) -
        Real.log (q i j false false false false)) := by
    simp only [dyadExponent, Fintype.sum_ne_eq_sum_lt, ← sum_add_distrib]
    refine Fintype.sum_lt_congr fun i j hij ↦ ?_
    simp only [dyadParams, symmetrize, hij, hij.not_gt, ite_true, ite_false, entry,
      Fintype.sum_bool]
    cases x.1 i j <;> cases x.1 j i <;> cases y.1 i j <;> cases y.1 j i <;>
      simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero] <;> ring
  simp only [prod_pow_dyadIndicator, h1, Real.exp_sum, ← prod_mul_distrib]
  refine Fintype.prod_lt_congr fun i j hij ↦ ?_
  rw [Real.exp_sub, Real.exp_log (hq i j hij _ _ _ _), Real.exp_log (hq i j hij _ _ _ _),
    div_mul_cancel₀ _ (hq i j hij _ _ _ _).ne']

/-- The restrictions of **Eqs. (74)–(78)** (`holland1981:eq:74`), p. 49. -/
structure IsRestrictedBy (d : DyadParams g) (π : BivariateParams g) : Prop where
  θ₁ : ∀ i j, i ≠ j → d.θ₁ i j = π.fst.θ + π.fst.α i + π.fst.β j
  θ₂ : ∀ i j, i ≠ j → d.θ₂ i j = π.snd.θ + π.snd.α i + π.snd.β j
  ρ₁ : ∀ i j, i < j → d.ρ₁ i j = π.fst.ρ
  ρ₂ : ∀ i j, i < j → d.ρ₂ i j = π.snd.ρ
  ρ₁₂ : ∀ i j, i ≠ j → d.ρ₁₂ i j = π.ρ₁₂
  θ₁₂ : ∀ i j, i ≠ j → d.θ₁₂ i j = π.θ₁₂
  ψ₁ : ∀ i j, i ≠ j → d.ψ₁ i j = 0
  ψ₂ : ∀ i j, i ≠ j → d.ψ₂ i j = 0
  ψ₁₂ : ∀ i j, i < j → d.ψ₁₂ i j = 0

/-- With the restrictions of Eqs. (74)–(78) the exponential in Eq. (73) is the one in Eq. (79). -/
private theorem exp_dyadExponent {d : DyadParams g} {π : BivariateParams g} (h : IsRestrictedBy d π)
    (x y : AdjMatrix g) : Real.exp (dyadExponent d x y) = bivariateWeight π x y := by
  have h1 : ∀ (π : Params g) (z : AdjMatrix g), 0 < weight π z := fun _ _ ↦ Real.exp_pos _
  rw [bivariateWeight, ← Real.exp_log (h1 π.fst x), ← Real.exp_log (h1 π.snd y), ← Real.exp_add,
    ← Real.exp_add, log_weight, log_weight, dyadExponent]
  congr 1
  rw [Fintype.sum_ne_congr fun i j hij ↦ congrArg (· * (entry x i j : ℝ)) (h.θ₁ i j hij),
    Fintype.sum_ne_congr fun i j hij ↦ congrArg (· * (entry y i j : ℝ)) (h.θ₂ i j hij),
    Fintype.sum_lt_congr fun i j hij ↦ congrArg (· * (entry x i j * entry x j i : ℝ))
      (h.ρ₁ i j hij),
    Fintype.sum_lt_congr fun i j hij ↦ congrArg (· * (entry y i j * entry y j i : ℝ))
      (h.ρ₂ i j hij),
    Fintype.sum_ne_congr fun i j hij ↦ congrArg (· * (entry x i j * entry y i j : ℝ))
      (h.θ₁₂ i j hij),
    Fintype.sum_ne_congr fun i j hij ↦ congrArg (· * (entry x i j * entry y j i : ℝ))
      (h.ρ₁₂ i j hij),
    Fintype.sum_ne_congr fun i j hij ↦ congrArg (· * (entry x i j * entry x j i * entry y i j : ℝ))
      (h.ψ₁ i j hij),
    Fintype.sum_ne_congr fun i j hij ↦ congrArg (· * (entry x i j * entry y i j * entry y j i : ℝ))
      (h.ψ₂ i j hij),
    Fintype.sum_lt_congr fun i j hij ↦ congrArg
      (· * (entry x i j * entry x j i * entry y i j * entry y j i : ℝ)) (h.ψ₁₂ i j hij)]
  simp only [zero_mul, sum_const_zero, crossReciprocal, crossTies, Nat.cast_sum, Nat.cast_mul,
    mul_sum]
  ring

/-- Probabilities that are proportional to a weight are the weight divided by its sum. -/
private theorem prob_eq_div_sum [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → AdjMatrix g} (hX : Measurable X) (hY : Measurable Y)
    {W : AdjMatrix g → AdjMatrix g → ℝ} {C : ℝ}
    (h : ∀ x y, P.real {ω | X ω = x ∧ Y ω = y} = W x y * C) (x y : AdjMatrix g) :
    P.real {ω | X ω = x ∧ Y ω = y} = W x y / ∑ z : AdjMatrix g × AdjMatrix g, W z.1 z.2 := by
  have h1 := sum_measureReal_preimage_singleton (μ := P) univ (f := fun ω ↦ (X ω, Y ω))
    fun z _ ↦ (hX.prodMk hY) (measurableSet_singleton z)
  simp only [coe_univ, Set.preimage_univ, probReal_univ] at h1
  have h2 : ∀ z : AdjMatrix g × AdjMatrix g,
      P.real ((fun ω ↦ (X ω, Y ω)) ⁻¹' {z}) = W z.1 z.2 * C := fun z ↦ by
    rw [← h]
    congr 1
    ext ω
    simp [Prod.ext_iff]
  simp only [h2, ← sum_mul] at h1
  rw [h, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1]

/-- **Eq. (79)** (`holland1981:eq:79`), p. 49: with the restrictions of Eqs. (74)–(78), the
distribution of `(X, Y)` is the bivariate distribution `p₁(x, y)`. -/
theorem equation79 [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → AdjMatrix g} (hX : Measurable X) (hY : Measurable Y) {q : BivariateTables g}
    (h : HasBivariateDyads X Y P q) (hq : ∀ i j, i < j → ∀ t u v w, 0 < q i j t u v w)
    {π : BivariateParams g} (hπ : IsRestrictedBy (dyadParams q) π) (x y : AdjMatrix g) :
    P.real {ω | X ω = x ∧ Y ω = y} = bivariateP1 π x y :=
  prob_eq_div_sum hX hY (fun x y ↦ by rw [equation72 h, equation73 hq, exp_dyadExponent hπ]) x y

/-- The exponent of the probability of the dyad `(t, u, v, w)` with the restrictions of
Eqs. (74)–(78). -/
private noncomputable def cellExponent (π : BivariateParams g) (i j : Fin g) (t u v w : Bool) : ℝ :=
  (π.fst.θ + π.fst.α i + π.fst.β j) * t.toNat + (π.fst.θ + π.fst.α j + π.fst.β i) * u.toNat +
    (π.snd.θ + π.snd.α i + π.snd.β j) * v.toNat + (π.snd.θ + π.snd.α j + π.snd.β i) * w.toNat +
    π.fst.ρ * (t.toNat * u.toNat) + π.snd.ρ * (v.toNat * w.toNat) +
    π.θ₁₂ * (t.toNat * v.toNat + u.toNat * w.toNat) +
    π.ρ₁₂ * (t.toNat * w.toNat + u.toNat * v.toNat)

/-- The logs of products and ratios of the probabilities of the dyads, when these are proportional
to the exponential in Eq. (73) with the restrictions of Eqs. (74)–(78). -/
private theorem isRestrictedBy_dyadParams (π : BivariateParams g) {c : Fin g → Fin g → ℝ}
    {q : BivariateTables g} (hc : ∀ i j, i < j → 0 < c i j)
    (hq : ∀ i j, i < j → ∀ t u v w, q i j t u v w = c i j * Real.exp (cellExponent π i j t u v w)) :
    IsRestrictedBy (dyadParams q) π := by
  have h : ∀ i j, i ≠ j → ∃ k, ∀ t u v w,
      Real.log (symmetrize q i j t u v w) = k + cellExponent π i j t u v w := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨Real.log (c i j), fun t u v w ↦ ?_⟩
      rw [symmetrize, ite_eq_left hlt, hq i j hlt,
        Real.log_mul (hc i j hlt).ne' (Real.exp_ne_zero _), Real.log_exp]
    · refine ⟨Real.log (c j i), fun t u v w ↦ ?_⟩
      rw [symmetrize, ite_eq_right hlt.not_gt, hq j i hlt,
        Real.log_mul (hc j i hlt).ne' (Real.exp_ne_zero _), Real.log_exp]
      simp only [cellExponent]
      ring
  constructor <;> intro i j hij
  all_goals
    obtain ⟨k, hk⟩ := h i j (by first | exact hij | exact hij.ne)
    simp only [dyadParams, hk, Fintype.sum_bool, cellExponent, Bool.toNat_true, Bool.toNat_false,
      Nat.cast_one, Nat.cast_zero]
    ring

/-- **Eqs. (68)–(79)** (`holland1981:eq:79:dyads`), p. 49, with the probabilities of the dyads in
the exponential form of Eq. (73), restricted by Eqs. (74)–(78). -/
theorem bivariateP1_of_dyads [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → AdjMatrix g} (hX : Measurable X) (hY : Measurable Y) (π : BivariateParams g)
    (c : Fin g → Fin g → ℝ) {q : BivariateTables g} (h : HasBivariateDyads X Y P q)
    (hq : ∀ i j, i < j → ∀ t u v w : Bool, q i j t u v w = c i j * Real.exp (
      (π.fst.θ + π.fst.α i + π.fst.β j) * t.toNat + (π.fst.θ + π.fst.α j + π.fst.β i) * u.toNat +
      (π.snd.θ + π.snd.α i + π.snd.β j) * v.toNat + (π.snd.θ + π.snd.α j + π.snd.β i) * w.toNat +
      π.fst.ρ * (t.toNat * u.toNat) + π.snd.ρ * (v.toNat * w.toNat) +
      π.θ₁₂ * (t.toNat * v.toNat + u.toNat * w.toNat) +
      π.ρ₁₂ * (t.toNat * w.toNat + u.toNat * v.toNat))) (x y : AdjMatrix g) :
    P.real {ω | X ω = x ∧ Y ω = y} = bivariateP1 π x y := by
  have hc : ∀ i j, i < j → 0 < c i j := by
    intro i j hij
    have h1 : ∀ t u v w, 0 ≤ q i j t u v w := fun t u v w ↦ by
      rw [← h.prob i j hij]
      exact measureReal_nonneg
    have h2 := h1 false false false false
    rw [hq i j hij, mul_nonneg_iff_of_pos_right (Real.exp_pos _)] at h2
    refine lt_of_le_of_ne h2 fun h0 ↦ ?_
    have hm : ∀ {Z : Ω → AdjMatrix g}, Measurable Z → ∀ k l, Measurable fun ω ↦ (Z ω).1 k l :=
      fun hZ k l ↦ (measurable_pi_apply l).comp
        ((measurable_pi_apply k).comp (measurable_subtypeVal.comp hZ))
    have h3 := sum_measureReal_preimage_singleton (μ := P) univ
      (f := fun ω ↦ ((X ω).1 i j, (X ω).1 j i, (Y ω).1 i j, (Y ω).1 j i)) fun z _ ↦
        ((hm hX i j).prodMk ((hm hX j i).prodMk ((hm hY i j).prodMk (hm hY j i))))
          (measurableSet_singleton z)
    rw [coe_univ, Set.preimage_univ, probReal_univ] at h3
    refine zero_ne_one ((sum_eq_zero fun z _ ↦ ?_).symm.trans h3)
    have h4 := h.prob i j hij z.1 z.2.1 z.2.2.1 z.2.2.2
    rw [hq i j hij, ← h0, zero_mul] at h4
    rw [← h4]
    congr 1
    ext ω
    simp [Prod.ext_iff]
  have hpos : ∀ i j, i < j → ∀ t u v w, 0 < q i j t u v w := fun i j hij t u v w ↦ by
    rw [hq i j hij]
    exact mul_pos (hc i j hij) (Real.exp_pos _)
  exact equation79 hX hY h hpos (isRestrictedBy_dyadParams π hc hq) x y

/-- For every parameter vector of the bivariate `p₁` distribution there are positive probabilities
of the dyads, with sum 1, that satisfy the restrictions of Eqs. (74)–(78)
(`holland1981:eq:79:exists`). -/
theorem exists_isRestrictedBy (π : BivariateParams g) : ∃ q : BivariateTables g,
    (∀ i j, i < j → (∀ t u v w, 0 < q i j t u v w) ∧ ∑ t, ∑ u, ∑ v, ∑ w, q i j t u v w = 1) ∧
      IsRestrictedBy (dyadParams q) π := by
  let s : Fin g → Fin g → ℝ := fun i j ↦
    ∑ t, ∑ u, ∑ v, ∑ w, Real.exp (cellExponent π i j t u v w)
  have hs : ∀ i j, 0 < s i j := fun i j ↦ by
    simp only [s, Fintype.sum_bool]
    positivity
  refine ⟨fun i j t u v w ↦ (s i j)⁻¹ * Real.exp (cellExponent π i j t u v w), fun i j _ ↦
    ⟨fun t u v w ↦ mul_pos (inv_pos.2 (hs i j)) (Real.exp_pos _), ?_⟩,
    isRestrictedBy_dyadParams π (fun i j _ ↦ inv_pos.2 (hs i j)) fun _ _ _ _ _ _ _ ↦ rfl⟩
  simp only [← mul_sum]
  exact inv_mul_cancel₀ (hs i j).ne'

/-- **p. 49** (`holland1981:eq:79:independent`): if `ρ₁₂ = θ₁₂ = 0`, then
`p₁(x, y) = p₁(x) p₁(y)`, as given in Eq. (67). -/
theorem bivariateP1_eq_mul (π₁ π₂ : Params g) (x y : AdjMatrix g) :
    bivariateP1 ⟨π₁, π₂, 0, 0⟩ x y = p1 π₁ x * p1 π₂ y := by
  simp only [bivariateP1, bivariateWeight, zero_mul, add_zero, Real.exp_zero, mul_one, p1,
    normalizer, Fintype.sum_prod_type, ← sum_mul_sum]
  rw [div_eq_mul_inv, mul_inv, mul_mul_mul_comm]

end Holland1981
