module

public import Holland1981.IterativeScaling
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Variance
import Holland1981.Basic.Probability.ChiSquaredOne
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Section 3.2: testing hypotheses within the `p₁` distribution

The hypotheses `H₀`, `H₁`, `H₂` and `H₃`, the numbers of their free parameters, the likelihood ratio
statistic of `H₁` against `H₃`, and the summaries of the pilot simulations in Table 2. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ}

/-- **p. 41** (`holland1981:hypotheses:nested`): `H₁` and `H₂` extend `H₀`, and `H₃` extends
both. -/
theorem hypotheses_nested (g : ℕ) : H₀ g = H₁ g ∩ H₂ g ∧ H₁ g ⊆ H₃ g ∧ H₂ g ⊆ H₃ g := by
  refine ⟨?_, fun π hπ ↦ hπ.1, fun π hπ ↦ hπ.1⟩
  ext π
  exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-- The real vector space of the parameters `(ρ, θ, {α_i}, {β_j})`. -/
abbrev ParamSpace (g : ℕ) : Type := ℝ × ℝ × (Fin g → ℝ) × (Fin g → ℝ)

/-- The arrays with sum zero form a space of dimension `g - 1`. -/
private theorem finrank_zeroSum (hg : 1 ≤ g) : Module.finrank ℝ (zeroSum g) + 1 = g := by
  let f : Module.Dual ℝ (Fin g → ℝ) := ∑ j, LinearMap.proj j
  have hf : ∀ a, f a = ∑ j, a j := fun a ↦ by simp [f]
  have h0 : f ≠ 0 := fun h ↦ by
    have := hf fun _ ↦ 1
    simp only [h, LinearMap.zero_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    exact absurd (Nat.cast_eq_zero.1 this.symm) (by omega)
  have hker : LinearMap.ker f = zeroSum g := by
    ext a
    rw [LinearMap.mem_ker, hf, mem_zeroSum]
  have h1 := f.finrank_ker_add_one_of_ne_zero h0
  rwa [hker, Module.finrank_fin_fun] at h1

private theorem finrank_submodule_prod {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (p : Submodule ℝ E) (q : Submodule ℝ F) :
    Module.finrank ℝ (p.prod q) = Module.finrank ℝ p + Module.finrank ℝ q := by
  rw [(p.prodEquiv q).finrank_eq, Module.finrank_prod]

/-- **p. 39** (`holland1981:eq:26:dimension`): since `α_+ = β_+ = 0`, `π` ranges over a
`2g`-dimensional space. -/
theorem finrank_H₃ (hg : 1 ≤ g) : ∃ V : Submodule ℝ (ParamSpace g),
    (∀ π : Params g, (π.ρ, π.θ, π.α, π.β) ∈ V ↔ π ∈ H₃ g) ∧ Module.finrank ℝ V = 2 * g := by
  refine ⟨Submodule.prod ⊤ (Submodule.prod ⊤ ((zeroSum g).prod (zeroSum g))),
    fun π ↦ by simp [Submodule.mem_prod, mem_zeroSum, H₃], ?_⟩
  have := finrank_zeroSum hg
  simp only [finrank_submodule_prod, finrank_top, Module.finrank_self]
  omega

/-- **p. 41** (`holland1981:hypotheses:nuisance`): under `H₁` there are `2g - 1` parameters, so that
the test of `H₁` against `H₃` has one degree of freedom, the difference from the `2g` parameters of
`H₃`. -/
theorem finrank_H₁ (hg : 1 ≤ g) : (∃ V : Submodule ℝ (ParamSpace g),
    (∀ π : Params g, (π.ρ, π.θ, π.α, π.β) ∈ V ↔ π ∈ H₁ g) ∧ Module.finrank ℝ V = 2 * g - 1) ∧
      2 * g - (2 * g - 1) = 1 := by
  refine ⟨⟨Submodule.prod ⊥ (Submodule.prod ⊤ ((zeroSum g).prod (zeroSum g))),
    fun π ↦ by simp [Submodule.mem_prod, mem_zeroSum, H₁, H₃, and_comm], ?_⟩, by omega⟩
  have := finrank_zeroSum hg
  simp only [finrank_submodule_prod, finrank_top, finrank_bot, Module.finrank_self]
  omega

/-- **p. 42** (`holland1981:hypotheses:H2-H3`): the test of `H₂` against `H₃` has `g - 1` degrees of
freedom, the difference between the `2g` parameters of `H₃` and the `g + 1` parameters of `H₂`. -/
theorem finrank_H₂ (hg : 1 ≤ g) : (∃ V : Submodule ℝ (ParamSpace g),
    (∀ π : Params g, (π.ρ, π.θ, π.α, π.β) ∈ V ↔ π ∈ H₂ g) ∧ Module.finrank ℝ V = g + 1) ∧
      2 * g - (g + 1) = g - 1 := by
  refine ⟨⟨Submodule.prod ⊤ (Submodule.prod ⊤ ((zeroSum g).prod ⊥)),
    fun π ↦ by simp +contextual [Submodule.mem_prod, mem_zeroSum, H₂, H₃, funext_iff], ?_⟩,
    by omega⟩
  have := finrank_zeroSum hg
  simp only [finrank_submodule_prod, finrank_top, finrank_bot, Module.finrank_self]
  omega

/-- `λ`, the likelihood ratio of the hypotheses `H` and `H'` (p. 41): the ratio of the least upper
bounds of the likelihood. -/
noncomputable def likelihoodRatio (H H' : Set (Params g)) (x : AdjMatrix g) : ℝ :=
  sSup ((fun π ↦ p1 π x) '' H) / sSup ((fun π ↦ p1 π x) '' H')

/-- The difference of the logarithms of two products of powers with the same exponents. The factors
with exponent zero do not matter. -/
private theorem log_prod_pow_sub (s : Fin g → Finset (Fin g)) (k : Fin g → Fin g → ℕ)
    {b b' : Fin g → Fin g → ℝ} (h : ∏ i, ∏ j ∈ s i, b i j ^ k i j ≠ 0)
    (h' : ∏ i, ∏ j ∈ s i, b' i j ^ k i j ≠ 0) :
    Real.log (∏ i, ∏ j ∈ s i, b i j ^ k i j) - Real.log (∏ i, ∏ j ∈ s i, b' i j ^ k i j) =
      ∑ i, ∑ j ∈ s i, k i j * Real.log (b i j / b' i j) := by
  have h1 := prod_ne_zero_iff.1 h
  have h1' := prod_ne_zero_iff.1 h'
  rw [Real.log_prod h1, Real.log_prod h1', ← sum_sub_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have h2 := prod_ne_zero_iff.1 (h1 i hi)
  have h2' := prod_ne_zero_iff.1 (h1' i hi)
  rw [Real.log_prod h2, Real.log_prod h2', ← sum_sub_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [Real.log_pow, Real.log_pow, ← mul_sub]
  rcases Nat.eq_zero_or_pos (k i j) with h0 | h0
  · simp [h0]
  · rw [Real.log_div ((pow_ne_zero_iff h0.ne').1 (h2 j hj)) ((pow_ne_zero_iff h0.ne').1 (h2' j hj))]

/-- The least upper bound of the likelihood is positive. -/
private theorem IsFit.dyadProb_pos {H : Set (Params g)} {x : AdjMatrix g} {t : Tables g}
    (h : IsFit H x t) : 0 < dyadProb t x := by
  obtain ⟨π, hπ, -⟩ := h.exists_tendsto
  exact (p1_pos (π 0) x).trans_le (h.isLUB.1 ⟨π 0, hπ 0, rfl⟩)

/-- The least upper bound of the likelihood is its value at the estimates of the probabilities. -/
private theorem IsFit.sSup_eq {H : Set (Params g)} {x : AdjMatrix g} {t : Tables g}
    (h : IsFit H x t) : sSup ((fun π ↦ p1 π x) '' H) = dyadProb t x := by
  obtain ⟨π, hπ, -⟩ := h.exists_tendsto
  exact h.isLUB.csSup_eq ⟨_, π 0, hπ 0, rfl⟩

/-- **Eqs. (59) and (60)** (`holland1981:eq:59`), p. 41: the log-likelihood ratio statistic, from
the estimates `t̂ = (m̂_ij, â_ij, n̂_ij)` under `H₃` and `t* = (m*_ij, a*_ij, n*_ij)` under `H₁`. -/
theorem equation59 (x : AdjMatrix g) {t t' : Tables g} (h : IsFit (H₃ g) x t)
    (h' : IsFit (H₁ g) x t') :
    -2 * Real.log (likelihoodRatio (H₁ g) (H₃ g) x) =
      2 * ∑ i, ∑ j with i < j, (entry x i j : ℝ) * entry x j i * Real.log (t.m i j / t'.m i j) +
        2 * ∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) * (1 - entry x j i) *
          Real.log (t.a i j / t'.a i j) +
        2 * ∑ i, ∑ j with i < j, (1 - (entry x i j : ℝ)) * (1 - entry x j i) *
          Real.log (t.n i j / t'.n i j) := by
  have hp := h.dyadProb_pos.ne'
  have hp' := h'.dyadProb_pos.ne'
  have hsub : ∀ i j, ((1 - entry x i j : ℕ) : ℝ) = 1 - entry x i j := fun i j ↦ by
    rw [Nat.cast_sub (show entry x i j ≤ 1 from Bool.toNat_le _), Nat.cast_one]
  rw [likelihoodRatio, h.sSup_eq, h'.sSup_eq, Real.log_div hp' hp]
  unfold dyadProb at hp hp' ⊢
  obtain ⟨hma, hn⟩ := mul_ne_zero_iff.1 hp
  obtain ⟨hm, ha⟩ := mul_ne_zero_iff.1 hma
  obtain ⟨hma', hn'⟩ := mul_ne_zero_iff.1 hp'
  obtain ⟨hm', ha'⟩ := mul_ne_zero_iff.1 hma'
  rw [Real.log_mul hma hn, Real.log_mul hm ha, Real.log_mul hma' hn', Real.log_mul hm' ha']
  have h1 := log_prod_pow_sub _ _ hm hm'
  have h2 := log_prod_pow_sub _ _ ha ha'
  have h3 := log_prod_pow_sub _ _ hn hn'
  simp only [Nat.cast_mul, hsub] at h1 h2 h3
  rw [← h1, ← h2, ← h3]
  ring

/-! ### Table 2 -/

/-- The chi-squared distribution with `k` degrees of freedom. -/
noncomputable def chiSquared (k : ℕ) : Measure ℝ := gammaMeasure (k / 2) (1 / 2)

/-- **Table 2b, the first row** (`holland1981:table:2:chi-squared`), p. 42: the mean, the variance,
the median and the two percentages of the chi-squared distribution with one degree of freedom. -/
theorem chiSquared_one :
    ∫ u, u ∂chiSquared 1 = 1 ∧ variance id (chiSquared 1) = 2 ∧
      (chiSquared 1).real (Set.Iic 0.45) < 1 / 2 ∧ 1 / 2 < (chiSquared 1).real (Set.Iic 0.46) ∧
      |(chiSquared 1).real (Set.Ici 3.84) - 0.05| ≤ 0.0005 ∧
      |(chiSquared 1).real (Set.Ici 2.71) - 0.1| ≤ 0.0005 := by
  have h1 : chiSquared 1 = gammaMeasure (1 / 2) (1 / 2) := by rw [chiSquared, Nat.cast_one]
  rw [h1]
  have := isProbabilityMeasure_gammaMeasure one_half_pos one_half_pos (a := (1 / 2 : ℝ))
    (r := 1 / 2)
  have : NullSingletonClass (gammaMeasure (1 / 2) (1 / 2)) := by
    unfold gammaMeasure
    infer_instance
  obtain ⟨hc, hc'⟩ := sqrt_two_div_pi_bounds
  have hup : ∀ {t c : ℝ} (n : ℕ), Odd n → 0 ≤ c → t ≤ c ^ 2 → 0 ≤ halfNormalSum n c →
      (gammaMeasure (1 / 2) (1 / 2)).real (Set.Iic t) ≤ 0.79789 * halfNormalSum n c :=
    fun n hn h0 ht h ↦ (measureReal_mono (Set.Iic_subset_Iic.2 ht)).trans <|
      (gammaMeasure_half_Iic_sq_le hn h0).trans (mul_le_mul_of_nonneg_right hc'.le h)
  have hlo : ∀ {t c : ℝ} (n : ℕ), Even n → 0 ≤ c → c ^ 2 ≤ t → 0 ≤ halfNormalSum n c →
      0.79788 * halfNormalSum n c ≤ (gammaMeasure (1 / 2) (1 / 2)).real (Set.Iic t) :=
    fun n hn h0 ht h ↦ (mul_le_mul_of_nonneg_right hc.le h).trans <|
      (le_gammaMeasure_half_Iic_sq hn h0).trans (measureReal_mono (Set.Iic_subset_Iic.2 ht))
  have hci : ∀ t : ℝ, (gammaMeasure (1 / 2) (1 / 2)).real (Set.Ici t) =
      1 - (gammaMeasure (1 / 2) (1 / 2)).real (Set.Iic t) := fun t ↦ by
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio,
      measureReal_congr Iio_ae_eq_Iic]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_id_gammaMeasure one_half_pos one_half_pos]
    norm_num
  · rw [variance_id_gammaMeasure one_half_pos one_half_pos]
    norm_num
  · have h := hup (t := 0.45) (c := 0.6709) 3 (by decide) (by norm_num) (by norm_num)
    norm_num [halfNormalSum, sum_range_succ, Nat.factorial] at h
    linarith
  · have h := hlo (t := 0.46) (c := 0.678) 4 (by decide) (by norm_num) (by norm_num)
    norm_num [halfNormalSum, sum_range_succ, Nat.factorial] at h
    linarith
  · have h := hup (t := 3.84) (c := 1.9596) 11 (by decide) (by norm_num) (by norm_num)
    have h' := hlo (t := 3.84) (c := 1.9595) 10 (by decide) (by norm_num) (by norm_num)
    norm_num [halfNormalSum, sum_range_succ, Nat.factorial] at h h'
    rw [hci, abs_le]
    constructor <;> linarith
  · have h := hup (t := 2.71) (c := 1.6463) 9 (by decide) (by norm_num) (by norm_num)
    have h' := hlo (t := 2.71) (c := 1.6462) 8 (by decide) (by norm_num) (by norm_num)
    norm_num [halfNormalSum, sum_range_succ, Nat.factorial] at h h'
    rw [hci, abs_le]
    constructor <;> linarith

/-- The body of **Table 2b** (`holland1981:table:2:b`), p. 42. The rows are the cases A-10, A-20,
A-30, A-40, B-10, B-20, B-30 and B-40. The columns are the mean, the variance, the median, and the
percentages of values at least 3.84 and at least 2.71. -/
def table2 : Matrix (Fin 8) (Fin 5) ℚ :=
  !![1.26, 3.06, 0.57, 10, 14; 1.15, 2.42, 0.59, 6, 11; 1.14, 2.78, 0.51, 7, 12;
    1.04, 2.17, 0.45, 6, 11; 1.39, 4.65, 0.56, 11, 16; 1.21, 3.01, 0.51, 8, 14;
    1.16, 2.69, 0.53, 6, 12; 1.01, 2.14, 0.45, 4, 10]

/-- **Table 2b, the averages** (`holland1981:table:2:averages`), p. 42: the averages over the eight
cases, over the A cases, over the B cases, and over the two cases with the same `g`, to the printed
accuracy. -/
theorem table2_averages :
    (∀ c, |(∑ r, table2 r c) / 8 - ![1.17, 2.87, 0.52, 7.25, 12.5] c| ≤ 0.005) ∧
      (∀ c, |(∑ r with r < 4, table2 r c) / 4 - ![1.15, 2.61, 0.53, 7.25, 12] c| ≤ 0.005) ∧
      (∀ c, |(∑ r with 4 ≤ r, table2 r c) / 4 - ![1.19, 3.12, 0.51, 7.25, 13] c| ≤ 0.005) ∧
      ∀ (k : Fin 4) (c : Fin 5), |(table2 (k.castLE (by decide)) c + table2 (k.natAdd 4) c) / 2 -
        (!![1.33, 3.86, 0.57, 10.5, 15; 1.18, 2.72, 0.55, 7, 12.5; 1.15, 2.74, 0.52, 6.5, 12;
          1.03, 2.16, 0.45, 5, 10.5] : Matrix (Fin 4) (Fin 5) ℚ) k c| ≤ 0.005 := by
  decide +kernel

/-- **p. 42** (`holland1981:table:2:bias`): in all the cases the mean exceeds one, the variance
exceeds two and the median is at least .45, and fifteen of the sixteen percentages are at least
those of the chi-squared distribution. The averages of the means decrease as `g` increases. -/
theorem table2_bias :
    (∀ r, 1 < table2 r 0 ∧ 2 < table2 r 1 ∧ 0.45 ≤ table2 r 2) ∧
      #{e : Fin 8 × Fin 2 | (![5, 10] : Fin 2 → ℚ) e.2 ≤ table2 e.1 (e.2.natAdd 3)} = 15 ∧
      StrictAnti fun k : Fin 4 ↦ table2 (k.castLE (by decide)) 0 + table2 (k.natAdd 4) 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [Fin.strictAnti_iff_succ_lt]
  decide +kernel

/-- **p. 42** (`holland1981:table:2:trend`): the averages of the medians and of the two percentages
also decrease as `g` increases. Those of the variances decrease except between `g = 20` and
`g = 30`. -/
theorem table2_trend :
    (StrictAnti fun k : Fin 4 ↦ table2 (k.castLE (by decide)) 2 + table2 (k.natAdd 4) 2) ∧
      (StrictAnti fun k : Fin 4 ↦ table2 (k.castLE (by decide)) 3 + table2 (k.natAdd 4) 3) ∧
      (StrictAnti fun k : Fin 4 ↦ table2 (k.castLE (by decide)) 4 + table2 (k.natAdd 4) 4) ∧
      table2 1 1 + table2 5 1 < table2 2 1 + table2 6 1 ∧
      table2 2 1 + table2 6 1 < table2 0 1 + table2 4 1 ∧
      table2 3 1 + table2 7 1 < table2 1 1 + table2 5 1 := by
  simp only [Fin.strictAnti_iff_succ_lt]
  decide +kernel

/-- **p. 42** (`holland1981:table:2:A-B`): the averages over the A cases are closer to the
chi-squared values of the mean, the variance and the second percentage than those over the B cases.
They are equally close for the first percentage, and less close for the median. -/
theorem table2_A_B :
    |(∑ r with r < 4, table2 r 0) / 4 - 1| < |(∑ r with 4 ≤ r, table2 r 0) / 4 - 1| ∧
      |(∑ r with r < 4, table2 r 1) / 4 - 2| < |(∑ r with 4 ≤ r, table2 r 1) / 4 - 2| ∧
      |(∑ r with r < 4, table2 r 2) / 4 - 0.45| > |(∑ r with 4 ≤ r, table2 r 2) / 4 - 0.45| ∧
      |(∑ r with r < 4, table2 r 3) / 4 - 5| = |(∑ r with 4 ≤ r, table2 r 3) / 4 - 5| ∧
      |(∑ r with r < 4, table2 r 4) / 4 - 10| < |(∑ r with 4 ≤ r, table2 r 4) / 4 - 10| := by
  decide +kernel

end Holland1981
