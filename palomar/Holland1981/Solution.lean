module

public import Holland1981.Bivariate
public import Holland1981.ConditionalTests
public import Holland1981.NullModel
public import Holland1981.Sampson

/-! # Holland and Leinhardt (1981): the proofs of the statements of record

Restates each theorem of `Holland1981.Challenge` word for word, in the namespace
`Holland1981Challenge`, and proves it from the library. It is the entry point of the library. -/

@[expose] public section

namespace Holland1981Challenge

open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Holland1981

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Sections 1 and 2: the model -/

/-- **Eqs. (6) and (7)**. The expected number of mutual pairs and the expected variance of the
in-degrees, when the digraphs with the observed out-degrees are equally likely. -/
theorem equation6_7 (x : AdjMatrix g) :
    (∑ y ∈ sameOutDegrees x, (mutuals y : ℝ)) / #(sameOutDegrees x) =
        g * meanDegree x ^ 2 / (2 * (g - 1)) - g * varOut x / (2 * (g - 1) ^ 2) ∧
      (∑ y ∈ sameOutDegrees x, varIn y) / #(sameOutDegrees x) =
        meanDegree x - meanDegree x ^ 2 / (g - 1) - (g - 2) * varOut x / (g - 1) ^ 2 :=
  ⟨equation6 x, equation7 x⟩

/-- **Eqs. (9)–(25)**. A random digraph has the distribution `p₁` if and only if its dyads are
independent with the probabilities of Eqs. (22)–(24). -/
theorem p1_iff_hasDyads [IsProbabilityMeasure P] {X : Ω → AdjMatrix g} (hX : Measurable X)
    (π : Params g) : (∀ x, P.real {ω | X ω = x} = p1 π x) ↔ HasDyads X P (tables π) :=
  Holland1981.p1_iff_hasDyads hX π

/-- **Eqs. (19) and (20)**. For dyads with positive probabilities, Eqs. (22)–(24) say that the
natural parameters are restricted to `ρ_ij = ρ` and `θ_ij = θ + α_i + β_j`. -/
theorem restrictions_iff {t : Tables g} (ht : IsDyadLaw t)
    (hpos : ∀ i j, i ≠ j → 0 < t.m i j ∧ 0 < t.a i j ∧ 0 < t.n i j) (π : Params g) :
    ((∀ i j, i < j → rhoOf t i j = π.ρ) ∧ ∀ i j, i ≠ j → thetaOf t i j = π.θ + π.α i + π.β j) ↔
      t = tables π :=
  ⟨fun h ↦ (equation22 ht hpos π).1 ⟨h.1, h.2⟩, fun h ↦
    ⟨((equation22 ht hpos π).2 h).rho, ((equation22 ht hpos π).2 h).theta⟩⟩

/-- **p. 36**. The constraint `α_+ = β_+ = 0` excludes no `p₁` distribution, and it identifies the
parameters when there are at least three nodes. -/
theorem p1_identifiable (hg : 3 ≤ g) :
    (∀ π : Params g, ∃ π' ∈ H₃ g, p1 π' = p1 π) ∧ Set.InjOn p1 (H₃ g) :=
  ⟨fun π ↦ let ⟨π', h, _, h'⟩ := exists_mem_H₃ (by lia) π; ⟨π', h, h'⟩, p1_injOn hg⟩

/-! ### Section 3: estimation -/

/-- **Eqs. (28)–(30)**. The maximum likelihood estimates of the parameters of `p₁` are the solutions
of the likelihood equations. -/
theorem likelihood_equations (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₃ g) x π ↔ π ∈ H₃ g ∧ mutuals x = ∑ i, ∑ j with i < j, (tables π).m i j ∧
      (∀ i, outDegree x i = ∑ j, ((tables π).m i j + (tables π).a i j)) ∧
      ∀ j, inDegree x j = ∑ i, ((tables π).m i j + (tables π).a i j) := by
  simp only [isMLE_iff, expect_mutuals, expect_outDegree, expect_inDegree]

/-- **Section 3.1**. The iterative scaling algorithm of Eqs. (31)–(41) converges, from every start
in the family `p₁`, to a solution `t` of the likelihood equations that attains the least upper bound
of the likelihood. When the parameters have a maximum likelihood estimate `π`, the limit consists of
the probabilities of Eqs. (22)–(24) for `π`. -/
theorem iterative_scaling (x : AdjMatrix g) : ∃ t : Tables g, IsDyadLaw t ∧
    IsLUB ((fun π ↦ p1 π x) '' H₃ g) (dyadProb t x) ∧
    (mutuals x = ∑ i, ∑ j with i < j, t.m i j ∧ (∀ i, outDegree x i = ∑ j, (t.m i j + t.a i j)) ∧
      ∀ j, inDegree x j = ∑ i, (t.m i j + t.a i j)) ∧
    (∀ π, IsMLE (H₃ g) x π → t = tables π) ∧
    ∀ (π₀ : Params g) (i j : Fin g),
      Tendsto (fun k ↦ ((cycle x)^[k] (tables π₀)).m i j) atTop (𝓝 (t.m i j)) ∧
      Tendsto (fun k ↦ ((cycle x)^[k] (tables π₀)).a i j) atTop (𝓝 (t.a i j)) ∧
      Tendsto (fun k ↦ ((cycle x)^[k] (tables π₀)).n i j) atTop (𝓝 (t.n i j)) := by
  obtain ⟨t, ht, he, h⟩ := cycle_tendsto x
  exact ⟨t, ht.isDyadLaw, ht.isLUB, he, fun π hπ ↦ ht.unique (by simp) hπ.isFit, h⟩

/-- **Section 3.1**. The algorithm of Eqs. (47)–(53) for the submodel `ρ = 0` converges, from every
start in the submodel, to probabilities `p̂_ij` of the ties that attain the least upper bound of the
likelihood. When the parameters have a maximum likelihood estimate `π`, these are the probabilities
for `π`. -/
theorem iterative_scaling_ties (x : AdjMatrix g) : ∃ p : Fin g → Fin g → ℝ,
    IsLUB ((fun π ↦ p1 π x) '' H₁ g)
      (∏ i, ∏ j with j ≠ i, if x.1 i j then p i j else 1 - p i j) ∧
    ((∀ i, outDegree x i = ∑ j, p i j) ∧ ∀ j, inDegree x j = ∑ i, p i j) ∧
    (∀ π, IsMLE (H₁ g) x π → ∀ i j, p i j = (tables π).m i j + (tables π).a i j) ∧
    ∀ (t₀ : TieTables g) (π₀ : Params g), π₀.ρ = 0 →
      (∀ i j, t₀.p i j = (tables π₀).m i j + (tables π₀).a i j) →
      (∀ i j, t₀.q i j = (tables π₀).n i j + (tables π₀).a j i) → ∀ i j,
        Tendsto (fun k ↦ ((tieCycle x)^[k] t₀).p i j) atTop (𝓝 (p i j)) := by
  obtain ⟨t, ht, h⟩ := tieCycle_tendsto x
  obtain ⟨t', ht', he, -⟩ := cycle_H₁_tendsto x
  obtain rfl := ht.unique (by simp) ht'
  refine ⟨(tiesOf t).p, ?_, he, fun π hπ i j ↦ ?_, fun t₀ π₀ hπ₀ hp hq i j ↦ ?_⟩
  · rw [← dyadProb_eq_prod_ties ht]
    exact ht.isLUB
  · rw [ht.unique (by simp) hπ.isFit]
    rfl
  · obtain rfl : t₀ = tiesOf (tables π₀) := by
      ext i j
      exacts [hp i j, hq i j]
    exact (h π₀ hπ₀ i j).1

/-- **Eq. (54)**. Under `ρ = 0` and `β_j = 0` the maximum likelihood estimate of the probability
`p_i` of a tie from node `i` is `X_{i+} / (g - 1)`. -/
theorem equation54 (hg : 2 ≤ g) (x : AdjMatrix g) (π : Params g) :
    IsMLE (H₀ g) x π ↔ π ∈ H₀ g ∧
      ∀ i, Real.exp (π.θ + π.α i) / (1 + Real.exp (π.θ + π.α i)) = outDegree x i / (g - 1) :=
  Holland1981.equation54 hg x π

/-- **Eq. (66)**. Under `α_i = β_j = 0` the maximum likelihood estimate of `ρ` is
`log (4 M N / A²)`. -/
theorem equation66 (x : AdjMatrix g) (hM : 0 < mutuals x) (hA : 0 < asymmetrics x)
    (hN : 0 < nulls x) (π : Params g) :
    IsMLE {π | π.α = 0 ∧ π.β = 0} x π ↔
      π = ⟨Real.log (4 * mutuals x * nulls x / asymmetrics x ^ 2),
        Real.log (asymmetrics x / (2 * nulls x)), 0, 0⟩ :=
  Holland1981.equation66 x hM hA hN π

/-! ### Section 3: tests -/

/-- **p. 41**. The uniformly most powerful unbiased test of `H₀` against `H₂` is the two-sided test
based on the conditional distribution of `M` given the out-degrees, in which the digraphs are equally
likely. -/
theorem umpu_reciprocity {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∃ φ, IsConditionalTest (fun x : AdjMatrix g ↦ (mutuals x : ℝ)) outDegree a φ) ∧
      ∀ φ, IsConditionalTest (fun x : AdjMatrix g ↦ (mutuals x : ℝ)) outDegree a φ →
        IsUMPUnbiasedTest p1 (H₀ g) (H₂ g \ H₀ g) a φ :=
  isUMPUnbiasedTest_mutuals ha

/-- **Eq. (61)**. For every statistic `Z`, the uniformly most powerful unbiased test of `δ = 0`
against `δ ≠ 0` in the family `p₂` is the two-sided test based on the conditional distribution of `Z`
given `M`, the out-degrees and the in-degrees, in which the digraphs are equally likely. -/
theorem umpu_goodness_of_fit (Z : AdjMatrix g → ℝ) {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    (∃ φ, IsConditionalTest Z (fun x ↦ (mutuals x, outDegree x, inDegree x)) a φ) ∧
      ∀ φ, IsConditionalTest Z (fun x ↦ (mutuals x, outDegree x, inDegree x)) a φ →
        IsUMPUnbiasedTest (fun (ϑ : ℝ × Params g) ↦ p2 Z ϑ.1 ϑ.2)
          {ϑ | ϑ.1 = 0 ∧ ϑ.2 ∈ H₃ g} {ϑ | ϑ.1 ≠ 0 ∧ ϑ.2 ∈ H₃ g} a φ :=
  isUMPUnbiasedTest_p2 Z ha

/-- **p. 43**. There are 16 nonisomorphic triads of a digraph. -/
theorem sixteen_triads : ∃ T : Fin 16 → AdjMatrix 3, ∀ y : AdjMatrix 3,
    ∃! k, ∃ σ : Equiv.Perm (Fin 3), ∀ i j, y.1 (σ i) (σ j) = (T k).1 i j :=
  ⟨triad, existsUnique_isomorphic_triad⟩

/-- **Eqs. (63) and (64)**. If `T` is normal with mean `μ` and covariance matrix `Σ`, then the
maximum over `w` of the squares of `τ(w) = (w'T - w'μ) / √(w'Σw)` has the chi-squared distribution
whose number of degrees of freedom is the rank of `Σ`. -/
theorem tau_sq_max_chiSquared {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hr : 0 < S.rank) (μ : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S).map (fun T : EuclideanSpace ℝ ι ↦ ⨆ w : ι → ℝ,
      ((w ⬝ᵥ T.ofLp - w ⬝ᵥ μ.ofLp) / √(w ⬝ᵥ S *ᵥ w)) ^ 2) = gammaMeasure (S.rank / 2) (1 / 2) :=
  map_tauSqMax_multivariateGaussian hS hr μ

/-! ### Section 4: an empirical example -/

/-- **p. 47**. For Sampson's data the log-likelihood ratio statistic of the test of `H₁`, `ρ = 0`,
against `H₃` is 30.41. -/
theorem llr_sampson : |-2 * Real.log (sSup ((fun π ↦ p1 π sampson) '' H₁ 18) /
    sSup ((fun π ↦ p1 π sampson) '' H₃ 18)) - 30.41| ≤ 0.005 :=
  Holland1981.llr_sampson

/-! ### Section 5: two relationships -/

/-- **Eqs. (68)–(79)**. Let the vectors `(X_ij, X_ji, Y_ij, Y_ji)`, `i < j`, be independent, and let
the logarithms of their probabilities have the form of Eq. (73) with the restrictions of
Eqs. (74)–(78). Then `(X, Y)` has the bivariate distribution `p₁(x, y)`. -/
theorem equation79 [IsProbabilityMeasure P] {X Y : Ω → AdjMatrix g} (hX : Measurable X)
    (hY : Measurable Y) (π : BivariateParams g) (c : Fin g → Fin g → ℝ)
    (indep : iIndepFun (fun (e : {e : Fin g × Fin g // e.1 < e.2}) ω ↦ ((X ω).1 e.1.1 e.1.2,
      (X ω).1 e.1.2 e.1.1, (Y ω).1 e.1.1 e.1.2, (Y ω).1 e.1.2 e.1.1)) P)
    (prob : ∀ i j, i < j → ∀ t u v w : Bool, P.real {ω | (X ω).1 i j = t ∧ (X ω).1 j i = u ∧
      (Y ω).1 i j = v ∧ (Y ω).1 j i = w} = c i j * Real.exp (
        (π.fst.θ + π.fst.α i + π.fst.β j) * t.toNat + (π.fst.θ + π.fst.α j + π.fst.β i) * u.toNat +
        (π.snd.θ + π.snd.α i + π.snd.β j) * v.toNat + (π.snd.θ + π.snd.α j + π.snd.β i) * w.toNat +
        π.fst.ρ * (t.toNat * u.toNat) + π.snd.ρ * (v.toNat * w.toNat) +
        π.θ₁₂ * (t.toNat * v.toNat + u.toNat * w.toNat) +
        π.ρ₁₂ * (t.toNat * w.toNat + u.toNat * v.toNat))) (x y : AdjMatrix g) :
    P.real {ω | X ω = x ∧ Y ω = y} = bivariateP1 π x y :=
  bivariateP1_of_dyads hX hY π c (q := fun i j t u v w ↦ P.real {ω | (X ω).1 i j = t ∧
    (X ω).1 j i = u ∧ (Y ω).1 i j = v ∧ (Y ω).1 j i = w}) ⟨indep, fun _ _ _ _ _ _ _ ↦ rfl⟩ prob x y

/-- **p. 49**. If `ρ₁₂ = θ₁₂ = 0`, then `p₁(x, y) = p₁(x) p₁(y)`. -/
theorem bivariateP1_eq_mul (π₁ π₂ : Params g) (x y : AdjMatrix g) :
    bivariateP1 ⟨π₁, π₂, 0, 0⟩ x y = p1 π₁ x * p1 π₂ y :=
  Holland1981.bivariateP1_eq_mul π₁ π₂ x y

end Holland1981Challenge
