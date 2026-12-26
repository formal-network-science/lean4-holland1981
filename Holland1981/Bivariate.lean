module

public import Holland1981.P1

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
  sorry

/-- The covariance of the entries of `x` and `y`, over the ordered pairs of distinct nodes. -/
noncomputable def entryCovariance (x y : AdjMatrix g) : ℝ :=
  (∑ i, ∑ j with j ≠ i, (entry x i j : ℝ) * entry y i j) / (g * (g - 1)) -
    edges x / (g * (g - 1)) * (edges y / (g * (g - 1)))

/-- The expected covariance of the entries of `X` and `Y`, when these are independent with `p₁`
distributions. -/
noncomputable def expectEntryCovariance (π₁ π₂ : Params g) : ℝ :=
  ∑ x, ∑ y, p1 π₁ x * p1 π₂ y * entryCovariance x y

/-- **p. 48** (`holland1981:artifact`): if the attractiveness parameters of two independent digraphs
are the same and are not all equal, the entries in `X` and `Y` exhibit an apparent positive
correlation. Here the productivity parameters are zero, and the reciprocity and density parameters
are arbitrary. -/
theorem expectEntryCovariance_pos {ρ₁ ρ₂ θ₁ θ₂ : ℝ} {β : Fin g → ℝ} (hβ : ∃ i j, β i ≠ β j) :
    0 < expectEntryCovariance ⟨ρ₁, θ₁, 0, β⟩ ⟨ρ₂, θ₂, 0, β⟩ := by
  sorry

/-- **p. 48** (`holland1981:artifact:wide`): with arbitrary productivity parameters, the apparent
correlation of `X` and `Y` is positive when the common attractiveness parameters vary widely: for
`β_j = t b_j`, with positive and negative `b_j`, once `t` is large. -/
theorem eventually_expectEntryCovariance_pos (ρ₁ ρ₂ θ₁ θ₂ : ℝ) (α₁ α₂ : Fin g → ℝ) {b : Fin g → ℝ}
    (hb : ∀ j, b j ≠ 0) (hpos : ∃ j, 0 < b j) (hneg : ∃ j, b j < 0) :
    ∀ᶠ t : ℝ in atTop, 0 < expectEntryCovariance ⟨ρ₁, θ₁, α₁, t • b⟩ ⟨ρ₂, θ₂, α₂, t • b⟩ := by
  sorry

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
  sorry

/-- **Eq. (72)** (`holland1981:eq:72`), p. 48: the joint probability distribution of `(X, Y)`. -/
theorem equation72 [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → AdjMatrix g} {q : BivariateTables g} (h : HasBivariateDyads X Y P q)
    (x y : AdjMatrix g) : P.real {ω | X ω = x ∧ Y ω = y} =
      ∏ i, ∏ j with i < j, ∏ t, ∏ u, ∏ v, ∏ w, q i j t u v w ^ dyadIndicator x y i j t u v w := by
  sorry

/-- **p. 48** (`holland1981:mutually-exclusive`): if the relationships are mutually exclusive, that
is, `X_ij = 1` implies `Y_ij = 0` and `X_ij = 0` implies `Y_ij = 1`, then `D_ij^(2)` has zero
probability of taking on the values with `X_ij = Y_ij` or `X_ji = Y_ji`, such as `(1, 1, 1, 1)`. -/
theorem prob_eq_zero_of_mutuallyExclusive [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → AdjMatrix g} {q : BivariateTables g} (h : HasBivariateDyads X Y P q)
    (hXY : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → (Y ω).1 i j = !(X ω).1 i j) {i j : Fin g} (hij : i < j)
    {t u v w : Bool} (htv : t = v ∨ u = w) : q i j t u v w = 0 := by
  sorry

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
  sorry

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

/-- **Eq. (79)** (`holland1981:eq:79`), p. 49: with the restrictions of Eqs. (74)–(78), the
distribution of `(X, Y)` is the bivariate distribution `p₁(x, y)`. -/
theorem equation79 [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → AdjMatrix g} (hX : Measurable X) (hY : Measurable Y) {q : BivariateTables g}
    (h : HasBivariateDyads X Y P q) (hq : ∀ i j, i < j → ∀ t u v w, 0 < q i j t u v w) {π : BivariateParams g}
    (hπ : IsRestrictedBy (dyadParams q) π) (x y : AdjMatrix g) :
    P.real {ω | X ω = x ∧ Y ω = y} = bivariateP1 π x y := by
  sorry

/-- **Eqs. (68)–(79)** (`holland1981:eq:79:dyads`), p. 49, with the probabilities of the dyads in the
exponential form of Eq. (73), restricted by Eqs. (74)–(78). -/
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
  sorry

/-- Every parameter vector of the bivariate `p₁` distribution arises from independent dyads with the
restrictions of Eqs. (74)–(78) (`holland1981:eq:79:exists`). -/
theorem exists_isRestrictedBy (π : BivariateParams g) : ∃ q : BivariateTables g,
    (∀ i j, i < j → (∀ t u v w, 0 < q i j t u v w) ∧ ∑ t, ∑ u, ∑ v, ∑ w, q i j t u v w = 1) ∧
      IsRestrictedBy (dyadParams q) π := by
  sorry

/-- **p. 49** (`holland1981:eq:79:independent`): if `ρ₁₂ = θ₁₂ = 0`, then
`p₁(x, y) = p₁(x) p₁(y)`, as given in Eq. (67). -/
theorem bivariateP1_eq_mul (π₁ π₂ : Params g) (x y : AdjMatrix g) :
    bivariateP1 ⟨π₁, π₂, 0, 0⟩ x y = p1 π₁ x * p1 π₂ y := by
  sorry

end Holland1981
