module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Holland1981/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project or from any other repository of the collection. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ} {Ω : Type*}

/-! ### Directed graphs and their statistics -/

/-- `G`, the set of the `g`-by-`g` adjacency matrices of the directed graphs on `g` nodes (p. 34 and
p. 36): `x.1 i j` says whether node `i` relates to node `j`, and `X_ii = 0` by convention. -/
abbrev AdjMatrix (g : ℕ) : Type := {x : Fin g → Fin g → Bool // ∀ i, x i i = false}

/-- The entry `X_ij` of an adjacency matrix, as the number 0 or 1 (p. 34). -/
def entry (x : AdjMatrix g) (i j : Fin g) : ℕ := (x.1 i j).toNat

/-- `M`, the number of mutual pairs, Eq. (1) (`holland1981:eq:1`). -/
def mutuals (x : AdjMatrix g) : ℕ := ∑ i, ∑ j with i < j, entry x i j * entry x j i

/-- `A`, the number of nonreciprocated pairs (p. 46). -/
def asymmetrics (x : AdjMatrix g) : ℕ := #{e : Fin g × Fin g | e.1 < e.2 ∧ x.1 e.1 e.2 ≠ x.1 e.2 e.1}

/-- `N`, the number of null pairs (p. 46). -/
def nulls (x : AdjMatrix g) : ℕ :=
  #{e : Fin g × Fin g | e.1 < e.2 ∧ x.1 e.1 e.2 = false ∧ x.1 e.2 e.1 = false}

/-- `X_{+j}`, the in-degree of node `j`, Eq. (2) (`holland1981:eq:2`). -/
def inDegree (x : AdjMatrix g) (j : Fin g) : ℕ := ∑ i, entry x i j

/-- `X_{i+}`, the out-degree of node `i`, Eq. (5) (`holland1981:eq:5`). -/
def outDegree (x : AdjMatrix g) (i : Fin g) : ℕ := ∑ j, entry x i j

/-- `X_{++}`, the number of directed edges. -/
def edges (x : AdjMatrix g) : ℕ := ∑ i, ∑ j, entry x i j

/-- `X̄`, the mean of the in-degrees, Eq. (3) (`holland1981:eq:3`). -/
noncomputable def meanDegree (x : AdjMatrix g) : ℝ := (∑ j, (inDegree x j : ℝ)) / g

/-- `V(in)`, the variance of the in-degrees, Eq. (4) (`holland1981:eq:4`). -/
noncomputable def varIn (x : AdjMatrix g) : ℝ :=
  (∑ j, ((inDegree x j : ℝ) - meanDegree x) ^ 2) / g

/-- `V(out)`, the variance of the out-degrees (p. 35). -/
noncomputable def varOut (x : AdjMatrix g) : ℝ :=
  (∑ i, ((outDegree x i : ℝ) - meanDegree x) ^ 2) / g

/-- The adjacency matrices with the out-degrees of `x`. The null model of p. 35 makes them equally
likely. -/
def sameOutDegrees (x : AdjMatrix g) : Finset (AdjMatrix g) :=
  {y | ∀ i, outDegree y i = outDegree x i}

/-! ### The `p₁` distribution -/

/-- `π = (ρ, θ, α₁, …, α_g, β₁, …, β_g)`, the parameters of the `p₁` distribution, Eq. (26)
(`holland1981:eq:26`): reciprocity `ρ`, density `θ`, productivity `α_i` and attractiveness `β_j`. -/
@[ext]
structure Params (g : ℕ) where
  /-- The reciprocity parameter. -/
  ρ : ℝ
  /-- The density parameter. -/
  θ : ℝ
  /-- The productivity parameters. -/
  α : Fin g → ℝ
  /-- The attractiveness parameters. -/
  β : Fin g → ℝ

/-- `exp (ρ m + θ x_{++} + ∑_i α_i x_{i+} + ∑_j β_j x_{+j})`, Eq. (8) (`holland1981:eq:8`). -/
noncomputable def weight (π : Params g) (x : AdjMatrix g) : ℝ :=
  Real.exp (π.ρ * mutuals x + π.θ * edges x + ∑ i, π.α i * outDegree x i +
    ∑ j, π.β j * inDegree x j)

/-- `K(ρ, θ, {α_i}, {β_j})`, the normalizing constant of Eq. (8) (`holland1981:eq:8`). -/
noncomputable def normalizer (π : Params g) : ℝ := (∑ y, weight π y)⁻¹

/-- The probability function `p₁` on `G`, Eq. (8) (`holland1981:eq:8`). -/
noncomputable def p1 (π : Params g) (x : AdjMatrix g) : ℝ := weight π x * normalizer π

/-- The expected value of a statistic under the `p₁` distribution. -/
noncomputable def expect (π : Params g) (f : AdjMatrix g → ℝ) : ℝ := ∑ x, p1 π x * f x

/-! ### The dyads -/

/-- The arrays `(m_ij)`, `(a_ij)` and `(n_ij)` of the probabilities of a mutual dyad `(1, 1)`, an
asymmetric dyad `(1, 0)` and a null dyad `(0, 0)`, Eqs. (9)–(11) (`holland1981:eq:9`), or of
approximations to them (p. 40). -/
@[ext]
structure Tables (g : ℕ) where
  /-- The probabilities of the mutual dyads. -/
  m : Fin g → Fin g → ℝ
  /-- The probabilities of the asymmetric dyads. -/
  a : Fin g → Fin g → ℝ
  /-- The probabilities of the null dyads. -/
  n : Fin g → Fin g → ℝ

/-- The random adjacency matrix `X` has independent dyads `D_ij = (X_ij, X_ji)`, `i < j`, with the
probabilities `m_ij`, `a_ij` and `n_ij` of Eqs. (9)–(11) (`holland1981:eq:9`). -/
structure HasDyads [MeasurableSpace Ω] (X : Ω → AdjMatrix g) (P : Measure Ω) (t : Tables g) :
    Prop where
  indep : iIndepFun (fun (e : {e : Fin g × Fin g // e.1 < e.2}) ω ↦
    ((X ω).1 e.1.1 e.1.2, (X ω).1 e.1.2 e.1.1)) P
  prob_mutual : ∀ i j, i < j → P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = true} = t.m i j
  prob_asymmetric : ∀ i j, i ≠ j → P.real {ω | (X ω).1 i j = true ∧ (X ω).1 j i = false} = t.a i j
  prob_null : ∀ i j, i < j → P.real {ω | (X ω).1 i j = false ∧ (X ω).1 j i = false} = t.n i j

/-- The product of Eq. (13) (`holland1981:eq:13`): the probability of `x` when the dyads are
independent with the probabilities `t`. -/
noncomputable def dyadProb (t : Tables g) (x : AdjMatrix g) : ℝ :=
  (∏ i, ∏ j with i < j, t.m i j ^ (entry x i j * entry x j i)) *
    (∏ i, ∏ j with j ≠ i, t.a i j ^ (entry x i j * (1 - entry x j i))) *
    ∏ i, ∏ j with i < j, t.n i j ^ ((1 - entry x i j) * (1 - entry x j i))

/-- `ρ_ij = log ((m_ij n_ij) / (a_ij a_ji))`, Eq. (15) (`holland1981:eq:15`). -/
noncomputable def rhoOf (t : Tables g) (i j : Fin g) : ℝ :=
  Real.log (t.m i j * t.n i j / (t.a i j * t.a j i))

/-- `θ_ij = log (a_ij / n_ij)`, Eq. (16) (`holland1981:eq:16`). -/
noncomputable def thetaOf (t : Tables g) (i j : Fin g) : ℝ := Real.log (t.a i j / t.n i j)

/-- The conventions of p. 39 and Eq. (12) (`holland1981:eq:12`): the arrays `(m_ij)` and `(n_ij)`
are symmetric, the three have zero diagonals, their entries are not negative, and the four
probabilities of a dyad add up to 1. -/
structure IsDyadLaw (t : Tables g) : Prop where
  m_comm : ∀ i j, t.m i j = t.m j i
  n_comm : ∀ i j, t.n i j = t.n j i
  diag : ∀ i, t.m i i = 0 ∧ t.a i i = 0 ∧ t.n i i = 0
  nonneg : ∀ i j, 0 ≤ t.m i j ∧ 0 ≤ t.a i j ∧ 0 ≤ t.n i j
  sum_eq_one : ∀ i j, i ≠ j → t.m i j + t.a i j + t.a j i + t.n i j = 1

/-- `k_ij`, Eq. (25) (`holland1981:eq:25`). -/
noncomputable def kappa (π : Params g) (i j : Fin g) : ℝ :=
  1 + Real.exp (π.θ + π.α i + π.β j) + Real.exp (π.θ + π.α j + π.β i) +
    Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j)

/-- The probabilities `m_ij`, `a_ij` and `n_ij` in terms of the exponential parameters,
Eqs. (22)–(24) (`holland1981:eq:22`), with the zero diagonals of p. 39. -/
noncomputable def tables (π : Params g) : Tables g where
  m i j := if i = j then 0 else
    Real.exp (π.ρ + 2 * π.θ + π.α i + π.α j + π.β i + π.β j) / kappa π i j
  a i j := if i = j then 0 else Real.exp (π.θ + π.α i + π.β j) / kappa π i j
  n i j := if i = j then 0 else 1 / kappa π i j

/-! ### The hypotheses within the `p₁` distribution, and maximum likelihood -/

/-- `H₃`: all the parameters are unconstrained, Eq. (58) (`holland1981:eq:58`), but for the
identifying constraint `α_+ = β_+ = 0` of Eq. (8). -/
def H₃ (g : ℕ) : Set (Params g) := {π | ∑ i, π.α i = 0 ∧ ∑ j, π.β j = 0}

/-- `H₂ : {β_j = 0}`, Eq. (57) (`holland1981:eq:57`). -/
def H₂ (g : ℕ) : Set (Params g) := {π | π ∈ H₃ g ∧ ∀ j, π.β j = 0}

/-- `H₁ : ρ = 0`, Eq. (56) (`holland1981:eq:56`). -/
def H₁ (g : ℕ) : Set (Params g) := {π | π ∈ H₃ g ∧ π.ρ = 0}

/-- `H₀ : ρ = 0, {β_j = 0}`, Eq. (55) (`holland1981:eq:55`). -/
def H₀ (g : ℕ) : Set (Params g) := {π | π ∈ H₃ g ∧ π.ρ = 0 ∧ ∀ j, π.β j = 0}

/-- `π` is a maximum likelihood estimate of the parameters under the hypothesis `H`, for the
observed adjacency matrix `x` (p. 39). -/
def IsMLE (H : Set (Params g)) (x : AdjMatrix g) (π : Params g) : Prop :=
  π ∈ H ∧ ∀ π' ∈ H, p1 π' x ≤ p1 π x

/-! ### The iterative scaling algorithms -/

/-- The row step, Eqs. (31)–(33) (`holland1981:eq:31`). -/
noncomputable def rowStep (x : AdjMatrix g) (t : Tables g) : Tables g :=
  let F : Fin g → ℝ := fun i ↦ outDegree x i / ∑ j, (t.m i j + t.a i j)
  let K : ℝ := (g * (g - 1) - edges x) / ∑ i, ∑ j, (t.a i j + t.n i j)
  { m := fun i j ↦ t.m i j * √(F i * F j)
    a := fun i j ↦ t.a i j * √(F i * K)
    n := fun i j ↦ t.n i j * K }

/-- The column step, Eqs. (34)–(36) (`holland1981:eq:34`). -/
noncomputable def columnStep (x : AdjMatrix g) (t : Tables g) : Tables g :=
  let G : Fin g → ℝ := fun j ↦ inDegree x j / ∑ i, (t.m i j + t.a i j)
  let K : ℝ := (g * (g - 1) - edges x) / ∑ i, ∑ j, (t.a i j + t.n i j)
  { m := fun i j ↦ t.m i j * √(G i * G j)
    a := fun i j ↦ t.a i j * √(G j * K)
    n := fun i j ↦ t.n i j * K }

/-- The mutual step, Eqs. (37)–(39) (`holland1981:eq:37`). -/
noncomputable def mutualStep (x : AdjMatrix g) (t : Tables g) : Tables g :=
  let H : ℝ := mutuals x / (1 / 2 * ∑ i, ∑ j, t.m i j)
  let L : ℝ := (g.choose 2 - mutuals x) / (g.choose 2 - 1 / 2 * ∑ i, ∑ j, t.m i j)
  { m := fun i j ↦ t.m i j * H
    a := fun i j ↦ t.a i j * L
    n := fun i j ↦ t.n i j * L }

/-- The normalizing step, Eqs. (40) and (41) (`holland1981:eq:40`). -/
noncomputable def normalizingStep (t : Tables g) : Tables g :=
  let R : Fin g → Fin g → ℝ := fun i j ↦ t.m i j + t.a i j + t.a j i + t.n i j
  { m := fun i j ↦ t.m i j / R i j
    a := fun i j ↦ t.a i j / R i j
    n := fun i j ↦ t.n i j / R i j }

/-- One cycle of the algorithm for the full `p₁` distribution: the row, column, mutual and
normalizing steps (p. 40). -/
noncomputable def cycle (x : AdjMatrix g) (t : Tables g) : Tables g :=
  normalizingStep (mutualStep x (columnStep x (rowStep x t)))

/-- The tables `(p_ij)` and `(q_ij)` of the second algorithm, Eqs. (42) and (43)
(`holland1981:eq:42`). -/
@[ext]
structure TieTables (g : ℕ) where
  /-- The probabilities that `X_ij = 1`. -/
  p : Fin g → Fin g → ℝ
  /-- The probabilities that `X_ij = 0`. -/
  q : Fin g → Fin g → ℝ

/-- One cycle of the second algorithm, for `ρ = 0`: the row step, Eqs. (47) and (48), the column
step, Eqs. (49) and (50), and the normalizing step, Eqs. (51)–(53) (`holland1981:eq:47`). -/
noncomputable def tieCycle (x : AdjMatrix g) (t : TieTables g) : TieTables g :=
  let row : TieTables g :=
    { p := fun i j ↦ t.p i j * (outDegree x i / ∑ k, t.p i k)
      q := fun i j ↦ t.q i j * ((g - 1 - outDegree x i) / ∑ k, t.q i k) }
  let column : TieTables g :=
    { p := fun i j ↦ row.p i j * (inDegree x j / ∑ k, row.p k j)
      q := fun i j ↦ row.q i j * ((g - 1 - inDegree x j) / ∑ k, row.q k j) }
  { p := fun i j ↦ column.p i j / (column.p i j + column.q i j)
    q := fun i j ↦ column.q i j / (column.p i j + column.q i j) }

/-! ### Tests -/

/-- `p₂`, the extension of `p₁` by a parameter `δ` and a statistic `Z(x)`, Eq. (61)
(`holland1981:eq:61`). -/
noncomputable def p2 (Z : AdjMatrix g → ℝ) (δ : ℝ) (π : Params g) (x : AdjMatrix g) : ℝ :=
  Real.exp (δ * Z x) * weight π x / ∑ y, Real.exp (δ * Z y) * weight π y

/-- `φ x` is the probability with which a test rejects the hypothesis `H` for the data `x`. The test
is unbiased at level `a` against the alternative `H'`, for the probability functions `f`: it rejects
with probability at most `a` under `H`, and at least `a` under `H'`. -/
structure IsUnbiasedTest {Θ : Type*} (f : Θ → AdjMatrix g → ℝ) (H H' : Set Θ) (a : ℝ)
    (φ : AdjMatrix g → ℝ) : Prop where
  mem_Icc : ∀ x, φ x ∈ Set.Icc 0 1
  level : ∀ ϑ ∈ H, ∑ x, f ϑ x * φ x ≤ a
  power : ∀ ϑ ∈ H', a ≤ ∑ x, f ϑ x * φ x

/-- The test `φ` is uniformly most powerful among the unbiased tests of level `a` of `H` against
`H'`. -/
structure IsUMPUnbiasedTest {Θ : Type*} (f : Θ → AdjMatrix g → ℝ) (H H' : Set Θ) (a : ℝ)
    (φ : AdjMatrix g → ℝ) : Prop extends IsUnbiasedTest f H H' a φ where
  optimal : ∀ ψ, IsUnbiasedTest f H H' a ψ → ∀ ϑ ∈ H', ∑ x, f ϑ x * ψ x ≤ ∑ x, f ϑ x * φ x

/-- The two-sided test of level `a` based on the conditional distribution of the statistic `U` given
the statistic `T`, when the adjacency matrices are equally likely: given `T = t` it rejects when `U`
is outside `[C₁ t, C₂ t]` and accepts when `U` is inside, with randomization at the two ends only,
and its size and its conditional covariance with `U` are those of the constant test `a`. -/
structure IsConditionalTest {τ : Type*} [DecidableEq τ] (U : AdjMatrix g → ℝ)
    (T : AdjMatrix g → τ) (a : ℝ) (φ : AdjMatrix g → ℝ) : Prop where
  mem_Icc : ∀ x, φ x ∈ Set.Icc 0 1
  exists_bounds : ∃ C₁ C₂ γ₁ γ₂ : τ → ℝ, ∀ x,
    (U x < C₁ (T x) ∨ C₂ (T x) < U x → φ x = 1) ∧ (C₁ (T x) < U x ∧ U x < C₂ (T x) → φ x = 0) ∧
      (U x = C₁ (T x) → φ x = γ₁ (T x)) ∧ (U x = C₂ (T x) → φ x = γ₂ (T x))
  size : ∀ t, ∑ x with T x = t, φ x = a * #{x | T x = t}
  covariance : ∀ t, ∑ x with T x = t, U x * φ x = a * ∑ x with T x = t, U x

/-! ### Two relationships -/

/-- The parameters of the bivariate distribution `p₁(x, y)`: those of `X` and of `Y`, and the
parameters `ρ₁₂` and `θ₁₂` of their association, Eqs. (74)–(77) (`holland1981:eq:74`). -/
structure BivariateParams (g : ℕ) where
  /-- The parameters `ρ₁, θ₁, {α_i1}, {β_j1}` of the first relationship. -/
  fst : Params g
  /-- The parameters `ρ₂, θ₂, {α_i2}, {β_j2}` of the second relationship. -/
  snd : Params g
  /-- The parameter of the products `x_ij y_ji`. -/
  ρ₁₂ : ℝ
  /-- The parameter of the products `x_ij y_ij`. -/
  θ₁₂ : ℝ

/-- `C(x, y) = ∑_{i ≠ j} x_ij y_ij` (p. 49). -/
def crossTies (x y : AdjMatrix g) : ℕ := ∑ i, ∑ j with j ≠ i, entry x i j * entry y i j

/-- `R(x, y) = ∑_{i ≠ j} x_ij y_ji` (p. 49, which prints the sum over `i < j`: Eq. (73) sums
`ρ_12ij x_ij y_ji` over `i ≠ j`). -/
def crossReciprocal (x y : AdjMatrix g) : ℕ := ∑ i, ∑ j with j ≠ i, entry x i j * entry y j i

/-- The exponential in Eq. (79) (`holland1981:eq:79`). -/
noncomputable def bivariateWeight (π : BivariateParams g) (x y : AdjMatrix g) : ℝ :=
  weight π.fst x * weight π.snd y *
    Real.exp (π.ρ₁₂ * crossReciprocal x y + π.θ₁₂ * crossTies x y)

/-- The bivariate distribution `p₁(x, y)`, Eq. (79) (`holland1981:eq:79`). -/
noncomputable def bivariateP1 (π : BivariateParams g) (x y : AdjMatrix g) : ℝ :=
  bivariateWeight π x y / ∑ z : AdjMatrix g × AdjMatrix g, bivariateWeight π z.1 z.2

/-! ### Data -/

/-- The adjacency matrix of **Figure 5** (`holland1981:fig:5`), p. 45: the friendship data of Sampson
(1969) on 18 members of a monastery, as presented by White, Boorman and Breiger (1976). -/
def sampson : AdjMatrix 18 :=
  ⟨fun i j ↦ (!![0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0] :
    Matrix (Fin 18) (Fin 18) ℕ) i j == 1, by decide⟩

end Holland1981

-- END SHARED DEFINITIONS
