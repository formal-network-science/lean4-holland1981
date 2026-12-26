module

public import Holland1981.ClosedForms
public import Holland1981.Hypotheses
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Section 3.3: the triad census

The sixteen isomorphism classes of triads of Figure 4, the triad census of a digraph, and the test
statistics `τ(w)` and `τ²(max)` of Eqs. (63) and (64). -/

@[expose] public section

namespace Holland1981

open Finset Matrix MeasureTheory ProbabilityTheory

variable {g : ℕ}

/-- Two digraphs on the same nodes are isomorphic. -/
def Isomorphic (x y : AdjMatrix g) : Prop :=
  ∃ σ : Equiv.Perm (Fin g), ∀ i j, y.1 (σ i) (σ j) = x.1 i j

/-- The digraph with the edges in the list `E`. -/
def ofEdges (E : List (Fin g × Fin g)) : AdjMatrix g :=
  ⟨fun i j ↦ decide (i ≠ j ∧ (i, j) ∈ E), fun i ↦ by simp⟩

/-- The sixteen triads of **Figure 4** (`holland1981:fig:4`), p. 43, in its order: 003, 012, 102,
021D, 021U, 021C, 111D, 111U, 030T, 030C, 201, 120D, 120U, 120C, 210 and 300. The nodes 0, 1 and 2
are those at the bottom left, at the top and at the bottom right. -/
def triad : Fin 16 → AdjMatrix 3 :=
  ![ofEdges [], ofEdges [(0, 1)], ofEdges [(0, 1), (1, 0)], ofEdges [(1, 0), (1, 2)],
    ofEdges [(0, 1), (2, 1)], ofEdges [(0, 1), (1, 2)], ofEdges [(1, 2), (0, 2), (2, 0)],
    ofEdges [(2, 1), (0, 2), (2, 0)], ofEdges [(0, 1), (1, 2), (0, 2)],
    ofEdges [(1, 0), (2, 1), (0, 2)], ofEdges [(0, 1), (1, 0), (0, 2), (2, 0)],
    ofEdges [(1, 0), (1, 2), (0, 2), (2, 0)], ofEdges [(0, 1), (2, 1), (0, 2), (2, 0)],
    ofEdges [(0, 1), (1, 2), (0, 2), (2, 0)], ofEdges [(0, 1), (1, 0), (1, 2), (0, 2), (2, 0)],
    ofEdges [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)]]

/-- **p. 43** (`holland1981:fig:4:classes`): there are 16 nonisomorphic triads of a digraph, those of
Figure 4. -/
theorem existsUnique_isomorphic_triad (y : AdjMatrix 3) : ∃! k, Isomorphic (triad k) y := by
  sorry

/-- **Figure 4, the codes** (`holland1981:fig:4:codes`), p. 43: the digits of the code of a triad are
the numbers of its mutual, asymmetric and null pairs. -/
theorem triad_code (k : Fin 16) : (mutuals (triad k), asymmetrics (triad k), nulls (triad k)) =
    ![(0, 0, 3), (0, 1, 2), (1, 0, 2), (0, 2, 1), (0, 2, 1), (0, 2, 1), (1, 1, 1), (1, 1, 1),
      (0, 3, 0), (0, 3, 0), (2, 0, 1), (1, 2, 0), (1, 2, 0), (1, 2, 0), (2, 1, 0), (3, 0, 0)] k := by
  sorry

/-- The nodes of `s` form a triad of `x` of the type `k`. -/
def IsTriadOn (x : AdjMatrix g) (s : Finset (Fin g)) (k : Fin 16) : Prop :=
  ∃ f : Fin 3 ↪ Fin g, univ.map f = s ∧ ∀ i j, x.1 (f i) (f j) = (triad k).1 i j

open Classical in
/-- `T`, the triad census of `x` (`holland1981:triad-census`), p. 43: its entry `k` is the number of
triples of nodes of `x` of the triad type `k`. -/
noncomputable def triadCensus (x : AdjMatrix g) (k : Fin 16) : ℕ :=
  #{s : Finset (Fin g) | IsTriadOn x s k}

/-- **p. 43** (`holland1981:triad-census:sum`): each of the `(g choose 3)` triples of nodes defines
one triad. -/
theorem sum_triadCensus (x : AdjMatrix g) : ∑ k, triadCensus x k = g.choose 3 := by
  sorry

/-- The number of intransitivities of `x` (p. 44): the triples of distinct nodes `i`, `j`, `k` with
`X_ij = 1` and `X_jk = 1` but `X_ik = 0`. -/
def intransitivities (x : AdjMatrix g) : ℕ :=
  #{e : Fin g × Fin g × Fin g | e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1 ≠ e.2.2 ∧ x.1 e.1 e.2.1 = true ∧
    x.1 e.2.1 e.2.2 = true ∧ x.1 e.1 e.2.2 = false}

/-- The weighting vector of the number of intransitivities. -/
def intransitivityWeights : Fin 16 → ℕ := ![0, 0, 0, 0, 0, 1, 1, 1, 0, 3, 2, 0, 0, 2, 1, 0]

/-- **p. 44** (`holland1981:intransitivity`): a weighting vector `w` for which `w'T` is the number of
intransitivities of `x`. -/
theorem sum_intransitivityWeights_mul (x : AdjMatrix g) :
    ∑ k, intransitivityWeights k * triadCensus x k = intransitivities x := by
  sorry

/-! ### The test statistics -/

section Statistics

variable {ι : Type*} [Fintype ι]

/-- `τ(w) = (w'T - w'μ) / √(w'Σw)`, **Eq. (63)** (`holland1981:eq:63`), p. 44. -/
noncomputable def tau (μ : ι → ℝ) (S : Matrix ι ι ℝ) (T w : ι → ℝ) : ℝ :=
  (w ⬝ᵥ T - w ⬝ᵥ μ) / √(w ⬝ᵥ S *ᵥ w)

/-- `τ²(max)`, the maximum of `τ²(w)` over `w`, **Eq. (64)** (`holland1981:eq:64`), p. 44. -/
noncomputable def tauSqMax (μ : ι → ℝ) (S : Matrix ι ι ℝ) (T : ι → ℝ) : ℝ :=
  ⨆ w, tau μ S T w ^ 2

/-- **Eq. (64)** (`holland1981:eq:64:max`), p. 44: the maximum is attained, when `T - μ` is in the
range of the covariance matrix `Σ`, as it is almost surely. -/
theorem exists_tau_sq_eq_tauSqMax {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (μ v : ι → ℝ) :
    ∃ w, tau μ S (μ + S *ᵥ v) w ^ 2 = tauSqMax μ S (μ + S *ᵥ v) ∧
      ∀ w', tau μ S (μ + S *ᵥ v) w' ^ 2 ≤ tau μ S (μ + S *ᵥ v) w ^ 2 := by
  sorry

/-- **p. 44** (`holland1981:eq:64:chi-squared`): if `T` is normal with mean `μ` and covariance matrix
`Σ`, the distribution of `τ²(max)` is chi-squared. Its number of degrees of freedom is the rank
of `Σ`. -/
theorem map_tauSqMax_multivariateGaussian [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hr : 0 < S.rank) (μ : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ S).map (fun T : EuclideanSpace ℝ ι ↦ tauSqMax μ S T) = chiSquared S.rank := by
  sorry

end Statistics

/-! ### The degrees of freedom -/

/-- `COR(out, in)`, the correlation of the out-degree and the in-degree of a node (p. 44). -/
noncomputable def corOutIn (x : AdjMatrix g) : ℝ :=
  (∑ i, ((outDegree x i : ℝ) - meanDegree x) * (inDegree x i - meanDegree x)) / g /
    √(varOut x * varIn x)

open Classical in
/-- The adjacency matrices with the values of `M`, `X̄`, `V(in)`, `V(out)` and `COR(out, in)` that `x`
has. -/
noncomputable def sameSummary (x : AdjMatrix g) : Finset (AdjMatrix g) :=
  {y | mutuals y = mutuals x ∧ meanDegree y = meanDegree x ∧ varIn y = varIn x ∧
    varOut y = varOut x ∧ corOutIn y = corOutIn x}

/-- `μ`, the conditional mean of the triad census given the five summary statistics of `x`, when the
adjacency matrices are equally likely. -/
noncomputable def censusMean (x : AdjMatrix g) (k : Fin 16) : ℝ :=
  (∑ y ∈ sameSummary x, (triadCensus y k : ℝ)) / #(sameSummary x)

/-- `Σ`, the conditional covariance matrix of the triad census given the five summary statistics of
`x`. -/
noncomputable def censusCovariance (x : AdjMatrix g) : Matrix (Fin 16) (Fin 16) ℝ :=
  .of fun k l ↦ (∑ y ∈ sameSummary x, ((triadCensus y k : ℝ) - censusMean x k) *
    (triadCensus y l - censusMean x l)) / #(sameSummary x)

/-- **p. 44** (`holland1981:eq:64:df`): when `μ` and `Σ` are the conditional moments of `T` given
`M`, `X̄`, `V(in)`, `V(out)` and `COR(out, in)`, there are at most `16 - 1 - 5 = 10` degrees of
freedom. -/
theorem rank_censusCovariance_le (x : AdjMatrix g) :
    (censusCovariance x).rank ≤ 16 - 1 - 5 := by
  sorry

/-- **p. 44** (`holland1981:eq:64:df-attained`): there are digraphs for which the number of degrees
of freedom is ten. -/
theorem exists_rank_censusCovariance_eq :
    ∃ x : AdjMatrix 6, (censusCovariance x).rank = 16 - 1 - 5 := by
  sorry

end Holland1981
