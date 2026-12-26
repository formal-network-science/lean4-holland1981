module

public import Holland1981.Dyads
public import Mathlib.Probability.ConditionalProbability

/-! # Section 2.1: directed graphs with independent dyads

The distribution of a random adjacency matrix with independent dyads, its exponential form and its
natural parameters, Eqs. (9)–(18). -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory ProbabilityTheory

variable {g : ℕ} {Ω : Type*} [MeasurableSpace Ω] {X : Ω → AdjMatrix g} {P : Measure Ω} {t : Tables g}

/-- The probabilities of the dyads are positive, as the logarithms of Eqs. (15) and (16) need. -/
def Tables.IsPositive (t : Tables g) : Prop :=
  ∀ i j, i ≠ j → 0 < t.m i j ∧ 0 < t.a i j ∧ 0 < t.n i j

/-- **Eq. (12)** (`holland1981:eq:12:sum`), p. 36: `m_ij + a_ij + a_ji + n_ij = 1`. -/
theorem equation12 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t) {i j : Fin g}
    (hij : i < j) : t.m i j + t.a i j + t.a j i + t.n i j = 1 := by
  sorry

/-- **Eq. (13)** (`holland1981:eq:13:law`), p. 36: the probability distribution of a random
adjacency matrix with independent dyads. -/
theorem equation13 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (x : AdjMatrix g) : P.real {ω | X ω = x} = dyadProb t x := by
  sorry

/-- **p. 36, before Eq. (9)** (`holland1981:dyads-specify`): the values of `m_ij`, `a_ij` and `n_ij`
specify the distribution of `X` completely. A random adjacency matrix has independent dyads with
these probabilities if and only if its distribution is that of Eq. (13). -/
theorem hasDyads_iff [IsProbabilityMeasure P] (hX : Measurable X) (ht : IsDyadLaw t) :
    HasDyads X P t ↔ ∀ x, P.real {ω | X ω = x} = dyadProb t x := by
  sorry

/-- **Eq. (14)** (`holland1981:eq:14`), p. 36: the exponential form of Eq. (13). -/
theorem equation14 (ht : IsDyadLaw t) (hpos : t.IsPositive) (x : AdjMatrix g) :
    dyadProb t x = Real.exp (∑ i, ∑ j with i < j, rhoOf t i j * (entry x i j * entry x j i) +
      ∑ i, ∑ j with j ≠ i, thetaOf t i j * entry x i j) * ∏ i, ∏ j with i < j, t.n i j := by
  sorry

/-- **p. 36, after Eq. (16)** (`holland1981:natural-parameters`): the natural parameters `ρ_ij` and
`θ_ij` are equivalent to the original parameters `m_ij`, `a_ij` and `n_ij` subject to Eq. (12): all
the values of the natural parameters occur, each for one set of original parameters. -/
theorem natural_parameters (ρ θ : Fin g → Fin g → ℝ) (hρ : ∀ i j, ρ i j = ρ j i) :
    ∃! t : Tables g, IsDyadLaw t ∧ t.IsPositive ∧
      ∀ i j, i ≠ j → rhoOf t i j = ρ i j ∧ thetaOf t i j = θ i j := by
  sorry

/-- **Eq. (17)** (`holland1981:eq:17`), p. 36: `exp ρ_ij` is the ratio of the odds of `X_ij = 1`
given `X_ji = 1` to those given `X_ji = 0`. -/
theorem equation17 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (ht : IsDyadLaw t) (hpos : t.IsPositive) {i j : Fin g} (hij : i ≠ j) :
    Real.exp (rhoOf t i j) =
      ((cond P {ω | (X ω).1 j i = true}).real {ω | (X ω).1 i j = true} /
        (cond P {ω | (X ω).1 j i = true}).real {ω | (X ω).1 i j = false}) /
      ((cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = true} /
        (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = false}) := by
  sorry

/-- **p. 36, after Eq. (17)** (`holland1981:force-of-reciprocation`): `ρ_ij` is positive if and only
if `X_ij = 1` is more likely given `X_ji = 1` than given `X_ji = 0`. -/
theorem rhoOf_pos_iff [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (ht : IsDyadLaw t) (hpos : t.IsPositive) {i j : Fin g} (hij : i ≠ j) :
    0 < rhoOf t i j ↔ (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = true} <
      (cond P {ω | (X ω).1 j i = true}).real {ω | (X ω).1 i j = true} := by
  sorry

/-- **Eq. (18)** (`holland1981:eq:18`), p. 36: `exp θ_ij` is the odds of `X_ij = 1` given
`X_ji = 0`. -/
theorem equation18 [IsProbabilityMeasure P] (hX : Measurable X) (h : HasDyads X P t)
    (ht : IsDyadLaw t) (hpos : t.IsPositive) {i j : Fin g} (hij : i ≠ j) :
    Real.exp (thetaOf t i j) =
      (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = true} /
        (cond P {ω | (X ω).1 j i = false}).real {ω | (X ω).1 i j = false} := by
  sorry

end Holland1981
