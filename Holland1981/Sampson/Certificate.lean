module

public import Holland1981.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # A certificate for the estimates of the parameters for Sampson's data

The numbers behind the estimates of Section 4, in exact integer arithmetic. For each of the two
hypotheses, `ρ` free and `ρ = 0`, there is a member of the family with rational parameters close to
the maximum likelihood estimates: the factors `exp (θ + α_i)` (`outOdds`) and `exp (β_j)` (`inOdds`)
of the odds of the ties, and the odds ratio `exp ρ`, in units of `10⁻¹⁸`. The factor of the first
column is zero, because the first node has the in-degree zero. The expected values of the statistics
of these members differ from the observed ones by less than `10⁻¹⁵`.

The weights of the four values of a dyad are integers in units of `10⁻⁹⁰`. -/

@[expose] public section

namespace Holland1981.Certificate

open Finset

section Weights

variable (a b : Fin 18 → ℕ) (R : ℕ) (i j : Fin 18)

/-- The weight of a tie from `i` to `j` alone. -/
def tieWeight : ℕ := 10 ^ 54 * (a i * b j)

/-- The weight of a mutual dyad. -/
def mutualWeight : ℕ := R * ((a i * b j) * (a j * b i))

/-- The sum of the weights of the four values of a dyad. -/
def totalWeight : ℕ :=
  10 ^ 90 + tieWeight a b i j + tieWeight a b j i + mutualWeight a b R i j

/-- The weight of the value `(k, l)` of a dyad. -/
def valueWeight : Bool → Bool → ℕ
  | true, true => mutualWeight a b R i j
  | true, false => tieWeight a b i j
  | false, true => tieWeight a b j i
  | false, false => 10 ^ 90

/-- The probability of a tie from `i` to `j`, in units of `10⁻²⁰`, rounded down. -/
def tieTable : ℕ :=
  if i = j then 0
  else 10 ^ 20 * (tieWeight a b i j + mutualWeight a b R i j) / totalWeight a b R i j

/-- The probability of a mutual dyad, in units of `10⁻²⁰`, rounded down. -/
def mutualTable : ℕ := 10 ^ 20 * mutualWeight a b R i j / totalWeight a b R i j

/-- The expected degrees are the observed ones, to within `10⁻¹⁵`, and the probabilities of the
values `(1, 0)` and `(0, 0)` of the dyads are not small, but for the zeros of the first column. -/
def IsNearFit : Prop :=
  (∀ i, 10 ^ 20 * outDegree sampson i ≤ ∑ j, tieTable a b R i j + 9 * 10 ^ 4 ∧
    ∑ j, tieTable a b R i j ≤ 10 ^ 20 * outDegree sampson i + 9 * 10 ^ 4) ∧
  (∀ j, 10 ^ 20 * inDegree sampson j ≤ ∑ i, tieTable a b R i j + 9 * 10 ^ 4 ∧
    ∑ i, tieTable a b R i j ≤ 10 ^ 20 * inDegree sampson j + 9 * 10 ^ 4) ∧
  (∀ i j, i ≠ j → j ≠ 0 → totalWeight a b R i j ≤ 200 * tieWeight a b i j ∧
    totalWeight a b R i j ≤ 200 * 10 ^ 90) ∧
  (∀ i, 0 < a i) ∧ b 0 = 0 ∧ ∀ j ≠ 0, 0 < b j

instance : Decidable (IsNearFit a b R) := by
  unfold IsNearFit
  infer_instance

/-- The product over the dyads of the weights of their values in Sampson's data. -/
def dataWeight : ℕ :=
  ∏ i, ∏ j with i < j, valueWeight a b R i j (sampson.1 i j) (sampson.1 j i)

/-- The product over the dyads of the sums of the weights. -/
def weightTotal : ℕ := ∏ i, ∏ j with i < j, totalWeight a b R i j

end Weights

/-! ### The estimates under `H₃` -/

/-- The factors `exp (θ + α_i)` of the rows. -/
def outOdds : Fin 18 → ℕ :=
  ![260139773451794297, 38942511340680770, 60470208759670080, 102406827390671205,
    60470208759670080, 102406827390671205, 102406827390671205, 38942511340680770,
    60470208759670080, 38942511340680770, 102406827390671205, 102406827390671205,
    47901336855930464, 134280306360417718, 102406827390671205, 132198442003323931,
    102406827390671205, 78133341803070753]

/-- The factors `exp (β_j)` of the columns. -/
def inOdds : Fin 18 → ℕ :=
  ![0, 3498952350094339698, 1629967144472713342, 538509055742693878, 1629967144472713342,
    538509055742693878, 538509055742693878, 3498952350094339698, 1629967144472713342,
    3498952350094339698, 538509055742693878, 538509055742693878, 2451813167330859120,
    215498818007457530, 538509055742693878, 776299070127078877, 538509055742693878,
    1000776172124412216]

/-- The odds ratio `exp ρ`. -/
def oddsRatio : ℕ := 23404225164246814756

theorem isNearFit : IsNearFit outOdds inOdds oddsRatio := by
  decide +kernel

/-- The expected number of mutual dyads is 15, to within `10⁻¹⁵`, and the probability that the dyad
of the nodes 2 and 3 is mutual is not small. -/
theorem sum_mutualTable :
    15 * 10 ^ 20 ≤ ∑ i, ∑ j with i < j, mutualTable outOdds inOdds oddsRatio i j + 9 * 10 ^ 4 ∧
      ∑ i, ∑ j with i < j, mutualTable outOdds inOdds oddsRatio i j ≤ 15 * 10 ^ 20 + 9 * 10 ^ 4 ∧
      totalWeight outOdds inOdds oddsRatio 1 2 ≤
        200 * mutualWeight outOdds inOdds oddsRatio 1 2 := by
  decide +kernel

/-! ### The estimates under `H₁` -/

/-- The factors `exp (θ + α_i)` of the rows, for `ρ = 0`. -/
def outOddsZero : Fin 18 → ℕ :=
  ![278415659554130446, 219635366627310538, 208586236654091060, 198471566400540064,
    208586236654091060, 198471566400540064, 198471566400540064, 219635366627310538,
    208586236654091060, 219635366627310538, 198471566400540064, 198471566400540064,
    214015498165617850, 193841161089680313, 198471566400540064, 301928138436899571,
    198471566400540064, 203393649323632830]

/-- The factors `exp (β_j)` of the columns, for `ρ = 0`. -/
def inOddsZero : Fin 18 → ℕ :=
  ![0, 2558287216444453282, 1436102723064516035, 619359851179216601, 1436102723064516035,
    619359851179216601, 619359851179216601, 2558287216444453282, 1436102723064516035,
    2558287216444453282, 619359851179216601, 619359851179216601, 1949474031921540316,
    289665936946398928, 619359851179216601, 1023675188556112588, 619359851179216601,
    997739518552700431]

theorem isNearFit_zero : IsNearFit outOddsZero inOddsZero (10 ^ 18) := by
  decide +kernel

/-! ### The ratio of the likelihoods -/

/-- The ratio of the likelihoods of the two members is between `4.01 · 10⁶` and `4.022 · 10⁶`. -/
theorem likelihood_ratio_bounds :
    4010000 * (weightTotal outOdds inOdds oddsRatio * dataWeight outOddsZero inOddsZero (10 ^ 18)) ≤
        dataWeight outOdds inOdds oddsRatio * weightTotal outOddsZero inOddsZero (10 ^ 18) ∧
      dataWeight outOdds inOdds oddsRatio * weightTotal outOddsZero inOddsZero (10 ^ 18) ≤
        4022000 * (weightTotal outOdds inOdds oddsRatio *
          dataWeight outOddsZero inOddsZero (10 ^ 18)) := by
  decide +kernel

end Holland1981.Certificate
