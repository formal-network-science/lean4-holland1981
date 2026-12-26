module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Generalized iterative scaling

The iterative scaling of Darroch and Ratcliff, applied cyclically to several sets of linear
constraints, for a nonnegative solution `y` of the constraints. Their paper assumes that `y` is
positive. Without this hypothesis the iterates still converge to a solution of the constraints, which
is a limit of members of the log-linear family of the start, and some of its entries may be zero.

A set of constraints is a matrix `A m : κ → ι → ℝ` with nonnegative entries and columns that add up
to 1. The step for the set `m` multiplies the entry `i` of `q` by
`∏ r, ((∑ j, A m r j * y j) / d m q r) ^ A m r i`. In the original algorithm the denominators are the
current values `∑ i, A m r i * q i` of the constraints. They may be larger, as long as their sum is at
most the total of `y`, except for one set `m₀` of the cycle. -/

@[expose] public section

namespace GeneralizedIterativeScaling

open Finset Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}

/-- The hypotheses on the sets of constraints `A m`, on the denominators `d` and on the solution
`y`. -/
structure IsScheme (A : Fin k → κ → ι → ℝ) (d : Fin k → (ι → ℝ) → κ → ℝ) (y : ι → ℝ)
    (m₀ : Fin k) : Prop where
  nonneg : ∀ m r i, 0 ≤ A m r i
  sum_eq_one : ∀ m i, ∑ r, A m r i = 1
  solution_nonneg : ∀ i, 0 ≤ y i
  le_denominator : ∀ m q, (∀ i, 0 ≤ q i) → ∑ i, q i ≤ ∑ i, y i →
    ∀ r, ∑ i, A m r i * q i ≤ d m q r
  sum_denominator_le : ∀ m q, (∀ i, 0 ≤ q i) → ∑ i, q i ≤ ∑ i, y i → ∑ r, d m q r ≤ ∑ i, y i
  denominator_eq : ∀ q r, d m₀ q r = ∑ i, A m₀ r i * q i

/-- The scaling step for one set of constraints. -/
noncomputable def step (A : κ → ι → ℝ) (d : (ι → ℝ) → κ → ℝ) (y q : ι → ℝ) : ι → ℝ :=
  fun i ↦ q i * ∏ r, ((∑ j, A r j * y j) / d q r) ^ A r i

/-- One cycle of the algorithm: the steps for the sets `0, 1, …, k - 1`, in this order. -/
noncomputable def cycle (A : Fin k → κ → ι → ℝ) (d : Fin k → (ι → ℝ) → κ → ℝ) (y q : ι → ℝ) : ι → ℝ :=
  (List.finRange k).foldl (fun q m ↦ step (A m) (d m) y q) q

variable {A : Fin k → κ → ι → ℝ} {d : Fin k → (ι → ℝ) → κ → ℝ} {y : ι → ℝ} {m₀ : Fin k}

/-- The iterates of generalized iterative scaling from a positive start `q₀` converge. The limit `u`
satisfies the constraints, and it is the limit of positive members `p n` of the log-linear family of
`q₀`: the vector `log (p n / q₀)` is orthogonal to every `w` that all the constraints annihilate. When
`q₀` satisfies the constraints of the set `m₀`, so do the `p n`. -/
theorem exists_tendsto (h : IsScheme A d y m₀) {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 < q₀ i)
    (hsum : ∑ i, q₀ i ≤ ∑ i, y i) :
    ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ m r, ∑ i, A m r i * u i = ∑ i, A m r i * y i) ∧
      Tendsto (fun n ↦ (cycle A d y)^[n] q₀) atTop (𝓝 u) ∧
      ∃ p : ℕ → ι → ℝ, (∀ n i, 0 < p n i) ∧ Tendsto p atTop (𝓝 u) ∧
        (∀ n (w : ι → ℝ), (∀ m r, ∑ i, A m r i * w i = 0) →
          ∑ i, w i * (Real.log (p n i) - Real.log (q₀ i)) = 0) ∧
        ((∀ r, ∑ i, A m₀ r i * q₀ i = ∑ i, A m₀ r i * y i) →
          ∀ n r, ∑ i, A m₀ r i * p n i = ∑ i, A m₀ r i * y i) := by
  sorry

/-- The limit is unique: two limits `u` and `v` of positive members of the log-linear family of `q₀`
that satisfy the same constraints are equal. The hypothesis on the constraints is that `u - v` is
orthogonal to `log (p n / q₀)` and to `log (r n / q₀)`. -/
theorem eq_of_tendsto {u v q₀ : ι → ℝ} (hsum : ∑ i, u i = ∑ i, v i) {p r : ℕ → ι → ℝ}
    (hp : ∀ n i, 0 < p n i) (hr : ∀ n i, 0 < r n i) (hpu : Tendsto p atTop (𝓝 u))
    (hrv : Tendsto r atTop (𝓝 v))
    (hp' : ∀ n, ∑ i, (u i - v i) * (Real.log (p n i) - Real.log (q₀ i)) = 0)
    (hr' : ∀ n, ∑ i, (u i - v i) * (Real.log (r n i) - Real.log (q₀ i)) = 0) : u = v := by
  sorry

end GeneralizedIterativeScaling
