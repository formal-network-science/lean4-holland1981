module

public import Holland1981.Basic.Analysis.GeneralizedIterativeScaling

/-! # Darroch and Ratcliff (1972): generalized iterative scaling

J. N. Darroch and D. Ratcliff, *Generalized iterative scaling for log-linear models*, Annals of
Mathematical Statistics 43 (1972), 1470–1480, <https://doi.org/10.1214/aoms/1177692379>. -/

@[expose] public section

namespace External.DarrochRatcliff1972

open Finset Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One step of generalized iterative scaling: `p_i` is multiplied by
`∏ r, (h_r / ∑ j, a_rj p_j) ^ a_ri`. -/
noncomputable def step (a : κ → ι → ℝ) (h : κ → ℝ) (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ p i * ∏ r, (h r / ∑ j, a r j * p j) ^ a r i

/-- **Darroch and Ratcliff (1972), Theorem 1** (`darroch1972:theorem:1`). The constraints
`∑ i, a_ri p_i = h_r` are consistent: they have a positive solution. Then the iterates of the
algorithm from a positive sub-probability function `π` converge to the unique positive solution of
the constraints of the form `p_i = π_i ∏ r, l_r ^ a_ri`. -/
theorem theorem1 {a : κ → ι → ℝ} {h : κ → ℝ} {π : ι → ℝ} (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1)
    (ha : ∀ r i, 0 ≤ a r i) (ha1 : ∀ i, ∑ r, a r i = 1) (hh : ∀ r, 0 < h r) (hh1 : ∑ r, h r = 1)
    (consistent : ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ r, ∑ i, a r i * q i = h r) :
    ∃ p : ι → ℝ, ((∀ i, 0 < p i) ∧ (∀ r, ∑ i, a r i * p i = h r) ∧
        ∃ l : κ → ℝ, (∀ r, 0 < l r) ∧ ∀ i, p i = π i * ∏ r, l r ^ a r i) ∧
      (∀ p' : ι → ℝ, (∀ i, 0 < p' i) → (∀ r, ∑ i, a r i * p' i = h r) →
        (∃ l : κ → ℝ, (∀ r, 0 < l r) ∧ ∀ i, p' i = π i * ∏ r, l r ^ a r i) → p' = p) ∧
      Tendsto (fun n ↦ (step a h)^[n] π) atTop (𝓝 p) := by
  sorry

/-- **Darroch and Ratcliff (1972), Corollary 2** (`darroch1972:corollary:2`). The same for several
sets of constraints that have a common positive solution, whose steps are applied cyclically. -/
theorem corollary2 {k : ℕ} [NeZero k] {a : Fin k → κ → ι → ℝ} {h : Fin k → κ → ℝ} {π : ι → ℝ}
    (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i ≤ 1) (ha : ∀ m r i, 0 ≤ a m r i)
    (ha1 : ∀ m i, ∑ r, a m r i = 1) (hh : ∀ m r, 0 < h m r) (hh1 : ∀ m, ∑ r, h m r = 1)
    (consistent : ∃ q : ι → ℝ, (∀ i, 0 < q i) ∧ ∀ m r, ∑ i, a m r i * q i = h m r) :
    ∃ p : ι → ℝ, ((∀ i, 0 < p i) ∧ (∀ m r, ∑ i, a m r i * p i = h m r) ∧
        ∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧ ∀ i, p i = π i * ∏ m, ∏ r, l m r ^ a m r i) ∧
      (∀ p' : ι → ℝ, (∀ i, 0 < p' i) → (∀ m r, ∑ i, a m r i * p' i = h m r) →
        (∃ l : Fin k → κ → ℝ, (∀ m r, 0 < l m r) ∧ ∀ i, p' i = π i * ∏ m, ∏ r, l m r ^ a m r i) →
          p' = p) ∧
      ∀ q : ℕ → ι → ℝ, q 0 = π → (∀ n, q (n + 1) = step (a (Fin.ofNat k n)) (h (Fin.ofNat k n)) (q n)) →
        Tendsto q atTop (𝓝 p) := by
  sorry

end External.DarrochRatcliff1972
