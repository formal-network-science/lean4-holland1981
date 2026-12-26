module

public import Holland1981.P1
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Holland1981.Introduction
meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-! # Section 2.2: simulated digraphs from the `p₁` distribution

The simulation procedure, and the four digraphs of Figure 3 with their summary statistics. -/

@[expose] public section

namespace Holland1981

open Finset MeasureTheory

variable {g : ℕ}

/-- **pp. 37 and 39** (`holland1981:simulation:dyad`): the value of the dyad `(X_ij, X_ji)` that a
uniform random number `u` simulates: `(1, 1)`, `(1, 0)`, `(0, 1)` or `(0, 0)`, on successive
intervals of the lengths `m_ij`, `a_ij`, `a_ji` and `n_ij`. -/
noncomputable def simulateDyad (t : Tables g) (i j : Fin g) (u : ℝ) : Bool × Bool :=
  if u < t.m i j then (true, true)
  else if u < t.m i j + t.a i j then (true, false)
  else if u < t.m i j + t.a i j + t.a j i then (false, true)
  else (false, false)

/-- The digraph simulated from one number `u e` for each dyad `e`. -/
noncomputable def simulate (t : Tables g) (u : {e : Fin g × Fin g // e.1 < e.2} → ℝ) :
    AdjMatrix g :=
  (Equiv.dyads (Fin g) false).symm fun e ↦ simulateDyad t e.1.1 e.1.2 (u e)

/-- A uniform random number simulates each of the four values of a dyad with its probability. -/
private theorem simulateDyad_law {t : Tables g} (ht : IsDyadLaw t) {i j : Fin g} (hij : i ≠ j)
    (d : Bool × Bool) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {u | simulateDyad t i j u = d} =
      t.cell i j d.1 d.2 := by
  obtain ⟨hm, ha, hn⟩ := ht.nonneg i j
  have ha' := (ht.nonneg j i).2.1
  have hsum := ht.sum_eq_one i j hij
  rw [measureReal_restrict_apply' measurableSet_Icc]
  -- Each value is simulated on an interval, given up to its two ends.
  have key : ∀ (a b c : ℝ) (s : Set ℝ), a ≤ b → b - a = c → Set.Ioo a b ⊆ s → s ⊆ Set.Icc a b →
      volume.real s = c := by
    intro a b c s hab hc h1 h2
    refine le_antisymm ?_ ?_
    · refine (measureReal_mono h2 measure_Icc_lt_top.ne).trans_eq ?_
      rw [Real.volume_real_Icc_of_le hab, hc]
    · refine Eq.trans_le ?_
        (measureReal_mono h1 (measure_ne_top_of_subset h2 measure_Icc_lt_top.ne))
      rw [Real.volume_real_Ioo_of_le hab, hc]
  have h1 : ∀ u, simulateDyad t i j u = d → (d = (true, true) ∧ u < t.m i j) ∨
      (d = (true, false) ∧ t.m i j ≤ u ∧ u < t.m i j + t.a i j) ∨
      (d = (false, true) ∧ t.m i j + t.a i j ≤ u ∧ u < t.m i j + t.a i j + t.a j i) ∨
      (d = (false, false) ∧ t.m i j + t.a i j + t.a j i ≤ u) := by
    rintro u rfl
    rw [simulateDyad]
    split_ifs with h1 h2 h3
    · exact .inl ⟨rfl, h1⟩
    · exact .inr (.inl ⟨rfl, not_lt.1 h1, h2⟩)
    · exact .inr (.inr (.inl ⟨rfl, not_lt.1 h2, h3⟩))
    · exact .inr (.inr (.inr ⟨rfl, not_lt.1 h3⟩))
  rcases d with ⟨_ | _, _ | _⟩
  · refine key (t.m i j + t.a i j + t.a j i) 1 _ _ (by linarith)
      (by simp only [Tables.cell]; linarith) ?_ ?_
    · rintro u ⟨hu, hu'⟩
      refine ⟨?_, by linarith, hu'.le⟩
      simp only [Set.mem_ofPred_eq, simulateDyad]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
    · rintro u ⟨hu, hu'⟩
      have := h1 u hu
      simp only [Prod.mk.injEq, reduceCtorEq, and_true, false_and, true_and, false_or] at this
      exact ⟨this, hu'.2⟩
  · refine key (t.m i j + t.a i j) (t.m i j + t.a i j + t.a j i) _ _ (by linarith)
      (by simp only [Tables.cell]; ring) ?_ ?_
    · rintro u ⟨hu, hu'⟩
      refine ⟨?_, by linarith, by linarith⟩
      simp only [Set.mem_ofPred_eq, simulateDyad]
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hu']
    · rintro u ⟨hu, hu'⟩
      have := h1 u hu
      simp only [Prod.mk.injEq, reduceCtorEq, and_true, false_and, true_and, false_or, and_false,
        or_false] at this
      exact ⟨this.1, this.2.le⟩
  · refine key (t.m i j) (t.m i j + t.a i j) _ _ (by linarith)
      (by simp only [Tables.cell]; ring) ?_ ?_
    · rintro u ⟨hu, hu'⟩
      refine ⟨?_, by linarith, by linarith⟩
      simp only [Set.mem_ofPred_eq, simulateDyad]
      rw [ite_eq_right (by linarith), ite_eq_left hu']
    · rintro u ⟨hu, hu'⟩
      have := h1 u hu
      simp only [Prod.mk.injEq, reduceCtorEq, and_true, false_and, true_and, false_or, and_false,
        or_false] at this
      exact ⟨this.1, this.2.le⟩
  · refine key 0 (t.m i j) _ _ (by linarith) (by simp only [Tables.cell]; ring) ?_ ?_
    · rintro u ⟨hu, hu'⟩
      refine ⟨?_, by linarith, by linarith⟩
      simp only [Set.mem_ofPred_eq, simulateDyad]
      rw [ite_eq_left hu']
    · rintro u ⟨hu, hu'⟩
      have := h1 u hu
      simp only [Prod.mk.injEq, reduceCtorEq, false_and, true_and, and_false, or_false] at this
      exact ⟨hu'.1, this.le⟩

/-- **p. 39** (`holland1981:simulation`): repeating the operation independently for all the dyads,
with `m_ij`, `a_ij` and `n_ij` from Eqs. (22)–(24), simulates the distribution `p₁`. -/
theorem simulate_law (π : Params g) (x : AdjMatrix g) :
    (Measure.pi fun _ : {e : Fin g × Fin g // e.1 < e.2} ↦
      volume.restrict (Set.Icc (0 : ℝ) 1)).real {u | simulate (tables π) u = x} = p1 π x := by
  have hset : {u | simulate (tables π) u = x} = Set.univ.pi fun e ↦
      {v | simulateDyad (tables π) e.1.1 e.1.2 v = Equiv.dyads (Fin g) false x e} := by
    ext u
    simp only [simulate, Equiv.symm_apply_eq, Set.mem_ofPred_eq, Set.mem_univ_pi, funext_iff]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, p1_eq_dyadProb, dyadProb_eq_prod,
    Fintype.prod_lt_eq_prod_subtype]
  exact prod_congr rfl fun e _ ↦ simulateDyad_law (isDyadLaw_tables π) e.2.ne _

/-! ### Figure 3 -/

/-- The adjacency matrices of **Figure 3a** (`holland1981:fig:3`), p. 38. -/
def figure3 : Fin 4 → AdjMatrix 10 :=
  ![⟨fun i j ↦ (!![0, 1, 0, 1, 0, 0, 1, 0, 0, 0; 0, 0, 1, 0, 1, 0, 0, 0, 0, 1;
        0, 0, 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 0, 1, 0, 0, 0; 1, 0, 0, 1, 0, 1, 1, 1, 0, 0;
        0, 0, 1, 1, 1, 0, 0, 1, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 1, 1, 1, 1, 0, 0, 0;
        0, 1, 1, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 1, 1, 0, 0, 1, 1, 0] :
        Matrix (Fin 10) (Fin 10) ℕ) i j == 1, by decide⟩,
    ⟨fun i j ↦ (!![0, 1, 0, 0, 0, 0, 1, 0, 0, 0; 1, 0, 1, 0, 1, 0, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 1, 0, 1, 0; 1, 0, 1, 0, 0, 0, 1, 0, 0, 0; 1, 1, 1, 1, 0, 1, 1, 1, 0, 0;
        1, 1, 1, 1, 1, 0, 0, 0, 0, 0; 0, 1, 1, 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 1, 1, 0, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] :
        Matrix (Fin 10) (Fin 10) ℕ) i j == 1, by decide⟩,
    ⟨fun i j ↦ (!![0, 1, 0, 1, 1, 0, 1, 0, 0, 0; 1, 0, 1, 0, 1, 0, 1, 0, 0, 1;
        0, 1, 0, 0, 0, 1, 1, 0, 1, 0; 1, 0, 1, 0, 0, 0, 1, 0, 0, 0; 0, 1, 1, 0, 0, 1, 1, 1, 0, 0;
        1, 0, 0, 0, 1, 0, 0, 0, 0, 0; 1, 1, 1, 0, 1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 1, 1, 0, 0, 0, 0;
        0, 1, 1, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] :
        Matrix (Fin 10) (Fin 10) ℕ) i j == 1, by decide⟩,
    ⟨fun i j ↦ (!![0, 0, 1, 1, 1, 0, 0, 0, 0, 0; 1, 0, 1, 0, 0, 0, 1, 0, 0, 0;
        0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 1, 1, 1, 1, 0, 0, 1, 0, 0, 0;
        0, 0, 1, 1, 1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0, 1, 1; 0, 1, 0, 0, 1, 0, 1, 0, 0, 0;
        1, 1, 1, 1, 0, 0, 0, 0, 0, 0; 1, 1, 0, 1, 1, 0, 0, 0, 0, 0] :
        Matrix (Fin 10) (Fin 10) ℕ) i j == 1, by decide⟩]

/-- The parameter values of **Figure 3b** (`holland1981:fig:3:parameters`), p. 38. -/
noncomputable def figure3Params : Fin 4 → Params 10 :=
  let β : Fin 10 → ℝ := ![1.5, 1.5, 1.5, 0, 0, 0, 0, -1.5, -1.5, -1.5]
  ![⟨0, -0.69, 0, 0⟩, ⟨0, -0.90, 0, β⟩, ⟨2, -1.67, 0, β⟩, ⟨-2, -0.42, 0, β⟩]

/-- **Figure 3a** (`holland1981:fig:3:margins`), p. 38: the margins. The figure prints the
out-degrees, the row sums, under the heading `X_{+j}`, and the in-degrees, the column sums, on the
line of `X_{i+}`: the two headings are interchanged. -/
theorem figure3_margins :
    (fun c ↦ outDegree (figure3 c)) = ![![3, 3, 2, 1, 5, 4, 1, 5, 3, 4],
        ![2, 3, 3, 3, 7, 5, 2, 3, 1, 2], ![4, 5, 4, 3, 5, 2, 4, 3, 2, 0],
        ![3, 3, 1, 1, 5, 3, 3, 3, 4, 4]] ∧
      (fun c ↦ inDegree (figure3 c)) = ![![2, 3, 3, 5, 4, 2, 6, 3, 2, 1],
        ![5, 7, 5, 3, 3, 2, 4, 1, 1, 0], ![5, 5, 5, 1, 5, 3, 5, 1, 1, 1],
        ![5, 6, 5, 5, 4, 0, 3, 0, 1, 1]] ∧
      (fun c ↦ edges (figure3 c)) = ![31, 31, 32, 30] := by
  decide +kernel

/-- The mean degrees `X̄` of the four digraphs. -/
private theorem figure3_meanDegree : (fun c ↦ meanDegree (figure3 c)) = ![3.1, 3.1, 3.2, 3] := by
  funext c
  rw [equation3, congrFun figure3_margins.2.2 c]
  fin_cases c <;> norm_num

/-- The variances `V(in)` of the four digraphs. -/
private theorem figure3_varIn : (fun c ↦ varIn (figure3 c)) = ![2.09, 4.29, 3.56, 4.80] := by
  funext c
  rw [varIn, congrFun figure3_meanDegree c, congrFun figure3_margins.2.1 c]
  fin_cases c <;> norm_num [Fin.sum_univ_succ]

/-- The variances `V(out)` of the four digraphs. -/
private theorem figure3_varOut : (fun c ↦ varOut (figure3 c)) = ![1.89, 2.69, 2.16, 1.4] := by
  funext c
  rw [varOut, congrFun figure3_meanDegree c, congrFun figure3_margins.1 c]
  fin_cases c <;> norm_num [Fin.sum_univ_succ]

/-- The expected value of `M` in the null model, the right side of Eq. (6). -/
noncomputable def nullMutuals (x : AdjMatrix g) : ℝ :=
  g * meanDegree x ^ 2 / (2 * (g - 1)) - g * varOut x / (2 * (g - 1) ^ 2)

/-- The expected value of `V(in)` in the null model, the right side of Eq. (7). -/
noncomputable def nullVarIn (x : AdjMatrix g) : ℝ :=
  meanDegree x - meanDegree x ^ 2 / (g - 1) - (g - 2) * varOut x / (g - 1) ^ 2

/-- **Figure 3b** (`holland1981:fig:3:statistics`), p. 38: the summary statistics of the four
digraphs, to the printed accuracy, but for two values. In case 1, `E(M | X_{i+}) = 5.22` (printed
5.20), and in case 2, `E(V(in) | X_{i+}) = 1.77` (printed 1.78). -/
theorem figure3_statistics :
    (fun c ↦ meanDegree (figure3 c)) = ![3.1, 3.1, 3.2, 3] ∧
      (fun c ↦ mutuals (figure3 c)) = ![4, 6, 11, 2] ∧
      (fun c ↦ varIn (figure3 c)) = ![2.09, 4.29, 3.56, 4.80] ∧
      (∀ c, |nullMutuals (figure3 c) - (![5.22, 5.17, 5.56, 4.91] : Fin 4 → ℝ) c| ≤ 0.005) ∧
      ∀ c, |nullVarIn (figure3 c) - (![1.85, 1.77, 1.85, 1.86] : Fin 4 → ℝ) c| ≤ 0.005 := by
  have h1 := figure3_meanDegree
  have h2 := figure3_varOut
  refine ⟨h1, by decide +kernel, figure3_varIn, fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [nullMutuals, congrFun h1 c, congrFun h2 c]
    fin_cases c <;> norm_num [abs_le]
  · rw [nullVarIn, congrFun h1 c, congrFun h2 c]
    fin_cases c <;> norm_num [abs_le]

/-- **p. 39** (`holland1981:fig:3:comparisons`): in case 2 `V(in)` exceeds its null expectation by
more than a factor of two; in case 3 `M` and `V(in)` exceed theirs by nearly factors of two; in case
4 `M` is less than half its null expected value, and `V(in)` exceeds its by more than a factor of
two. -/
theorem figure3_comparisons :
    2 * nullVarIn (figure3 1) < varIn (figure3 1) ∧
      1.9 * nullMutuals (figure3 2) < mutuals (figure3 2) ∧
      1.9 * nullVarIn (figure3 2) < varIn (figure3 2) ∧
      (mutuals (figure3 3) : ℝ) < nullMutuals (figure3 3) / 2 ∧
      2 * nullVarIn (figure3 3) < varIn (figure3 3) := by
  have h1 := congrFun figure3_meanDegree
  have h2 := congrFun figure3_varOut
  have h3 := congrFun figure3_varIn
  have h4 := congrFun figure3_statistics.2.1
  simp only [nullMutuals, nullVarIn, h1, h2, h3, h4]
  norm_num

/-- **p. 39** (`holland1981:fig:3:near`): in case 1 the observed values of `M` and `V(in)` are near
their expected values given the out-degrees (the ratios are .77 and 1.13), and in case 2 that of `M`
is (the ratio is 1.16); in case 3 the factors by which `M` and `V(in)` exceed theirs are less than
two (they are 1.98 and 1.92). -/
theorem figure3_near :
    |mutuals (figure3 0) / nullMutuals (figure3 0) - 1| ≤ 0.25 ∧
      |varIn (figure3 0) / nullVarIn (figure3 0) - 1| ≤ 0.15 ∧
      |mutuals (figure3 1) / nullMutuals (figure3 1) - 1| ≤ 0.2 ∧
      (mutuals (figure3 2) : ℝ) < 2 * nullMutuals (figure3 2) ∧
      varIn (figure3 2) < 2 * nullVarIn (figure3 2) := by
  have h1 := congrFun figure3_meanDegree
  have h2 := congrFun figure3_varOut
  have h3 := congrFun figure3_varIn
  have h4 := congrFun figure3_statistics.2.1
  simp only [nullMutuals, nullVarIn, h1, h2, h3, h4]
  norm_num [abs_le]

/-- The expected mean degree under the `p₁` distribution. -/
theorem expect_meanDegree (π : Params g) : expect π meanDegree =
    (∑ i, ∑ j, ((tables π).m i j + (tables π).a i j)) / g := by
  have h : expect π meanDegree = expect π (fun x ↦ ∑ i, ∑ j, (entry x i j : ℝ)) / g := by
    simp only [expect, sum_div, equation3, edges, Nat.cast_sum, mul_div_assoc]
  rw [h, expect_sum]
  simp only [expect_sum, expect_entry]

/-! ### The expected mean degrees of Figure 3 and of Table 2 -/

/-- The attractiveness parameters of the B cases of Table 2a: 1.5 for the first `k` nodes, -1.5 for
the last `k`, and 0 for the others. -/
noncomputable def table2Beta (g k : ℕ) (j : Fin g) : ℝ :=
  if (j : ℕ) < k then 1.5 else if g - k ≤ (j : ℕ) then -1.5 else 0

/-- A sum over the nodes of a function of these parameters has three different terms. -/
private theorem sum_table2Beta {k : ℕ} (hk : 2 * k ≤ g) (f : ℝ → ℝ) :
    ∑ j, f (table2Beta g k j) = k * f 1.5 + (g - 2 * k) * f 0 + k * f (-1.5) := by
  have h := Fin.sum_univ_eq_sum_range
    (fun j ↦ f (if j < k then 1.5 else if g - k ≤ j then -1.5 else 0)) g
  simp only [table2Beta, h]
  rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le k) (by lia : k ≤ g),
    ← sum_Ico_consecutive _ (by lia : k ≤ g - k) (by lia : g - k ≤ g),
    sum_congr rfl (g := fun _ ↦ f 1.5), sum_congr rfl (g := fun _ ↦ f 0) (s₁ := Ico k (g - k)),
    sum_congr rfl (g := fun _ ↦ f (-1.5)) (s₁ := Ico (g - k) g)]
  · simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [Nat.sub_zero, Nat.sub_sub_self (by lia), Nat.sub_sub, ← two_mul, Nat.cast_sub hk]
    push_cast
    ring
  · intro j hj
    rw [mem_Ico] at hj
    rw [ite_eq_right (by lia), ite_eq_left (by lia)]
  · intro j hj
    rw [mem_Ico] at hj
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  · intro j hj
    rw [mem_Ico] at hj
    rw [ite_eq_left (by lia)]

/-- The expected mean degree when the productivity parameters are zero. -/
private theorem expect_meanDegree_tieProb (ρ θ : ℝ) (β : Fin g → ℝ) :
    let t := fun b b' ↦ tieProb (Real.exp ρ) (Real.exp (θ + b')) (Real.exp (θ + b))
    expect ⟨ρ, θ, 0, β⟩ meanDegree = (∑ i, ∑ j, t (β i) (β j) - ∑ i, t (β i) (β i)) / g := by
  intro t
  rw [expect_meanDegree, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_erase_eq_sub (mem_univ i), ← sum_erase univ (a := i) (by simp [tables])]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [tables_m_add_a _ (ne_of_mem_erase hj).symm]
  simp only [t, Pi.zero_apply, add_zero]

/-- For `ρ = 0` the edges are independent, and the odds of an edge from `i` to `j` are
`e^(θ + β_j)`. -/
private theorem tieProb_zero (θ b b' : ℝ) :
    tieProb (Real.exp 0) (Real.exp (θ + b')) (Real.exp (θ + b)) =
      Real.exp (θ + b') / (1 + Real.exp (θ + b')) := by
  rw [tieProb, Real.exp_zero, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The expected mean degree for `ρ = 0` and zero productivity parameters. -/
private theorem expect_meanDegree_zero (θ : ℝ) (β : Fin g → ℝ) :
    expect ⟨0, θ, 0, β⟩ meanDegree =
      (g - 1) * (∑ j, Real.exp (θ + β j) / (1 + Real.exp (θ + β j))) / g := by
  simp only [expect_meanDegree_tieProb, tieProb_zero, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- A quotient `p / q` with `q ≥ 1` is near `s` when `p` is near `s q`. -/
private theorem abs_div_sub_le {p q s δ : ℝ} (hq : 1 ≤ q) (h : |p - s * q| ≤ δ) :
    |p / q - s| ≤ δ := by
  have hq0 : 0 < q := one_pos.trans_le hq
  rw [div_sub' hq0.ne', abs_div, abs_of_pos hq0, mul_comm q s]
  exact (div_le_self (abs_nonneg _) hq).trans h

/-- The error of an approximation of an approximation. -/
private theorem abs_sub_le_of_approx {a b c ε δ : ℝ} (h1 : |a - b| ≤ δ) (h2 : |b - c| ≤ ε - δ) :
    |a - c| ≤ ε := by
  linarith [abs_sub_le a b c]

/-- The expected mean degree in the cases A of Table 2a, `(g - 1) e^θ / (1 + e^θ)`. -/
private theorem expect_meanDegree_A [NeZero g] {θ s δ : ℝ}
    (h : |Real.exp θ - s * (1 + Real.exp θ)| ≤ δ) :
    |expect (⟨0, θ, 0, 0⟩ : Params g) meanDegree - (g - 1) * s| ≤ (g - 1) * δ := by
  have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 NeZero.one_le
  have h1 : expect (⟨0, θ, 0, 0⟩ : Params g) meanDegree =
      (g - 1) * (Real.exp θ / (1 + Real.exp θ)) := by
    rw [expect_meanDegree_zero]
    simp only [Pi.zero_apply, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [h1, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 hg)]
  exact mul_le_mul_of_nonneg_left (abs_div_sub_le (by linarith [Real.exp_pos θ]) h)
    (sub_nonneg.2 hg)

/-- The expected mean degree in the cases B of Table 2a. -/
private theorem expect_meanDegree_B [NeZero g] {k : ℕ} (hk : 2 * k ≤ g) {θ s₁ s₂ s₃ δ : ℝ}
    (h₁ : |Real.exp (θ + 1.5) - s₁ * (1 + Real.exp (θ + 1.5))| ≤ δ)
    (h₂ : |Real.exp (θ + 0) - s₂ * (1 + Real.exp (θ + 0))| ≤ δ)
    (h₃ : |Real.exp (θ + -1.5) - s₃ * (1 + Real.exp (θ + -1.5))| ≤ δ) :
    |expect (⟨0, θ, 0, table2Beta g k⟩ : Params g) meanDegree -
      (g - 1) * (k * s₁ + (g - 2 * k) * s₂ + k * s₃) / g| ≤ (g - 1) * δ := by
  have h₁ := abs_div_sub_le (by linarith [Real.exp_pos (θ + 1.5)]) h₁
  have h₂ := abs_div_sub_le (by linarith [Real.exp_pos (θ + 0)]) h₂
  have h₃ := abs_div_sub_le (by linarith [Real.exp_pos (θ + -1.5)]) h₃
  have hg : (1 : ℝ) ≤ g := Nat.one_le_cast.2 NeZero.one_le
  have hk' : (0 : ℝ) ≤ g - 2 * k := sub_nonneg.2 (by exact_mod_cast hk)
  rw [expect_meanDegree_zero,
    sum_table2Beta hk fun b ↦ Real.exp (θ + b) / (1 + Real.exp (θ + b)), ← sub_div, ← mul_sub,
    abs_div, abs_mul, Nat.abs_cast, abs_of_nonneg (sub_nonneg.2 hg), div_le_iff₀ (by linarith),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hg)
  rw [abs_le] at *
  constructor <;> nlinarith

/-- The expected mean degree when the attractiveness parameters have the three values 1.5, 0 and
-1.5, and the productivity parameters are zero. -/
private theorem expect_meanDegree_table2Beta {k : ℕ} (hk : 2 * k ≤ g) (ρ θ : ℝ) :
    let t := fun b b' ↦ tieProb (Real.exp ρ) (Real.exp (θ + b')) (Real.exp (θ + b))
    expect (⟨ρ, θ, 0, table2Beta g k⟩ : Params g) meanDegree =
      (k * (k * t 1.5 1.5 + (g - 2 * k) * t 1.5 0 + k * t 1.5 (-1.5)) +
        (g - 2 * k) * (k * t 0 1.5 + (g - 2 * k) * t 0 0 + k * t 0 (-1.5)) +
        k * (k * t (-1.5) 1.5 + (g - 2 * k) * t (-1.5) 0 + k * t (-1.5) (-1.5)) -
        (k * t 1.5 1.5 + (g - 2 * k) * t 0 0 + k * t (-1.5) (-1.5))) / g := by
  intro t
  rw [expect_meanDegree_tieProb, sum_congr rfl fun i _ ↦ sum_table2Beta hk (t (table2Beta g k i)),
    sum_table2Beta hk fun b ↦ k * t b 1.5 + (g - 2 * k) * t b 0 + k * t b (-1.5),
    sum_table2Beta hk fun b ↦ t b b]

/-- An approximation of the probability of an edge. -/
private theorem abs_tieProb_sub_le {ρ θ b b' s δ : ℝ}
    (h : |Real.exp (ρ + 2 * θ + b + b') + Real.exp (θ + b') -
      s * (1 + Real.exp (θ + b') + Real.exp (θ + b) + Real.exp (ρ + 2 * θ + b + b'))| ≤ δ) :
    |tieProb (Real.exp ρ) (Real.exp (θ + b')) (Real.exp (θ + b)) - s| ≤ δ := by
  have h1 : Real.exp ρ * Real.exp (θ + b') * Real.exp (θ + b) =
      Real.exp (ρ + 2 * θ + b + b') := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [tieProb, h1, add_comm (Real.exp (θ + b'))]
  refine abs_div_sub_le ?_ h
  linarith [Real.exp_pos (θ + b'), Real.exp_pos (θ + b), Real.exp_pos (ρ + 2 * θ + b + b')]

/-- The parameters `β_j` of Figure 3 are those of the case B-10 of Table 2a. -/
private theorem figure3_beta :
    (![1.5, 1.5, 1.5, 0, 0, 0, 0, -1.5, -1.5, -1.5] : Fin 10 → ℝ) = table2Beta 10 3 := by
  funext j
  fin_cases j <;> simp [table2Beta]

/-- The expected mean degree in the case 3 of Figure 3. -/
private theorem expect_meanDegree_case3 :
    |expect (⟨2, -1.67, 0, table2Beta 10 3⟩ : Params 10) meanDegree - 3| ≤ 0.01 := by
  have h1 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := 1.5) (b' := 1.5)
    (s := 0.76799) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h2 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := 1.5) (b' := 0)
    (s := 0.42483) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h3 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := 1.5) (b' := -1.5)
    (s := 0.14149) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h4 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := 0) (b' := 1.5)
    (s := 0.62930) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h5 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := 0) (b' := 0)
    (s := 0.27473) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h6 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := 0) (b' := -1.5)
    (s := 0.07793) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h7 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := -1.5) (b' := 1.5)
    (s := 0.51479) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h8 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := -1.5) (b' := 0)
    (s := 0.19142) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h9 := abs_le.1 (abs_tieProb_sub_le (ρ := 2) (θ := -1.67) (b := -1.5) (b' := -1.5)
    (s := 0.05017) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  rw [expect_meanDegree_table2Beta (by lia), abs_le]
  push_cast
  constructor <;> linarith

/-- The expected mean degree in the case 4 of Figure 3. -/
private theorem expect_meanDegree_case4 :
    |expect (⟨-2, -0.42, 0, table2Beta 10 3⟩ : Params 10) meanDegree - 3| ≤ 0.01 := by
  have h1 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := 1.5) (b' := 1.5)
    (s := 0.51076) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h2 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := 1.5) (b' := 0)
    (s := 0.18893) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h3 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := 1.5) (b' := -1.5)
    (s := 0.04941) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h4 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := 0) (b' := 1.5)
    (s := 0.65929) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h5 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := 0) (b' := 0)
    (s := 0.30157) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h6 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := 0) (b' := -1.5)
    (s := 0.08788) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h7 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := -1.5) (b' := 1.5)
    (s := 0.72369) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h8 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := -1.5) (b' := 0)
    (s := 0.36885) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  have h9 := abs_le.1 (abs_tieProb_sub_le (ρ := -2) (θ := -0.42) (b := -1.5) (b' := -1.5)
    (s := 0.11536) (δ := 0.0001) (by dyadic_interval [prec := 20]))
  rw [expect_meanDegree_table2Beta (by lia), abs_le]
  push_cast
  constructor <;> linarith

/-- **p. 39** (`holland1981:fig:3:mean`): the four cases have been chosen to make `E(X̄) = 3.0`. -/
theorem figure3_expect_meanDegree (c : Fin 4) :
    |expect (figure3Params c) meanDegree - 3| ≤ 0.01 := by
  rw [figure3Params, figure3_beta]
  fin_cases c
  · refine abs_sub_le_of_approx (expect_meanDegree_A (g := 10) (θ := -0.69) (s := 0.334033)
      (δ := 0.00001) (by dyadic_interval [prec := 20])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_B (g := 10) (k := 3) (by lia) (θ := -0.90)
      (s₁ := 0.645656) (s₂ := 0.289051) (s₃ := 0.083173) (δ := 0.00001)
      (by dyadic_interval [prec := 20]) (by dyadic_interval [prec := 20])
      (by dyadic_interval [prec := 20])) ?_
    norm_num [abs_le]
  · exact expect_meanDegree_case3
  · exact expect_meanDegree_case4

/-- **Table 2a** (`holland1981:table:2:a`), p. 42: the values of `θ` are chosen so that the expected
value of `X̄` is three. -/
theorem table2_expect_meanDegree :
    |expect (⟨0, -0.693, 0, 0⟩ : Params 10) meanDegree - 3| ≤ 0.002 ∧
      |expect (⟨0, -1.674, 0, 0⟩ : Params 20) meanDegree - 3| ≤ 0.002 ∧
      |expect (⟨0, -2.159, 0, 0⟩ : Params 30) meanDegree - 3| ≤ 0.002 ∧
      |expect (⟨0, -2.485, 0, 0⟩ : Params 40) meanDegree - 3| ≤ 0.002 ∧
      |expect (⟨0, -0.906, 0, table2Beta 10 3⟩ : Params 10) meanDegree - 3| ≤ 0.002 ∧
      |expect (⟨0, -2.100, 0, table2Beta 20 6⟩ : Params 20) meanDegree - 3| ≤ 0.002 ∧
      |expect (⟨0, -2.647, 0, table2Beta 30 9⟩ : Params 30) meanDegree - 3| ≤ 0.002 ∧
      |expect (⟨0, -3.001, 0, table2Beta 40 12⟩ : Params 40) meanDegree - 3| ≤ 0.002 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine abs_sub_le_of_approx (expect_meanDegree_A (g := 10) (θ := -0.693) (s := 0.333366)
      (δ := 0.000005) (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_A (g := 20) (θ := -1.674) (s := 0.157892)
      (δ := 0.000005) (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_A (g := 30) (θ := -2.159) (s := 0.103493)
      (δ := 0.000005) (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_A (g := 40) (θ := -2.485) (s := 0.076916)
      (δ := 0.000005) (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_B (g := 10) (k := 3) (by lia) (θ := -0.906)
      (s₁ := 0.644282) (s₂ := 0.287819) (s₃ := 0.082716) (δ := 0.000005)
      (by dyadic_interval [prec := 24]) (by dyadic_interval [prec := 24])
      (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_B (g := 20) (k := 6) (by lia) (θ := -2.100)
      (s₁ := 0.354344) (s₂ := 0.109097) (s₃ := 0.026597) (δ := 0.000005)
      (by dyadic_interval [prec := 24]) (by dyadic_interval [prec := 24])
      (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_B (g := 30) (k := 9) (by lia) (θ := -2.647)
      (s₁ := 0.241038) (s₂ := 0.066174) (s₃ := 0.015566) (δ := 0.000005)
      (by dyadic_interval [prec := 24]) (by dyadic_interval [prec := 24])
      (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]
  · refine abs_sub_le_of_approx (expect_meanDegree_B (g := 40) (k := 12) (by lia) (θ := -3.001)
      (s₁ := 0.182276) (s₂ := 0.047381) (s₃ := 0.010976) (δ := 0.000005)
      (by dyadic_interval [prec := 24]) (by dyadic_interval [prec := 24])
      (by dyadic_interval [prec := 24])) ?_
    norm_num [abs_le]

end Holland1981
