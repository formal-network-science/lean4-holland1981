module

public import Holland1981.P1
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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
  (dyadEquiv g false).symm fun e ↦ simulateDyad t e.1.1 e.1.2 (u e)

/-- **p. 39** (`holland1981:simulation`): repeating the operation independently for all the dyads,
with `m_ij`, `a_ij` and `n_ij` from Eqs. (22)–(24), simulates the distribution `p₁`. -/
theorem simulate_law (π : Params g) (x : AdjMatrix g) :
    (Measure.pi fun _ : {e : Fin g × Fin g // e.1 < e.2} ↦
      volume.restrict (Set.Icc (0 : ℝ) 1)).real {u | simulate (tables π) u = x} = p1 π x := by
  sorry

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
    (fun c ↦ outDegree (figure3 c)) = ![![3, 3, 2, 1, 5, 4, 1, 5, 3, 4], ![2, 3, 3, 3, 7, 5, 2, 3, 1, 2],
        ![4, 5, 4, 3, 5, 2, 4, 3, 2, 0], ![3, 3, 1, 1, 5, 3, 3, 3, 4, 4]] ∧
      (fun c ↦ inDegree (figure3 c)) = ![![2, 3, 3, 5, 4, 2, 6, 3, 2, 1],
        ![5, 7, 5, 3, 3, 2, 4, 1, 1, 0], ![5, 5, 5, 1, 5, 3, 5, 1, 1, 1],
        ![5, 6, 5, 5, 4, 0, 3, 0, 1, 1]] ∧
      (fun c ↦ edges (figure3 c)) = ![31, 31, 32, 30] := by
  sorry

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
  sorry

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
  sorry

/-- The expected mean degree under the `p₁` distribution. -/
theorem expect_meanDegree (π : Params g) : expect π meanDegree =
    (∑ i, ∑ j, ((tables π).m i j + (tables π).a i j)) / g := by
  sorry

/-- **p. 39** (`holland1981:fig:3:mean`): the four cases have been chosen to make `E(X̄) = 3.0`. -/
theorem figure3_expect_meanDegree (c : Fin 4) :
    |expect (figure3Params c) meanDegree - 3| ≤ 0.01 := by
  sorry

/-! ### The parameter values of Table 2 -/

/-- The attractiveness parameters of the B cases of Table 2a: 1.5 for the first `k` nodes, -1.5 for
the last `k`, and 0 for the others. -/
noncomputable def table2Beta (g k : ℕ) (j : Fin g) : ℝ :=
  if (j : ℕ) < k then 1.5 else if g - k ≤ (j : ℕ) then -1.5 else 0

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
  sorry

end Holland1981
