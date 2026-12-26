module

public import Mathlib.Probability.Independence.Basic

/-! # Independence of finitely many random variables with countably many values -/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- Finitely many random variables with countably many values are independent if and only if their
joint probability function is the product of their probability functions. -/
theorem iIndepFun_iff_measureReal_eq_prod {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    [∀ i, Countable (β i)] [∀ i, MeasurableSingletonClass (β i)] {f : ∀ i, Ω → β i}
    (hf : ∀ i, Measurable (f i)) :
    iIndepFun f P ↔
      ∀ b : ∀ i, β i, P.real {ω | ∀ i, f i ω = b i} = ∏ i, P.real {ω | f i ω = b i} := by
  have hf' : Measurable fun ω i ↦ f i ω := measurable_pi_iff.2 hf
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hf i).aemeasurable, Measure.ext_iff_singleton]
  refine forall_congr' fun b ↦ ?_
  have h1 : P.map (fun ω i ↦ f i ω) {b} = P {ω | ∀ i, f i ω = b i} := by
    rw [Measure.map_apply hf' (measurableSet_singleton b)]
    congr 1
    ext ω
    simp [funext_iff]
  have h2 : ∀ i, P.map (f i) {b i} = P {ω | f i ω = b i} := fun i ↦
    Measure.map_apply (hf i) (measurableSet_singleton (b i))
  simp only [Measure.pi_singleton, h1, h2, measureReal_def, ← ENNReal.toReal_prod]
  rw [ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _)]

end ProbabilityTheory
