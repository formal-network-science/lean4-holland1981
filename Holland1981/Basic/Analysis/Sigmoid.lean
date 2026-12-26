module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # The sigmoid function and the odds

The sigmoid function in terms of `e^x`, and as the inverse of the logarithm of the odds
`p / (1 - p)`. -/

@[expose] public section

namespace Real

/-- `sigmoid x = e^x / (1 + e^x)`. -/
theorem sigmoid_eq_exp_div (x : ℝ) : sigmoid x = exp x / (1 + exp x) := by
  rw [sigmoid_def, exp_neg]
  field_simp
  ring

/-- `1 - sigmoid x = 1 / (1 + e^x)`. -/
theorem one_sub_sigmoid (x : ℝ) : 1 - sigmoid x = 1 / (1 + exp x) := by
  rw [sigmoid_eq_exp_div]
  field_simp
  ring

/-- The sigmoid function is the inverse of the logarithm of the odds. -/
theorem sigmoid_log_div_one_sub {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    sigmoid (log (p / (1 - p))) = p := by
  have h2 : 0 < 1 - p := sub_pos.2 h1
  rw [sigmoid_eq_exp_div, exp_log (by positivity)]
  field_simp
  ring

end Real
