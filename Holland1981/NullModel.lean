module

public import Holland1981.Introduction

/-! # Section 2: the null model with given out-degrees

Moreno's null model, in which all the adjacency matrices with the out-degrees of the data are equally
likely, and the expected values of `M` and `V(in)` under it. -/

@[expose] public section

namespace Holland1981

open Finset

variable {g : ℕ}

/-- **Eq. (6)** (`holland1981:eq:6`), p. 35: the expected number of mutual pairs when all the
adjacency matrices with the observed out-degrees are equally likely. (For `g ≤ 1` both sides are
zero.) -/
theorem equation6 (x : AdjMatrix g) :
    (∑ y ∈ sameOutDegrees x, (mutuals y : ℝ)) / #(sameOutDegrees x) =
      g * meanDegree x ^ 2 / (2 * (g - 1)) - g * varOut x / (2 * (g - 1) ^ 2) := by
  sorry

/-- **Eq. (7)** (`holland1981:eq:7`), p. 35: the expected variance of the in-degrees when all the
adjacency matrices with the observed out-degrees are equally likely. (For `g ≤ 1` both sides are
zero.) -/
theorem equation7 (x : AdjMatrix g) :
    (∑ y ∈ sameOutDegrees x, varIn y) / #(sameOutDegrees x) =
      meanDegree x - meanDegree x ^ 2 / (g - 1) - (g - 2) * varOut x / (g - 1) ^ 2 := by
  sorry

end Holland1981
