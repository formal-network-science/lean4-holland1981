module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The row space of a matrix and its kernel

The row space of a matrix over a field is the orthogonal complement of its kernel. -/

@[expose] public section

namespace Matrix

/-- A vector that is orthogonal to the kernel of `A` is a linear combination of the rows of `A`. -/
theorem exists_vecMul_eq_of_mulVec_eq_zero {m n 𝕜 : Type*} [Fintype m] [Fintype n] [Field 𝕜]
    (A : Matrix m n 𝕜) (v : n → 𝕜) (h : ∀ w, A *ᵥ w = 0 → v ⬝ᵥ w = 0) : ∃ c, c ᵥ* A = v := by
  classical
  have h1 := mem_span_of_iInf_ker_le_ker (𝕜 := 𝕜) (E := n → 𝕜)
    (L := fun r ↦ Fintype.linearCombination 𝕜 (A r)) (K := Fintype.linearCombination 𝕜 v) (by
      intro w hw
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, Fintype.linearCombination_apply,
        smul_eq_mul] at hw ⊢
      simpa only [dotProduct, mul_comm] using
        h w (funext fun r ↦ by
          simpa only [mulVec, dotProduct, mul_comm, Pi.zero_apply] using hw r))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 h1
  refine ⟨c, funext fun i ↦ ?_⟩
  simpa [vecMul, dotProduct, LinearMap.sum_apply, Fintype.linearCombination_apply,
    Pi.single_apply] using LinearMap.congr_fun hc (Pi.single i 1)

end Matrix
